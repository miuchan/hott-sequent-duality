import CubicalSpliceReduction

namespace NatCubical.SimpleFunctions

/-- Preparation of the environment of an ordered splice is calculated
    at the inner code. Each untouched slot still maps to its own variable. -/
theorem prepareUniform_spliceEnvironment (slot : Fin (n+1))
    (inner : BoundSides.Expr m d) (typed : BoundSides.Typed inner) :
    (fun i => BoundSides.prepareUniform (spliceEnvironment slot inner i)) =
      spliceEnvironment slot (BoundSides.prepareUniform inner) := by
  funext i
  by_cases selected : i = slot
  · subst i
    rw [spliceEnvironment_here, spliceEnvironment_here]
    exact BoundSides.prepareUniform_renameOrdinary inner typed (spliceInnerIndex slot)
  · rw [spliceEnvironment_other _ _ _ selected, spliceEnvironment_other _ _ _ selected]
    rfl

/-- Preparing the fused code is independent of whether either operand
    is prepared before the splice. The target arity is literally n+m. -/
theorem prepareUniform_splice (outer : BoundSides.Expr (n+1) d) (outerTyped : BoundSides.Typed outer)
    (slot : Fin (n+1)) (inner : BoundSides.Expr m d) (innerTyped : BoundSides.Typed inner) :
    BoundSides.prepareUniform (BoundSides.replace (spliceEnvironment slot inner) outer) =
      BoundSides.prepareUniform (BoundSides.replace (spliceEnvironment slot (BoundSides.prepareUniform inner))
        (BoundSides.prepareUniform outer)) := by
  have composed := BoundSides.prepareUniform_replace outer outerTyped (spliceEnvironment slot inner)
    (spliceEnvironment_typed slot innerTyped)
  rwa [prepareUniform_spliceEnvironment slot inner innerTyped] at composed

end NatCubical.SimpleFunctions

namespace NatCubical.SimpleFunctions

/-- Changing the discarded outer slot has no effect on the new family. -/
theorem spliceArgs_congr_outside (left right : Fin (n+1) → α) (slot : Fin (n+1))
    (inner : Fin m → α) (same : ∀ i, i ≠ slot → left i = right i) :
    spliceArgs left slot inner = spliceArgs right slot inner := by
  funext index
  unfold spliceArgs
  split
  · rename_i before
    apply same
    intro equal
    have values := congrArg Fin.val equal
    change index.val = slot.val at values
    omega
  · rename_i afterPrefix
    split
    · rfl
    · rename_i afterInner
      apply same
      intro equal
      have values := congrArg Fin.val equal
      change index.val - m + 1 = slot.val at values
      omega

theorem prepareUniform_splice_congr {outerLeft outerRight : BoundSides.Expr (n+1) d}
    {innerLeft innerRight : BoundSides.Expr m d}
    (olt : BoundSides.Typed outerLeft) (ort : BoundSides.Typed outerRight)
    (ilt : BoundSides.Typed innerLeft) (irt : BoundSides.Typed innerRight)
    (slot : Fin (n+1))
    (sameOuter : BoundSides.prepareUniform outerLeft = BoundSides.prepareUniform outerRight)
    (sameInner : BoundSides.prepareUniform innerLeft = BoundSides.prepareUniform innerRight) :
    BoundSides.prepareUniform (BoundSides.replace (spliceEnvironment slot innerLeft) outerLeft) =
      BoundSides.prepareUniform (BoundSides.replace (spliceEnvironment slot innerRight) outerRight) := by
  rw [prepareUniform_splice outerLeft olt slot innerLeft ilt,
    prepareUniform_splice outerRight ort slot innerRight irt, sameOuter, sameInner]

/-- The terms obtained by splicing either pair of operands reach a
    common result by native preparation alone, as long as their
    prepared codes and untouched ordinary arguments agree. -/
theorem spliceNative_prepare_join {oldLeft oldRight : BoundSides.Expr (n+1) d}
    {innerLeft innerRight : BoundSides.Expr m d}
    (olt : BoundSides.Typed oldLeft) (ort : BoundSides.Typed oldRight)
    (ilt : BoundSides.Typed innerLeft) (irt : BoundSides.Typed innerRight)
    (left right : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (inner : Fin m → Term Γ d .nat)
    (outside : ∀ i, i ≠ slot → left i = right i)
    (sameOuter : BoundSides.prepareUniform oldLeft = BoundSides.prepareUniform oldRight)
    (sameInner : BoundSides.prepareUniform innerLeft = BoundSides.prepareUniform innerRight) :
    ∃ joined,
      NativeSteps (spliceNative oldLeft olt left slot innerLeft ilt inner) joined ∧
      NativeSteps (spliceNative oldRight ort right slot innerRight irt inner) joined := by
  let a := spliceNative oldLeft olt left slot innerLeft ilt inner
  let b := spliceNative oldRight ort right slot innerRight irt inner
  have codes := prepareUniform_splice_congr olt ort ilt irt slot sameOuter sameInner
  have arguments := spliceArgs_congr_outside left right slot inner outside
  have same : a.normalizePayloads = b.normalizePayloads := by
    have leftTyped := olt.replaceTerms _ (spliceEnvironment_typed slot ilt)
    have rightTyped := ort.replaceTerms _ (spliceEnvironment_typed slot irt)
    let leftCode := BoundSides.replace (spliceEnvironment slot innerLeft) oldLeft
    let rightCode := BoundSides.replace (spliceEnvironment slot innerRight) oldRight
    let finalLeft : {code : BoundSides.Expr (n+m) d // BoundSides.Typed code} :=
      ⟨BoundSides.prepareUniform leftCode, (BoundSides.prepareUniform_sound _ leftTyped []).typed.right⟩
    let finalRight : {code : BoundSides.Expr (n+m) d // BoundSides.Typed code} :=
      ⟨BoundSides.prepareUniform rightCode, (BoundSides.prepareUniform_sound _ rightTyped []).typed.right⟩
    have prepared : finalLeft = finalRight := Subtype.ext codes
    let node (code : {code : BoundSides.Expr (n+m) d // BoundSides.Typed code})
        (args : Fin (n+m) → Term Γ d .nat) : Term Γ d .nat :=
      .natOp code.val code.property (fun i => (args i).normalizePayloads)
    change node finalLeft (spliceArgs left slot inner) = node finalRight (spliceArgs right slot inner)
    rw [prepared, arguments]
  exact ⟨a.normalizePayloads, a.normalizePayloads_reached, same.symm ▸ b.normalizePayloads_reached⟩

end NatCubical.SimpleFunctions

namespace NatCubical.SimpleFunctions

private theorem NativeSteps.toSpliceMixed {left right : Term Γ d A} (path : NativeSteps left right) :
    ReductionPath SpliceMixedStep left right :=
  path.lift id (fun move => ReductionPath.single (.mixed (.native move)))

/-- The root preparation and root splice peak joins by splicing the
    prepared outer code and then preparing the resulting payloads. -/
theorem splice_prepare_outer_peak (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (selected : outer slot = .natOp innerCode innerTyped inner) :
    ∃ joined,
      ReductionPath SpliceMixedStep
        (.natOp (BoundSides.prepareUniform outerCode) (BoundSides.prepareUniform_sound outerCode outerTyped []).typed.right outer)
        joined ∧
      ReductionPath SpliceMixedStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) joined := by
  let outerPrepared := BoundSides.prepareUniform outerCode
  have outerPreparedTyped : BoundSides.Typed outerPrepared :=
    (BoundSides.prepareUniform_sound outerCode outerTyped []).typed.right
  obtain ⟨joined, raw, prepared⟩ := spliceNative_prepare_join outerTyped outerPreparedTyped innerTyped innerTyped
    outer outer slot inner (fun _ _ => rfl) (prepareUniform_idempotent _ outerTyped).symm rfl
  have splice := SpliceStep.splice outerPrepared outerPreparedTyped outer slot innerCode innerTyped inner selected
  exact ⟨joined, (ReductionPath.single (.splice splice)).trans prepared.toSpliceMixed, raw.toSpliceMixed⟩

/-- Preparing the selected inner payload before splicing joins
    splicing it immediately. The updated slot is discarded by the splice. -/
theorem splice_prepare_inner_peak (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) :
    ∃ joined,
      ReductionPath SpliceMixedStep
        (.natOp outerCode outerTyped (updateNatArg outer slot
          (.natOp (BoundSides.prepareUniform innerCode)
            (BoundSides.prepareUniform_sound innerCode innerTyped []).typed.right inner))) joined ∧
      ReductionPath SpliceMixedStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) joined := by
  let innerPrepared := BoundSides.prepareUniform innerCode
  have innerPreparedTyped : BoundSides.Typed innerPrepared :=
    (BoundSides.prepareUniform_sound innerCode innerTyped []).typed.right
  let updated := updateNatArg outer slot (.natOp innerPrepared innerPreparedTyped inner)
  have picked : updated slot = .natOp innerPrepared innerPreparedTyped inner := by
    simp [updated, updateNatArg]
  have unchanged (i : Fin (n+1)) (other : i ≠ slot) : outer i = updated i := by
    simp [updated, updateNatArg, other]
  obtain ⟨joined, raw, prepared⟩ := spliceNative_prepare_join outerTyped outerTyped innerTyped innerPreparedTyped
    outer updated slot inner unchanged rfl (prepareUniform_idempotent _ innerTyped).symm
  have splice := SpliceStep.splice outerCode outerTyped updated slot innerPrepared innerPreparedTyped inner picked
  exact ⟨joined, (ReductionPath.single (.splice splice)).trans prepared.toSpliceMixed, raw.toSpliceMixed⟩

end NatCubical.SimpleFunctions
