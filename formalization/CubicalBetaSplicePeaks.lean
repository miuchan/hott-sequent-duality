import CubicalBetaSplice
import CubicalSplicePreparation

namespace NatCubical.SimpleFunctions

/-- Each slot after a splice is either a retained outer position or
    a position from the inserted block. -/
theorem spliceIndex_cases (slot : Fin (n+1)) (index : Fin (n+m)) :
    (∃ inside : Fin m, index = spliceInnerIndex slot inside) ∨
      (∃ outside : Fin (n+1), ∃ other : outside ≠ slot,
        index = spliceOuterIndex m slot outside other) := by
  have limit := index.isLt
  have slotLimit := slot.isLt
  by_cases before : index.val < slot.val
  · let source : Fin (n+1) := ⟨index.val, by omega⟩
    have other : source ≠ slot := by
      intro equal
      have values := congrArg Fin.val equal
      change index.val = slot.val at values
      omega
    have sourceBefore : source.val < slot.val := before
    right
    refine ⟨source, other, ?_⟩
    simp only [spliceOuterIndex, sourceBefore, dite_true]
    exact Fin.ext rfl
  · by_cases inside : index.val < slot.val + m
    · let source : Fin m := ⟨index.val - slot.val, by omega⟩
      left
      refine ⟨source, Fin.ext ?_⟩
      change index.val = slot.val + (index.val - slot.val)
      omega
    · let source : Fin (n+1) := ⟨index.val - m + 1, by omega⟩
      have other : source ≠ slot := by
        intro equal
        have values := congrArg Fin.val equal
        change index.val - m + 1 = slot.val at values
        omega
      have sourceAfter : ¬source.val < slot.val := by
        change ¬index.val - m + 1 < slot.val
        omega
      right
      refine ⟨source, other, ?_⟩
      simp only [spliceOuterIndex, sourceAfter, dite_false]
      apply Fin.ext
      change index.val = index.val - m + 1 + m - 1
      omega

private theorem spliceInnerIndex_inj (slot : Fin (n+1)) {i j : Fin m}
    (same : spliceInnerIndex slot i = spliceInnerIndex slot j) : i = j := by
  have values := congrArg Fin.val same
  change slot.val + i.val = slot.val + j.val at values
  exact Fin.ext (Nat.add_left_cancel values)

private theorem spliceOuterIndex_inj (m : Nat) (slot : Fin (n+1)) {i j : Fin (n+1)}
    (notI : i ≠ slot) (notJ : j ≠ slot)
    (same : spliceOuterIndex m slot i notI = spliceOuterIndex m slot j notJ) : i = j := by
  let labelOuter (k : Fin (n+1)) : Sum (Fin (n+1)) (Fin m) := .inl k
  let labelInner (k : Fin m) : Sum (Fin (n+1)) (Fin m) := .inr k
  have labels := congrArg (spliceArgs labelOuter slot labelInner) same
  rw [spliceArgs_outer, spliceArgs_outer] at labels
  exact Sum.inl.inj labels

private theorem spliceInnerIndex_ne_outer (slot : Fin (n+1)) (i : Fin m) (j : Fin (n+1))
    (outside : j ≠ slot) : spliceInnerIndex slot i ≠ spliceOuterIndex m slot j outside := by
  intro same
  let labelOuter (k : Fin (n+1)) : Sum (Fin (n+1)) (Fin m) := .inl k
  let labelInner (k : Fin m) : Sum (Fin (n+1)) (Fin m) := .inr k
  have labels := congrArg (spliceArgs labelOuter slot labelInner) same
  rw [spliceArgs_inner, spliceArgs_outer] at labels
  cases labels

theorem spliceArgs_update_outer (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (inner : Fin m → Term Γ d .nat) (index : Fin (n+1)) (other : index ≠ slot) (value : Term Γ d .nat) :
    spliceArgs (updateNatArg outer index value) slot inner =
      updateNatArg (spliceArgs outer slot inner) (spliceOuterIndex m slot index other) value := by
  funext newIndex
  rcases spliceIndex_cases slot newIndex with ⟨i, rfl⟩ | ⟨i, remains, rfl⟩
  · simp [updateNatArg, spliceArgs_inner, spliceInnerIndex_ne_outer slot i index other]
  · by_cases chosen : i = index
    · subst i
      simp [updateNatArg, spliceArgs_outer]
    · have mapped : spliceOuterIndex m slot i remains ≠ spliceOuterIndex m slot index other :=
        fun equal => chosen (spliceOuterIndex_inj m slot remains other equal)
      simp [updateNatArg, spliceArgs_outer, chosen, mapped]

theorem spliceArgs_update_inner (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (inner : Fin m → Term Γ d .nat) (index : Fin m) (value : Term Γ d .nat) :
    spliceArgs outer slot (updateNatArg inner index value) =
      updateNatArg (spliceArgs outer slot inner) (spliceInnerIndex slot index) value := by
  funext newIndex
  rcases spliceIndex_cases slot newIndex with ⟨i, rfl⟩ | ⟨i, remains, rfl⟩
  · by_cases chosen : i = index
    · subst i
      simp [updateNatArg, spliceArgs_inner]
    · have mapped : spliceInnerIndex slot i ≠ spliceInnerIndex slot index :=
        fun equal => chosen (spliceInnerIndex_inj slot equal)
      simp [updateNatArg, spliceArgs_inner, chosen, mapped]
  · simp [updateNatArg, spliceArgs_outer, Ne.symm (spliceInnerIndex_ne_outer slot index i remains)]

/-- An ordinary step at an untouched outer position moves to its
    retained position in the spliced argument array. -/
theorem splice_root_beta_outer (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (selected : outer slot = .natOp innerCode innerTyped inner)
    (index : Fin (n+1)) (other : index ≠ slot) {value : Term Γ d .nat} (move : BetaStep (outer index) value) :
    ∃ joined,
      BetaStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) joined ∧
      SpliceStep (.natOp outerCode outerTyped (updateNatArg outer index value)) joined := by
  let updated := updateNatArg outer index value
  refine ⟨spliceNative outerCode outerTyped updated slot innerCode innerTyped inner, ?_, ?_⟩
  · unfold spliceNative updated
    rw [spliceArgs_update_outer outer slot inner index other value]
    apply BetaStep.natArg
    rw [spliceArgs_outer]
    exact move
  · apply SpliceStep.splice
    simpa [updated, updateNatArg, Ne.symm other] using selected

/-- A beta step in the chosen native argument moves to the matching
    position of the inserted block. -/
theorem splice_root_beta_inner (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (index : Fin m) {value : Term Γ d .nat} (move : BetaStep (inner index) value) :
    ∃ joined,
      BetaStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) joined ∧
      SpliceStep (.natOp outerCode outerTyped
        (updateNatArg outer slot (.natOp innerCode innerTyped (updateNatArg inner index value)))) joined := by
  let updatedInner := updateNatArg inner index value
  let updatedOuter := updateNatArg outer slot (.natOp innerCode innerTyped updatedInner)
  refine ⟨spliceNative outerCode outerTyped updatedOuter slot innerCode innerTyped updatedInner, ?_, ?_⟩
  · have outside : ∀ i, i ≠ slot → updatedOuter i = outer i := by
      intro i unchanged
      simp [updatedOuter, updateNatArg, unchanged]
    unfold spliceNative
    rw [spliceArgs_congr_outside updatedOuter outer slot updatedInner outside]
    unfold updatedInner
    rw [spliceArgs_update_inner outer slot inner index value]
    apply BetaStep.natArg
    rw [spliceArgs_inner]
    exact move
  · apply SpliceStep.splice
    simp [updatedInner, updateNatArg]

/-- A native root splice commutes with every possible ordinary beta
    step from the same native operation. -/
theorem splice_root_beta_peak (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (selected : outer slot = .natOp innerCode innerTyped inner)
    {betaResult : Term Γ d .nat} (move : BetaStep (.natOp outerCode outerTyped outer) betaResult) :
    ∃ joined,
      BetaStep (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner) joined ∧
      SpliceStep betaResult joined := by
  cases move with
  | natArg _ _ index argumentMove =>
    by_cases chosen : index = slot
    · subst index
      rw [selected] at argumentMove
      cases argumentMove with
      | natArg _ _ innerIndex moved =>
        exact splice_root_beta_inner outerCode outerTyped outer slot innerCode innerTyped inner innerIndex moved
    · exact splice_root_beta_outer outerCode outerTyped outer slot innerCode innerTyped inner selected index chosen argumentMove

private theorem overwrite_same_slot (args : Fin n → Term Γ d .nat) (slot : Fin n)
    (first second : Term Γ d .nat) :
    updateNatArg (updateNatArg args slot first) slot second = updateNatArg args slot second := by
  funext i
  by_cases selected : i = slot <;> simp [updateNatArg, selected]

private theorem commute_distinct_updates (args : Fin n → Term Γ d .nat)
    (i j : Fin n) (distinct : i ≠ j) (first second : Term Γ d .nat) :
    updateNatArg (updateNatArg args i first) j second =
      updateNatArg (updateNatArg args j second) i first := by
  funext k
  by_cases atI : k = i
  · subst k
    simp [updateNatArg, distinct]
  · by_cases atJ : k = j
    · subst k
      simp [updateNatArg, Ne.symm distinct]
    · simp [updateNatArg, atI, atJ]

private theorem beta_at_overwritten_slot (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → Term Γ d .nat) (slot : Fin n) {left right : Term Γ d .nat}
    (move : BetaStep left right) :
    BetaStep (.natOp code typed (updateNatArg args slot left))
      (.natOp code typed (updateNatArg args slot right)) := by
  have inside : BetaStep (updateNatArg args slot left slot) right := by
    simpa [updateNatArg] using move
  have context := BetaStep.natArg code typed slot inside
  rwa [overwrite_same_slot] at context

private theorem splice_path_at_overwritten_slot (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → Term Γ d .nat) (slot : Fin n) {left right : Term Γ d .nat}
    (path : SpliceSteps left right) :
    SpliceSteps (.natOp code typed (updateNatArg args slot left))
      (.natOp code typed (updateNatArg args slot right)) := by
  apply path.lift (fun term => Term.natOp code typed (updateNatArg args slot term))
  intro first last move
  apply ReductionPath.single
  have inside : SpliceStep (updateNatArg args slot first slot) last := by
    simpa [updateNatArg] using move
  have context := SpliceStep.natArg code typed slot inside
  rwa [overwrite_same_slot] at context

private theorem disjoint_beta_splice_args (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → Term Γ d .nat) (betaIndex spliceIndex : Fin n) (distinct : betaIndex ≠ spliceIndex)
    {betaValue spliceValue : Term Γ d .nat}
    (ordinary : BetaStep (args betaIndex) betaValue) (splice : SpliceStep (args spliceIndex) spliceValue) :
    ∃ joined,
      SpliceStep (.natOp code typed (updateNatArg args betaIndex betaValue)) joined ∧
      BetaStep (.natOp code typed (updateNatArg args spliceIndex spliceValue)) joined := by
  let afterBeta := updateNatArg args betaIndex betaValue
  refine ⟨Term.natOp code typed (updateNatArg afterBeta spliceIndex spliceValue), ?_, ?_⟩
  · apply SpliceStep.natArg
    simpa [afterBeta, updateNatArg, Ne.symm distinct] using splice
  · unfold afterBeta
    rw [commute_distinct_updates args betaIndex spliceIndex distinct]
    apply BetaStep.natArg
    simpa [updateNatArg, distinct] using ordinary

/-- Every ordinary-beta/splice peak joins. The beta-first branch may
    follow several splices after a nonaffine cut, while the splice-first
    branch takes a single ordinary beta step. -/
theorem beta_splice_peak {source betaResult spliceResult : Term Γ d A}
    (ordinary : BetaStep source betaResult) (splice : SpliceStep source spliceResult) :
    ∃ joined, SpliceSteps betaResult joined ∧ BetaStep spliceResult joined := by
  induction ordinary with
  | head body argument =>
    cases splice with
    | appFun functionSplice =>
      cases functionSplice with
      | lam bodySplice =>
        obtain ⟨fromBeta, fromSplice⟩ := beta_head_splice_body bodySplice argument
        exact ⟨_, .single fromBeta, fromSplice⟩
    | appArg argSplice =>
      obtain ⟨fromBeta, fromSplice⟩ := beta_head_splice_argument body (.single argSplice)
      exact ⟨_, fromBeta, fromSplice⟩
  | lam under ih =>
    cases splice with
    | lam inner =>
      obtain ⟨joined, fromBeta, fromSplice⟩ := ih inner
      exact ⟨.lam joined, fromBeta.lift Term.lam (fun move => .single (.lam move)), .lam fromSplice⟩
  | @appFun Γ d A B function betaFunction argument move ih =>
    cases splice with
    | appFun inner =>
      obtain ⟨joined, fromBeta, fromSplice⟩ := ih inner
      exact ⟨.app joined argument, fromBeta.lift (fun f => Term.app f argument) (fun step => .single (.appFun step)),
        .appFun fromSplice⟩
    | appArg inner => exact ⟨_, .single (.appArg inner), .appFun move⟩
  | @appArg Γ d A B function argument betaArgument move ih =>
    cases splice with
    | appFun inner => exact ⟨_, .single (.appFun inner), .appArg move⟩
    | appArg inner =>
      obtain ⟨joined, fromBeta, fromSplice⟩ := ih inner
      exact ⟨.app function joined, fromBeta.lift (Term.app function) (fun step => .single (.appArg step)),
        .appArg fromSplice⟩
  | @natArg n d Γ code typed args index result move ih =>
    cases splice with
    | splice outerCode outerTyped outer slot innerCode innerTyped inner selected =>
      obtain ⟨joined, fromSplice, fromBeta⟩ := splice_root_beta_peak outerCode outerTyped outer slot
        innerCode innerTyped inner selected (.natArg outerCode outerTyped index move)
      exact ⟨joined, .single fromBeta, fromSplice⟩
    | natArg _ _ spliceIndex inner =>
      by_cases same : spliceIndex = index
      · subst spliceIndex
        obtain ⟨joined, fromBeta, fromSplice⟩ := ih inner
        exact ⟨.natOp code typed (updateNatArg args index joined),
          splice_path_at_overwritten_slot code typed args index fromBeta,
          beta_at_overwritten_slot code typed args index fromSplice⟩
      · obtain ⟨joined, fromBeta, fromSplice⟩ :=
          disjoint_beta_splice_args code typed args index spliceIndex (Ne.symm same) move inner
        exact ⟨joined, .single fromBeta, fromSplice⟩

end NatCubical.SimpleFunctions
