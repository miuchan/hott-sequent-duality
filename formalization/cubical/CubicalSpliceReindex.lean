import CubicalContextualMixedPeaks

namespace NatCubical.SimpleFunctions

open BoundSides (CubeSub Expr Typed)

theorem spliceEnvironment_reindex (sub : CubeSub d e) (slot : Fin (n+1))
    (inner : Expr m d) (index : Fin (n+1)) :
    BoundSides.substituteCube sub (spliceEnvironment slot inner index) =
      spliceEnvironment slot (BoundSides.substituteCube sub inner) index := by
  by_cases selected : index = slot
  · subst index
    rw [spliceEnvironment_here, spliceEnvironment_here, BoundSides.replace_substituteCube]
    rfl
  · rw [spliceEnvironment_other _ _ _ selected, spliceEnvironment_other _ _ _ selected]
    rfl

/-- Splicing commutes literally with arbitrary De Morgan substitutions on
    the dimension context. The ordinary slot order does not change. -/
theorem spliceNative_reindex (sub : CubeSub d e) (outerCode : Expr (n+1) d)
    (outerTyped : Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat) :
    (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner).reindex sub =
      spliceNative (BoundSides.substituteCube sub outerCode) (outerTyped.substituteCube sub)
        (fun i => (outer i).reindex sub) slot (BoundSides.substituteCube sub innerCode) (innerTyped.substituteCube sub)
        (fun i => (inner i).reindex sub) := by
  let leftCode := BoundSides.replace (spliceEnvironment slot innerCode) outerCode
  let left : OpenNativeCode (n+m) e :=
    ⟨BoundSides.substituteCube sub leftCode, (outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerTyped)).substituteCube sub⟩
  let rightCode := BoundSides.replace (spliceEnvironment slot (BoundSides.substituteCube sub innerCode))
    (BoundSides.substituteCube sub outerCode)
  let right : OpenNativeCode (n+m) e :=
    ⟨rightCode, (outerTyped.substituteCube sub).replaceTerms _ (spliceEnvironment_typed slot (innerTyped.substituteCube sub))⟩
  change left.applyTo (fun i => (spliceArgs outer slot inner i).reindex sub) =
    right.applyTo (spliceArgs (fun i => (outer i).reindex sub) slot (fun i => (inner i).reindex sub))
  rw [spliceArgs_map]
  have identical : left = right := by
    apply OpenNativeCode.ext_code
    change BoundSides.substituteCube sub leftCode = rightCode
    dsimp only [leftCode, rightCode]
    rw [BoundSides.replace_substituteCube]
    congr 1
    funext i
    exact spliceEnvironment_reindex sub slot innerCode i
  rw [identical]

theorem SpliceStep.reindex {left right : Term Γ d A} (move : SpliceStep left right)
    (sub : CubeSub d e) : SpliceStep (left.reindex sub) (right.reindex sub) := by
  induction move generalizing e with
  | splice oc ot outer slot ic it inner selected =>
    rw [spliceNative_reindex]
    exact .splice _ (ot.substituteCube sub) _ slot _ (it.substituteCube sub) _
      (congrArg (Term.reindex sub) selected)
  | lam _ ih => exact .lam (ih sub)
  | appFun _ ih => exact .appFun (ih sub)
  | appArg _ ih => exact .appArg (ih sub)
  | natArg code typed index _ ih =>
    simp only [Term.reindex, map_updateNatArg]
    exact .natArg _ _ index (ih sub)

theorem SpliceSteps.reindex {left right : Term Γ d A} (path : SpliceSteps left right)
    (sub : CubeSub d e) : SpliceSteps (left.reindex sub) (right.reindex sub) :=
  path.lift (Term.reindex sub) (fun move => .single (move.reindex sub))

theorem SpliceMixedStep.reindex_join {left right : Term Γ d A} (step : SpliceMixedStep left right)
    (sub : CubeSub d e) : SpliceMixedJoin (left.reindex sub) (right.reindex sub) := by
  cases step with
  | splice splice => exact ⟨_, .single (.splice (splice.reindex sub)), .refl _⟩
  | mixed step =>
    have path : MixedSteps left right := .single step
    obtain ⟨joined, fromLeft, fromRight⟩ := path.reindex_joinable sub
    exact ⟨joined, fromLeft.toSpliceMixed, fromRight.toSpliceMixed⟩

theorem spliceMixedJoin_trans_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    {left middle right : Term Γ d A} (first : SpliceMixedJoin left middle) (second : SpliceMixedJoin middle right) :
    SpliceMixedJoin left right := by
  obtain ⟨a, fromLeft, middleToA⟩ := first
  obtain ⟨b, middleToB, fromRight⟩ := second
  obtain ⟨c, fromA, fromB⟩ := SpliceMixedSteps.confluent_of_splice_roots apart nested middleToA middleToB
  exact ⟨c, fromLeft.trans fromA, fromRight.trans fromB⟩

theorem SpliceMixedSteps.reindex_join_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    {left right : Term Γ d A} (path : SpliceMixedSteps left right) (sub : CubeSub d e) :
    SpliceMixedJoin (left.reindex sub) (right.reindex sub) := by
  induction path with
  | refl => exact ReductionJoin.refl _ _
  | more step _ ih => exact spliceMixedJoin_trans_of_splice_roots apart nested (step.reindex_join sub) ih

theorem SpliceMixedJoin.normalForms_eq_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    {left right : Term Γ d A} (peak : SpliceMixedJoin left right) :
    (normalizeSpliceMixed left).result = (normalizeSpliceMixed right).result := by
  obtain ⟨joined, fromLeft, fromRight⟩ := peak
  let normal := normalizeSpliceMixed joined
  have first := normalizeSpliceMixed_unique_of_splice_roots apart nested (fromLeft.trans normal.reached) normal.normal
  have second := normalizeSpliceMixed_unique_of_splice_roots apart nested (fromRight.trans normal.reached) normal.normal
  exact first.trans second.symm

/-- Reindexing may expose additional computations. Once all critical
    splices join, normalizing again after reindexing gives the same literal
    result before or after source normalization. -/
theorem normalizeSpliceMixed_reindex_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    (term : Term Γ d A) (sub : CubeSub d e) :
    (normalizeSpliceMixed (term.reindex sub)).result =
      (normalizeSpliceMixed ((normalizeSpliceMixed term).result.reindex sub)).result :=
  ((normalizeSpliceMixed term).reached.reindex_join_of_splice_roots apart nested sub).normalForms_eq_of_splice_roots apart nested

end NatCubical.SimpleFunctions
