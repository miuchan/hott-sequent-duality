import CubicalSpliceAssociativity
import CubicalSpliceReindex

namespace NatCubical.SimpleFunctions

private theorem distinctPrincipalSplices : DistinctRootSplices := by
  intro Γ n m k d code typed args first a aTyped aArgs second b bTyped bArgs apart selectsA selectsB
  cases n with
  | zero =>
    have same : first = second := Fin.ext (by
      have firstBound := first.isLt
      have secondBound := second.isLt
      omega)
    exact (apart same).elim
  | succ n =>
    obtain ⟨join, fromFirst, fromSecond⟩ := splice_splice_distinct code typed args first second apart
      a aTyped aArgs b bTyped bArgs selectsA selectsB
    exact ⟨join, .single (.splice fromFirst), .single (.splice fromSecond)⟩

private theorem nestedPrincipalSplices : NestedRootSplices := by
  intro Γ n m k d code typed args slot middle middleTyped middleArgs subslot inner innerTyped innerArgs _ selected
  obtain ⟨join, fromFirst, fromSecond⟩ := splice_splice_nested code typed args slot middle middleTyped middleArgs
    subslot inner innerTyped innerArgs selected
  exact ⟨join, .single (.splice fromFirst), .single (.splice fromSecond)⟩

theorem SpliceMixedStep.local_peak {source left right : Term Γ d A}
    (first : SpliceMixedStep source left) (second : SpliceMixedStep source right) : SpliceMixedJoin left right :=
  first.peak_of_critical
    (nativeRootPeaks_of_splices (twoRootSplices_of_distinct distinctPrincipalSplices) nestedPrincipalSplices)
    betaSpliceMixedPeaks second

/-- The combined ordinary beta, uniform preparation and ordered-splice
    relation is literally confluent in every simple term and cube context. -/
theorem SpliceMixedSteps.confluent {source left right : Term Γ d A}
    (toLeft : SpliceMixedSteps source left) (toRight : SpliceMixedSteps source right) : SpliceMixedJoin left right :=
  ReductionPath.newman (spliceMixedStep_wellFounded Γ d A) SpliceMixedStep.local_peak toLeft toRight

theorem normalizeSpliceMixed_unique {source result : Term Γ d A} (reduced : SpliceMixedSteps source result)
    (normal : ∀ next, ¬ SpliceMixedStep result next) : (normalizeSpliceMixed source).result = result :=
  normalizeSpliceMixed_unique_of_local SpliceMixedStep.local_peak reduced normal

theorem SpliceMixedJoin.normalForms_eq {left right : Term Γ d A} (joined : SpliceMixedJoin left right) :
    (normalizeSpliceMixed left).result = (normalizeSpliceMixed right).result :=
  joined.normalForms_eq_of_splice_roots distinctPrincipalSplices nestedPrincipalSplices

theorem SpliceMixedSteps.normalForms_eq {left right : Term Γ d A} (path : SpliceMixedSteps left right) :
    (normalizeSpliceMixed left).result = (normalizeSpliceMixed right).result :=
  SpliceMixedJoin.normalForms_eq ⟨right, path, .refl right⟩

theorem normalizeSpliceMixed_idempotent (term : Term Γ d A) :
    (normalizeSpliceMixed (normalizeSpliceMixed term).result).result = (normalizeSpliceMixed term).result :=
  normalizeSpliceMixed_unique (.refl _) (normalizeSpliceMixed term).normal

theorem spliceMixedJoin_iff_normalForms_eq (left right : Term Γ d A) :
    SpliceMixedJoin left right ↔ (normalizeSpliceMixed left).result = (normalizeSpliceMixed right).result := by
  constructor
  · exact SpliceMixedJoin.normalForms_eq
  · intro same
    exact ⟨(normalizeSpliceMixed left).result, (normalizeSpliceMixed left).reached, same.symm ▸ (normalizeSpliceMixed right).reached⟩

theorem SpliceMixedSteps.reindex_join {left right : Term Γ d A} (path : SpliceMixedSteps left right)
    (sub : BoundSides.CubeSub d e) : SpliceMixedJoin (left.reindex sub) (right.reindex sub) :=
  path.reindex_join_of_splice_roots distinctPrincipalSplices nestedPrincipalSplices sub

theorem normalizeSpliceMixed_reindex (term : Term Γ d A) (sub : BoundSides.CubeSub d e) :
    (normalizeSpliceMixed (term.reindex sub)).result =
      (normalizeSpliceMixed ((normalizeSpliceMixed term).result.reindex sub)).result :=
  normalizeSpliceMixed_reindex_of_splice_roots distinctPrincipalSplices nestedPrincipalSplices term sub

end NatCubical.SimpleFunctions
