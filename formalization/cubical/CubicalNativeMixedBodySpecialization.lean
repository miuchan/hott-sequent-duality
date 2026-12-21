import CubicalNativeMixedCutPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)

variable {old middle new : Presheaf.{0}} {k m n : Nat}
  {source : Telescope old k} {intermediate : Telescope middle m} {target : Telescope new n}

private theorem structural_steps {first next : NativeCutProof target} (path : ReductionPath Step first next) :
    ReductionPath NativeWithCutSpecialization first next :=
  path.lift id (fun edge => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl edge))))))))

private theorem specialize_composite_directed (body : NativeCutProof source) (intermediate : Telescope middle m)
    (target : Telescope new n) {innermost : Map middle old} {outermost : Map new middle}
    (first : MixedSubstitution.Code middle source innermost) (next : MixedSubstitution.Code new intermediate outermost)
    (nonleaf : body.proof.tree ≠ .node .leaf []) :
    NativeWithCutSpecialization (body.stagedStructuralSpecialization intermediate target innermost outermost)
      (body.structuralSpecialization target (outermost.thenMap innermost)) :=
  .inl (CompositeSpecializationCoherence.witnessed intermediate body first next nonleaf (.refl _)).contextual

/-- Pushing an outer structural cut past an already-specialized
principal move uses the same principal choice on the composed code.
The principal target may be a leaf: its two actual outputs still join. -/
private theorem respecialized_principal_peak {first next : NativeCutProof source}
    {inner : Map middle old} {outer : Map new middle}
    (innerCode : MixedSubstitution.Code middle source inner) (outerCode : MixedSubstitution.Code new intermediate outer)
    (nonleaf : first.proof.tree ≠ .node .leaf [])
    (atComposite : NativeWithCutSpecialization (first.structuralSpecialization target (outer.thenMap inner))
      (next.structuralSpecialization target (outer.thenMap inner))) :
    ReductionJoin NativeWithCutSpecialization
      ((first.structuralSpecialization intermediate inner).structuralSpecialization target outer)
      ((next.structuralSpecialization intermediate inner).underSubstitution target outerCode) := by
  obtain ⟨common, fromStaged, fromDirect⟩ := nativeComposite_structural_join_all next intermediate target innerCode outerCode
  exact ⟨common, .more (specialize_composite_directed first intermediate target innerCode outerCode nonleaf)
    (.more atComposite fromDirect),
    (structural_steps ((next.structuralSpecialization intermediate inner).structuralSpecialization_reaches target outerCode)).trans fromStaged⟩

private theorem admit_specialized_step {first next : NativeCutProof target}
    (move : Compatible specializedBoundaryRoots first next) : NativeWithCutSpecialization first next := by
  have fusion := move.weakenRoots (larger := nativeFusionRoots) (fun edge => .inl (.inl edge))
  have old : NativeWithAdministrativeCoherence first next := .inl (.inl (.inl (.inl (.inr fusion))))
  exact .inl (.inl old)

/-- All root boundary repairs commute with a further structural cut.
This covers an actual selected Glue base or full Kan wall, including
its ordered table, chosen formation, and exact comparison data. -/
theorem structural_body_boundaryReplay_root {first next : NativeCutProof intermediate}
    (move : boundaryHeadSpecializationPackedRoots.moves first next)
    {outer : Map new middle} (outerCode : MixedSubstitution.Code new intermediate outer) :
    ReductionJoin NativeWithCutSpecialization (first.structuralSpecialization target outer)
      (next.underSubstitution target outerCode) := by
  have replay : PrincipalSpecializationReplay boundaryHeadPackedRoots first next := move
  cases replay with
  | @afterCut original originalCount originalScope change innerCode originalProof result beta =>
    have nonleaf : originalProof.proof.tree ≠ NativeJudgement.RuleTree.node .leaf [] := by
      rcases beta with glue | kan
      · cases glue <;> intro impossible <;> cases impossible
      · cases kan; intro impossible; cases impossible
    have residual : PrincipalSpecializationReplay boundaryHeadPackedRoots
        (_ : NativeCutProof target) _ := .afterCut (innerCode.precompose outer) beta
    have compatible := boundaryHeadSpecializationPackedRoots.compatible residual
      (residual.preserves_inferredMember boundaryHeadPackedRoots_preservesJudgement)
    exact respecialized_principal_peak innerCode outerCode nonleaf (.inl (.inl (.inr compatible)))

/-- The actual computed Path beta residual can itself be specialized
again, along an arbitrary further typed mixed substitution. -/
theorem structural_body_computedPathReplay_root {first next : NativeCutProof intermediate}
    (move : PathSpecializationReplay first next)
    {outer : Map new middle} (outerCode : MixedSubstitution.Code new intermediate outer) :
    ReductionJoin NativeWithCutSpecialization (first.structuralSpecialization target outer)
      (next.underSubstitution target outerCode) := by
  cases move with
  | afterCut innerCode body position selected =>
    have residual : PathSpecializationReplay (target := target) _ _ :=
      .afterCut (innerCode.precompose outer) body position selected
    have compatible := pathSpecializationReplayPackedRoots.compatible residual residual.preserves_inferredMember
    have retained := admit_specialized_step (compatible.weakenRoots
      (larger := specializedBoundaryRoots) (fun edge => .inl (.inr edge)))
    exact respecialized_principal_peak innerCode outerCode (by intro impossible; cases impossible) retained

/-- The actual dependent Pi/Sigma principal repair also commutes
with a further structural cut, including the selected dependent right projection. -/
theorem structural_body_ordinaryReplay_root {first next : NativeCutProof intermediate}
    (move : OrdinarySpecializationReplay first next)
    {outer : Map new middle} (outerCode : MixedSubstitution.Code new intermediate outer) :
    ReductionJoin NativeWithCutSpecialization (first.structuralSpecialization target outer)
      (next.underSubstitution target outerCode) := by
  cases move with
  | @afterCut original originalCount originalScope change innerCode originalProof result beta =>
    have nonleaf : originalProof.proof.tree ≠ NativeJudgement.RuleTree.node .leaf [] := by
      cases beta <;> intro impossible <;> cases impossible
    have residual : OrdinarySpecializationReplay (target := target) _ _ :=
      .afterCut (innerCode.precompose outer) beta
    have compatible := ordinarySpecializationReplayPackedRoots.compatible residual residual.preserves_inferredMember
    have retained := admit_specialized_step (compatible.weakenRoots (larger := specializedBoundaryRoots) Or.inr)
    exact respecialized_principal_peak innerCode outerCode nonleaf retained

/-- An unretagged identity restoration under a further outer cut is
joined by the actual specialization along the composite code. -/
theorem structural_body_identityReplay_root {A : Small middle} {a : Section A}
    (body : NativeJudgement false intermediate a) (nonleaf : body.tree ≠ .node .leaf [])
    {outer : Map new middle} (outerCode : MixedSubstitution.Code new intermediate outer) :
    let body := packedCutFree body
    ReductionJoin NativeWithCutSpecialization
      ((body.structuralSpecialization intermediate (Map.identityMap middle)).structuralSpecialization target outer)
      (body.underSubstitution target outerCode) := by
  intro freeBody
  have nativeNonleaf : freeBody.proof.tree ≠ .node .leaf [] := by
    change body.allowCuts.tree ≠ _
    rw [← NativeJudgement.eliminate_tree body.allowCuts, NativeJudgement.allowCuts_eliminate]
    exact nonleaf
  let unit := MixedSubstitution.Code.factor intermediate (Map.identityMap middle)
  have moves := specialize_composite_directed freeBody intermediate target unit outerCode nativeNonleaf
  have mapEq : outer.thenMap (Map.identityMap middle) = outer := Map.equal_of_apply_eq fun _ => rfl
  rw [mapEq] at moves
  exact ⟨_, .single moves, structural_steps (freeBody.structuralSpecialization_reaches target outerCode)⟩

/-- The unretagged composite repair under a further cut is joined
by the two actual association schedules and dependent code composition. -/
theorem structural_body_compositeReplay_root {last : Presheaf.{0}} {p : Nat}
    (body : NativeCutProof source) (intermediate : Telescope middle m) (target : Telescope new n)
    (destination : Telescope last p)
    {firstMap : Map middle old} {nextMap : Map new middle} {lastMap : Map last new}
    (first : MixedSubstitution.Code middle source firstMap)
    (next : MixedSubstitution.Code new intermediate nextMap)
    (outer : MixedSubstitution.Code last target lastMap)
    (nonleaf : body.proof.tree ≠ .node .leaf []) :
    ReductionJoin NativeWithCutSpecialization
      ((body.stagedStructuralSpecialization intermediate target firstMap nextMap).structuralSpecialization destination lastMap)
      ((body.structuralSpecialization target (nextMap.thenMap firstMap)).underSubstitution destination outer) := by
  let onePass := body.structuralSpecialization intermediate firstMap
  have keepsHead : onePass.proof.tree ≠ .node .leaf [] := by
    change (body.structuralSpecialization intermediate firstMap).proof.tree ≠ _
    rw [structuralSpecialization_tree]
    exact nonleaf
  have combineLast := specialize_composite_directed onePass target destination next outer keepsHead
  have combineFirst := specialize_composite_directed body intermediate destination first (next.precompose lastMap) nonleaf
  let direct := body.structuralSpecialization target (nextMap.thenMap firstMap)
  have execute := structural_steps (direct.structuralSpecialization_reaches destination outer)
  have combineAll := specialize_composite_directed body target destination (first.precompose nextMap) outer nonleaf
  have mapAssociative : (lastMap.thenMap nextMap).thenMap firstMap = lastMap.thenMap (nextMap.thenMap firstMap) :=
    Map.equal_of_apply_eq fun _ => rfl
  rw [mapAssociative] at combineFirst
  unfold stagedStructuralSpecialization at combineLast combineFirst combineAll ⊢
  exact ⟨_, .more combineLast (.single combineFirst), execute.trans (.single combineAll)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
