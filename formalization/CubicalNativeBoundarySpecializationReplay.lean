import CubicalNativeBoundaryComputation
import CubicalNativeDeclaredPathSpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin)
open DependentPaths (computedEndpoints line)

variable {c new : Presheaf.{0}} {n m : Nat} {s : Telescope c n} {target : Telescope new m}

theorem GlueBeta.cutFree_source {first next : NativeCutProof s} (step : GlueBeta first next) :
    ∃ ready : NativeJudgement false s first.member, first.proof = ready.allowCuts := by
  cases step with
  | checked formed base part valid selected =>
    exact ⟨.unglue formed (.glue formed base part valid), rfl⟩
  | identity formed base part valid selected =>
    exact ⟨.unglue formed (.glue formed (.convert formed.base (FibrantIso.identity _) base) part valid), rfl⟩

theorem KanFullBeta.cutFree_source {first next : NativeCutProof s} (step : KanFullBeta first next) :
    ∃ ready : NativeJudgement false s first.member, first.proof = ready.allowCuts := by
  cases step with
  | contract decls checked index full =>
    exact ⟨checked.result.term.read, rfl⟩

def boundaryHeadPackedRoots : PackedRoots := ⟨fun first next => GlueBeta first next ∨ KanFullBeta first next⟩

theorem boundaryHeadPackedRoots_align :
    boundaryHeadPackedRoots.align = gluePackedRoots.align.union kanFullPackedRoots.align :=
  rfl

theorem boundaryHeadPackedRoots_preservesJudgement : boundaryHeadPackedRoots.PreservesJudgement :=
  fun root => root.elim GlueBeta.preserves_inferredMember KanFullBeta.preserves_inferredMember

theorem boundaryHeadPackedRoots_shrinksTree : boundaryHeadPackedRoots.ShrinksTree :=
  fun root => root.elim GlueBeta.treeSize_lt KanFullBeta.treeSize_lt

theorem boundaryHeadPackedRoots_cutFree : boundaryHeadPackedRoots.CutFreeSources :=
  fun root => root.elim GlueBeta.cutFree_source KanFullBeta.cutFree_source

def boundaryHeadSpecializationPackedRoots : PackedRoots :=
  principalSpecializationPackedRoots boundaryHeadPackedRoots

theorem boundaryHeadSpecialization_preservesFormation :
    boundaryHeadSpecializationPackedRoots.align.PreservesFormation :=
  boundaryHeadSpecializationPackedRoots.align_preservesFormation
    (PrincipalSpecializationReplay.preserves_inferredMember boundaryHeadPackedRoots_preservesJudgement)

theorem boundaryHeadSpecialization_decreasesTree : boundaryHeadSpecializationPackedRoots.align.DecreasesTree :=
  boundaryHeadSpecializationPackedRoots.align_decreasesTree
    (PrincipalSpecializationReplay.decreases_tree boundaryHeadPackedRoots_shrinksTree)

/-- The original Glue or whole-wall Kan head can compute before its
outer cut, or the outer cut can build the entire original head first.
The witnessed residual joins those exact proof targets. -/
theorem boundaryHead_specialization_peak_joins {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (principal : GlueBeta first next ∨ KanFullBeta first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let source := first.underSubstitution target outer
    let structural := first.structuralSpecialization target change
    let branch := next.underSubstitution target outer
    Step source structural ∧ Compatible boundaryHeadPackedRoots.align source branch ∧
      ReductionJoin (ContextualComputation (core.union boundaryHeadSpecializationPackedRoots.align)) structural branch :=
  boundaryHeadPackedRoots.specialization_fork_joins boundaryHeadPackedRoots_preservesJudgement
    boundaryHeadPackedRoots_cutFree principal target outer

theorem boundaryHeadSpecialization_conservative {core : NativeJudgement.RootRelation}
    (retains : boundaryHeadPackedRoots.align.Subset core) {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union boundaryHeadSpecializationPackedRoots.align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next :=
  principalSpecialization_conservative boundaryHeadPackedRoots_preservesJudgement
    boundaryHeadPackedRoots_cutFree retains

/-- All principal native heads in the boundary calculus have literal
cut-free inputs. This presentation retains the same already checked
guard, boundary, and formation data. -/
def boundaryPrincipalPackedRoots : PackedRoots :=
  ⟨fun first next =>
    ((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      boundaryHeadPackedRoots.moves first next⟩

theorem boundaryPrincipalPackedRoots_align : boundaryPrincipalPackedRoots.align = boundaryPrincipalRoots :=
  rfl

theorem boundaryPrincipalPackedRoots_preservesJudgement : boundaryPrincipalPackedRoots.PreservesJudgement := by
  intro c n s first next root
  rcases root with (((computed | ordinary) | declared) | boundary)
  · exact computed.preserves_inferredMember
  · exact ordinary.preserves_inferredMember
  · exact declared.preserves_inferredMember
  · exact boundaryHeadPackedRoots_preservesJudgement boundary

theorem boundaryPrincipalPackedRoots_shrinksTree : boundaryPrincipalPackedRoots.ShrinksTree := by
  intro c n s first next root
  rcases root with (((computed | ordinary) | declared) | boundary)
  · cases computed with
    | contract body position code =>
      change sizeOf body.allowCuts.tree <
        sizeOf (NativeJudgement.RuleTree.node .pathApply [NativeJudgement.RuleTree.node .path [body.allowCuts.tree]])
      simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega
  · exact ordinary.treeSize_lt
  · exact declared.treeSize_lt
  · exact boundaryHeadPackedRoots_shrinksTree boundary

theorem boundaryPrincipalPackedRoots_cutFree : boundaryPrincipalPackedRoots.CutFreeSources := by
  intro c n s first next root
  rcases root with (((computed | ordinary) | declared) | boundary)
  · cases computed with
    | contract body position code =>
      exact ⟨.pathApply body.formation (line (computedEndpoints _)) (.path body) position, rfl⟩
  · exact ordinary.cutFree_source
  · exact declared.cutFree_source
  · exact boundaryHeadPackedRoots_cutFree boundary

def boundaryPrincipalSpecializationPackedRoots : PackedRoots :=
  principalSpecializationPackedRoots boundaryPrincipalPackedRoots

theorem boundaryPrincipalSpecialization_preservesFormation :
    boundaryPrincipalSpecializationPackedRoots.align.PreservesFormation :=
  boundaryPrincipalSpecializationPackedRoots.align_preservesFormation
    (PrincipalSpecializationReplay.preserves_inferredMember boundaryPrincipalPackedRoots_preservesJudgement)

theorem boundaryPrincipalSpecialization_decreasesTree :
    boundaryPrincipalSpecializationPackedRoots.align.DecreasesTree :=
  boundaryPrincipalSpecializationPackedRoots.align_decreasesTree
    (PrincipalSpecializationReplay.decreases_tree boundaryPrincipalPackedRoots_shrinksTree)

theorem boundaryPrincipal_specialization_peak_joins {core : NativeJudgement.RootRelation}
    {first next : NativeCutProof s} (principal : boundaryPrincipalPackedRoots.moves first next)
    (target : Telescope new m) {change : Map new c} (outer : MixedSubstitution.Code new s change) :
    let source := first.underSubstitution target outer
    let structural := first.structuralSpecialization target change
    let branch := next.underSubstitution target outer
    Step source structural ∧ Compatible boundaryPrincipalRoots source branch ∧
      ReductionJoin (ContextualComputation (core.union boundaryPrincipalSpecializationPackedRoots.align)) structural branch :=
  boundaryPrincipalPackedRoots.specialization_fork_joins boundaryPrincipalPackedRoots_preservesJudgement
    boundaryPrincipalPackedRoots_cutFree principal target outer

theorem boundaryPrincipalSpecialization_conservative {core : NativeJudgement.RootRelation}
    (retains : boundaryPrincipalRoots.Subset core) {first next : NativeCutProof s} :
    SymmetricConversion (ContextualComputation (core.union boundaryPrincipalSpecializationPackedRoots.align)) first next ↔
      SymmetricConversion (ContextualComputation core) first next :=
  principalSpecialization_conservative boundaryPrincipalPackedRoots_preservesJudgement
    boundaryPrincipalPackedRoots_cutFree retains

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
