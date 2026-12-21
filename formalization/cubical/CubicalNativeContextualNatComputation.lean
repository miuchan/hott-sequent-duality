import CubicalNativeDependentNatSubstitution
import CubicalNativeBoundaryComputation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat (Methods natural zero zeroProof successorProof
  eliminateProof zeroReduct successorReduct stepScope zeroBeta_exact successorBeta_exact)
open RecursiveSystemTerms.DependentNat.Scoped (Read)
open RecursiveSystemTerms.DependentNat.Substitution
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

/-- Primitive dependent Nat equations on literal typed native proofs.
The independently checked zero or successor method is retained in the
reduct. Rebuilding after a cut uses the actual mixed substitution. -/
inductive NatRoot : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {motive : Small (natural c).family.total}
      (form : Derivation _ motive) (methods : Methods motive)
      (checked : NativeJudgement true scope methods.atZero) :
      NatRoot (pack (eliminateProof form methods (zeroProof scope))) (zeroReduct form checked)
  | successor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {motive : Small (natural c).family.total}
      (form : Derivation _ motive) (methods : Methods motive) (predecessor : Read scope)
      (checked : NativeJudgement true (stepScope scope motive) methods.atStep) :
      NatRoot (pack (eliminateProof form methods (successorProof scope predecessor.value)))
        (successorReduct form methods predecessor.value checked)
  | rebuild {old new : Presheaf.{0}} {n k : Nat} {source : Telescope old n} (target : Telescope new k)
      {motive : Small (natural old).family.total} (form : Derivation _ motive) {change : Map new old}
      (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (scrutinee : Read source) :
      NatRoot (cutElimination (target := target) form cut methods scrutinee)
        (rebuildElimination (target := target) form cut methods scrutinee)
  | cutZero {old new : Presheaf.{0}} {n k : Nat} {source : Telescope old n} (target : Telescope new k)
      {motive : Small (natural old).family.total} (form : Derivation _ motive) {change : Map new old}
      (cut : MixedSubstitution.Code new source change) (methods : Methods motive)
      (checked : NativeJudgement true source methods.atZero) :
      NatRoot (cutElimination (target := target) form cut methods (Read.zero source))
        (zeroReduct (movedMotive form change).tree (moveZero (target := target) form cut methods checked))
  | cutSuccessor {old new : Presheaf.{0}} {n k : Nat} {source : Telescope old n} (target : Telescope new k)
      {motive : Small (natural old).family.total} (form : Derivation _ motive) {change : Map new old}
      (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (predecessor : Read source)
      (checked : NativeJudgement true (stepScope source motive) methods.atStep) :
      NatRoot (cutElimination (target := target) form cut methods predecessor.successor)
        (successorReduct (movedMotive form change).tree (movedMethods form change methods) (predecessor.pull target cut).value
          (moveStep (target := target) form cut methods checked))

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}

theorem NatRoot.preserves_inferredMember (step : NatRoot first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | zero form methods checked => exact zeroBeta_exact form methods checked
  | successor form methods predecessor checked => exact successorBeta_exact form methods checked
  | rebuild target form cut methods scrutinee => exact elimination_reads form cut methods scrutinee
  | cutZero target form cut methods checked => exact cut_zero_beta form cut methods checked
  | cutSuccessor target form cut methods predecessor checked => exact cut_successor_beta form cut methods predecessor checked

def natPackedRoots : PackedRoots := ⟨NatRoot⟩

def natBoundaryRoots : NativeJudgement.RootRelation := boundaryPrincipalRoots.union natPackedRoots.align

abbrev ContextualNatBoundaryComputation := ContextualComputation (scope := scope) natBoundaryRoots

theorem NatRoot.contextual (step : NatRoot first next) : ContextualNatBoundaryComputation first next :=
  .inr ((natPackedRoots.compatible step step.preserves_inferredMember).weakenRoots
    (larger := natBoundaryRoots) (fun moved => .inr moved))

theorem natBoundary_of_boundary (step : ContextualBoundaryComputation first next) :
    ContextualNatBoundaryComputation first next :=
  step.elim Or.inl (fun move => .inr (move.weakenRoots (larger := natBoundaryRoots) (fun root => .inl root)))

theorem natBoundaryRoots_preservesFormation : natBoundaryRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation boundaryPrincipalRoots_preservesFormation
    (natPackedRoots.align_preservesFormation NatRoot.preserves_inferredMember)

/-- One simultaneous preservation theorem for native contextual paths
mixing dependent Nat, Π/Σ, declared and computed Path, Glue, and
full-face Kan computations, under any of the actual native premises. -/
theorem natBoundary_trace_reads (trace : ReductionPath ContextualNatBoundaryComputation first next) :
    first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more step rest agrees =>
    exact (contextualComputation_preserves_inferredMember natBoundaryRoots_preservesFormation step).trans agrees

theorem natBoundary_trace_replays (trace : ReductionPath ContextualNatBoundaryComputation first next) :
    SymmetricConversion NativeWithCutSpecialization first next :=
  symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (natBoundary_trace_reads trace))

/-- Mixed telescope substitution is an actual proof context for every
edge of a combined Nat and CCHM trace, including further nested cuts. -/
theorem natBoundary_trace_substitute (trace : ReductionPath ContextualNatBoundaryComputation first next)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) :
    ReductionPath ContextualNatBoundaryComputation (first.underSubstitution target cut) (next.underSubstitution target cut) := by
  apply trace.lift (fun proof => proof.underSubstitution target cut)
  intro left right edge
  apply ReductionPath.single
  apply contextualComputation_iff_compatible.mpr
  cases contextualComputation_iff_compatible.mp edge with
  | atProof move => exact .atProof (.underCut cut move)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
