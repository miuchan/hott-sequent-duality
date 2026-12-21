import CubicalNativeNatNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization

open RecursiveSystemTerms (pack)
open SimpleFunctions (ReductionPath)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- A step selector supplies an actual decreasing step, or certifies that none of the strategy rules applies. -/
inductive Choice (source : NativeCutProof scope) where
  | next (target : NativeCutProof scope) (legal : Strategy source target)
  | done (terminal : ∀ target, ¬ Strategy source target)

structure Run (source : NativeCutProof scope) where
  last : NativeCutProof scope
  trace : ReductionPath Strategy source last
  terminal : ∀ target, ¬ ContextualNatBoundaryComputation last target
  reads : last.inferredMember = source.inferredMember

/-- The normalization loop uses the rank-decreasing proof, independently of how a legal step is selected. -/
def run (choose : ∀ source : NativeCutProof scope, Choice source) (source : NativeCutProof scope) : Run source :=
  strategy_stronglyNormalizing.fix (C := Run) (fun first loop =>
    match choose first with
    | .done terminal => ⟨first, .refl first, fun _ edge => by
        obtain ⟨next, allowed⟩ := strategy_progress edge
        exact terminal next allowed, rfl⟩
    | .next next legal =>
      let result := loop next legal
      ⟨result.last, .more legal result.trace, result.terminal,
        result.reads.trans (natBoundary_trace_reads (ReductionPath.single (strategy_includes legal))).symm⟩) source

structure ReadingRun (source : NativeCutProof scope) where
  last : SurfaceReading scope
  trace : ReductionPath Strategy source (ofReading last)
  terminal : ∀ target, ¬ ContextualNatBoundaryComputation (ofReading last) target
  reads : last.inferredMember = source.inferredMember

/-- Read the exact cut-free result of a run. A remaining explicit cut would give an innermost strategy step. -/
noncomputable def Run.readback {source : NativeCutProof scope} (run : Run source) : ReadingRun source := by
  have cutFree : ∀ next, ¬ NativeJudgement.InnermostCut run.last.proof next := by
    intro next step
    exact run.terminal (pack next) (.inl (.atProof step))
  have unchanged : ofReading run.last.normalReading = run.last := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk run.last.type run.last.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal run.last.proof cutFree).symm
  refine ⟨run.last.normalReading, ?_, ?_, (ofReading_inferred_exact run.last.normalReading).symm.trans
    ((congrArg NativeCutProof.inferredMember unchanged).trans run.reads)⟩
  · rw [unchanged]
    exact run.trace
  · rw [unchanged]
    exact run.terminal

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization
