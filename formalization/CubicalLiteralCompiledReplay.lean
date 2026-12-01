import CubicalNativeCompatibleConversion
import CubicalNormalizedCompiledContextReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionPath)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- A conversion may be used at a checking position only if its two
endpoints have the same literal formation. Its witness may pass
through other formations in the underlying native system. -/
def literalCompatibleRoots (base : NativeJudgement.RootRelation) : NativeJudgement.RootRelation :=
  ⟨fun before after => before.formation = after.formation ∧
    SymmetricConversion (Compatible base) ⟨_, _, before⟩ ⟨_, _, after⟩⟩

def literalCompatibleComputations (base : NativeJudgement.RootRelation) : ExactNativeComputations :=
  ⟨literalCompatibleRoots base, fun witness => witness.1⟩

private theorem literalCompatibleStep_expands {base : NativeJudgement.RootRelation}
    (cuts : NativeJudgement.innermostCutRoots.Subset base) {first next : NativeCutProof s}
    (move : ContextualComputation (literalCompatibleComputations base).roots first next) :
    SymmetricConversion (Compatible base) first next := by
  rcases move with structural | contextual
  · cases structural with
    | atProof step => exact .single (.inl (.atProof (step.toCompatible.weakenRoots cuts)))
  · apply Compatible.expand_conversion (old := base) (new := literalCompatibleRoots base) _ contextual
    intro _ _ _ _ _ _ _ root
    exact Compatible.symmetricConversion_atProof_iff.mp root.2

def LiteralReadingReplay (base : NativeJudgement.RootRelation) (first next : SurfaceReading s) : Prop :=
  first.inferredMember = next.inferredMember ∧
    SymmetricConversion (Compatible base) (ofReading first) (ofReading next)

theorem LiteralReadingReplay.to_compiled {base : NativeJudgement.RootRelation} {first next : SurfaceReading s}
    (replay : LiteralReadingReplay base first next) :
    CompiledReadingConversion first next (literalCompatibleComputations base) := by
  cases first with
  | mk firstType firstValue firstTerm =>
    cases next with
    | mk nextType nextValue nextTerm =>
      obtain ⟨same, path⟩ := replay
      obtain ⟨types, values, _⟩ := InferredMember.mk.inj same
      change firstType = nextType at types
      subst nextType
      have equal : firstValue = nextValue := eq_of_heq values
      subst nextValue
      have aligned : (ofReading (.ofDecorated firstTerm)).inferredMember =
          (ofReading (.ofDecorated nextTerm)).inferredMember :=
        (ofReading_inferred_exact _).trans (same.trans (ofReading_inferred_exact _).symm)
      have sameFormation := eq_of_heq (InferredMember.mk.inj aligned).2.2
      exact .single (.inl (.inr (.atProof (.root ⟨sameFormation, path⟩))))

theorem CompiledReadingConversion.to_literal {base : NativeJudgement.RootRelation}
    (cuts : NativeJudgement.innermostCutRoots.Subset base) {first next : SurfaceReading s}
    (replay : CompiledReadingConversion first next (literalCompatibleComputations base)) :
    LiteralReadingReplay base first next :=
  ⟨replay.preserves_inferred, replay.lift id (fun edge => edge.elim (literalCompatibleStep_expands cuts)
    (fun reverse => (literalCompatibleStep_expands cuts reverse).reverse))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
