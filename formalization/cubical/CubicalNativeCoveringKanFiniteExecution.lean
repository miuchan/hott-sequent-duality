import CubicalNativeUnifiedCoveringKan
import CubicalNativeFiniteResidualExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanFiniteExecution

open NativeCutProof.NatNormalization
open ResidualReceiptCatalogue (View)
open ResidualReceiptDiscovery (Hints)
open WrittenNat (Recognizer)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {Key : Type u} [DecidableEq Key]
  (view : View Key) (hints : Hints) (checks : Integrated.Partial.Query) {host : Host} {recognizer : Recognizer}

/-- Preserve the actual covering Kan prefix and execute its chosen
target in the independently validated finite residual table. -/
structure Result (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) where
  candidate : CoveringKan.Candidate host recognizer written
  tail : FiniteResidualExecution.Collection view hints checks candidate.target

theorem Result.compiles {written : Written scope decls goal} (result : Result view hints checks host recognizer written) :
    NativeTerms.compile host recognizer written = some result.candidate.initial := result.candidate.compiles

theorem Result.terminal {written : Written scope decls goal} (result : Result view hints checks host recognizer written) :
    ∀ next, ¬ Integrated.Full result.tail.normal.last next := result.tail.normal.terminal

theorem Result.reads {written : Written scope decls goal} (result : Result view hints checks host recognizer written) :
    result.tail.normal.last.inferredMember = result.candidate.initial.inferredMember :=
  result.tail.normal.reads.trans result.candidate.reduction.reads.symm

/-- The covering prefix and exact residual steps preserve the
original symmetric conversion. The directed Integrated terminal
certificate applies to the residual tail. -/
theorem Result.originalConversion {written : Written scope decls goal} (result : Result view hints checks host recognizer written) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      result.candidate.initial result.tail.normal.last :=
  result.candidate.reduction.replays.trans (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital result.tail.normal.reads.symm))

noncomputable def collectWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (written : Written scope decls goal) : Option (Result view hints checks host recognizer written) :=
  (CoveringKan.readWritten host recognizer bases written).bind fun candidate =>
    (FiniteResidualExecution.collect view hints checks candidate.target).map fun tail => ⟨candidate, tail⟩

theorem collectWritten_iff (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases) (written : Written scope decls goal) :
    (collectWritten view hints checks host recognizer bases written).isSome = true ↔
      ∃ candidate : CoveringKan.Candidate host recognizer written,
        CoveringKan.readWritten host recognizer bases written = some candidate ∧
          ∃ selected : List (FiniteResidualExecution.State view scope),
            FiniteResidualExecution.validate view selected hints checks = true ∧
              FiniteResidualExecution.InTable view selected candidate.target := by
  unfold collectWritten
  cases CoveringKan.readWritten host recognizer bases written with
  | none => simp
  | some candidate =>
    simp only [Option.bind_some, Option.isSome_map, Option.some.injEq, exists_eq_left']
    exact FiniteResidualExecution.collect_iff_exists_validated view hints checks candidate.target

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanFiniteExecution
