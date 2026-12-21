import CubicalNativeGeneratedContextualNormalization
import CubicalNativeUnifiedRussellExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeExecution

open WrittenNat (Recognizer)
open GeneratedFormation (Names Resolver)
open NativeCutProof.NatNormalization
open NativeTerms (GuardBases normalizePartialWithContextualKan)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement}

abbrev TermResult (scope : Telescope c n) (checks : Integrated.Partial.LocalChecks) :=
  (proof : NativeCutProof scope) × Integrated.Partial.Run checks.query proof

/-- Each original judgment runs in its own typed lane. Term execution
    retains its exact reduction and unresolved premises, while formation
    and code execution retain the original selected Russell judgment. -/
def Result (host : Host) (recognizer : Recognizer) (checks : Integrated.Partial.LocalChecks) :
    {goal : Goal c mode} → Written scope decls goal → Type 1 := fun {goal} written =>
  match goal, written with
  | .synth, _ | .check _, _ => TermResult scope checks
  | .russell _, written => NativeRussell.Run host recognizer written

noncomputable def run (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    (checks : Integrated.Partial.LocalChecks) {goal : Goal c mode} (written : Written scope decls goal) :
    Option (Result host recognizer checks written) :=
  match goal, written with
  | .synth, written | .check _, written => normalizePartialWithContextualKan host recognizer resolve bases written checks
  | .russell _, written => NativeRussell.run host recognizer written

def Observation (goal : Goal c mode) : Type 1 :=
  match goal with
  | .synth | .check _ => InferredMember c
  | .russell kind => NativeRussell.Observation kind c

def observeOutput : (goal : Goal c mode) → Output scope goal → Observation goal
  | .synth, reading => reading.inferredMember
  | .check _, reading => (SurfaceReading.ofDecorated reading.term).inferredMember
  | .russell kind, entry => NativeRussell.observe kind entry

def readResult {host : Host} {recognizer : Recognizer} {checks : Integrated.Partial.LocalChecks} :
    {goal : Goal c mode} → {written : Written scope decls goal} → Result host recognizer checks written → Option (Observation goal)
  | .synth, _, output | .check _, _, output => some output.2.last.inferredMember
  | .russell _, _, output => output.execution.result

/-- Every accepted original judgment has an execution that retains its
    observation. In the term lanes this theorem retains the full selected
    member, including when more principal receipts are still pending. -/
theorem run_reads (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    (checks : Integrated.Partial.LocalChecks) {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal}
    (checked : Written.Checks host recognizer written output) :
    ∃ result, run host recognizer resolve bases checks written = some result ∧ readResult result = some (observeOutput goal output) := by
  cases goal with
  | synth =>
    obtain ⟨result, found, reads⟩ := NativeTerms.normalizePartialWith_reads host recognizer checks checked rfl
      (NativeTerms.readGeneratedWithContextualKan host recognizer resolve bases written)
    exact ⟨result, found, congrArg some reads⟩
  | check form =>
    obtain ⟨result, found, reads⟩ := NativeTerms.normalizePartialWith_reads host recognizer checks checked rfl
      (NativeTerms.readGeneratedWithContextualKan host recognizer resolve bases written)
    exact ⟨result, found, congrArg some reads⟩
  | russell kind =>
    obtain ⟨result, returned, _, observed⟩ := NativeRussell.run_complete checked
    exact ⟨result, returned, observed⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeExecution
