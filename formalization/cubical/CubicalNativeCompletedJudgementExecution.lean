import CubicalNativeResidualGapNormalization
import CubicalNativeUnifiedExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CompletedJudgementExecution

open WrittenNat (Recognizer)
open GeneratedFormation (Names Resolver)
open NativeCutProof.NatNormalization
open NativeTerms (GuardBases)
open NativeExecution (Observation observeOutput)
open ResidualReceiptDiscovery (Hints)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {host : Host} {recognizer : Recognizer}

private abbrev TermResult (scope : Telescope c n) := (source : NativeCutProof scope) × Integrated.Result source

/-- The completed term lanes retain a full native terminal, and the
    Russell lanes keep their original prepared formation and schedule. -/
def Result (host : Host) (recognizer : Recognizer) : {goal : Goal c mode} → Written scope decls goal → Type 1 :=
  fun {goal} written => match goal, written with
  | .synth, _ | .check _, _ => TermResult scope
  | .russell _, written => NativeRussell.Run host recognizer written

noncomputable def run (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (Result host recognizer written) :=
  match goal, written with
  | .synth, written | .check _, written =>
    ResidualGapNormalization.normalizeWritten hints checks host recognizer resolve bases written
  | .russell _, written => NativeRussell.run host recognizer written

def observation : {goal : Goal c mode} → {written : Written scope decls goal} →
    Result host recognizer written → Option (Observation goal)
  | .synth, _, result | .check _, _, result => some result.2.last.inferredMember
  | .russell _, _, result => result.execution.result

private theorem term_cutFree (result : TermResult scope) : result.2.last.proof.explicitCuts = 0 := by
  apply (NativeJudgement.InnermostCut.terminal_iff result.2.last.proof).mp
  intro after edge
  exact result.2.terminal (pack after) (.inl (.inl (.inl (.atProof edge))))

/-- The terminal certificate is specific to the returned original
    judgment, including both formation preparation and its ready schedule. -/
def Terminal : {goal : Goal c mode} → {written : Written scope decls goal} → Result host recognizer written → Prop
  | .synth, _, result | .check _, _, result =>
    (∀ next, ¬ Integrated.Full result.2.last next) ∧ result.2.last.proof.explicitCuts = 0
  | .russell _, _, result =>
    (∀ next, ¬ FormationCompiler.PullFusion result.execution.prepared next) ∧
      ReadyCuts.Terminal result.execution.scheduled.target

theorem terminal {goal : Goal c mode} {written : Written scope decls goal} (result : Result host recognizer written) :
    Terminal result := by
  cases goal with
  | synth => exact ⟨result.2.terminal, term_cutFree result⟩
  | check form => exact ⟨result.2.terminal, term_cutFree result⟩
  | russell kind => exact ⟨result.execution.noFusion, result.execution.scheduled.terminal⟩

theorem run_complete (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal}
    (checked : Written.Checks host recognizer written output) :
    ∃ result, run hints checks host recognizer resolve bases written = some result ∧
      Terminal result ∧ observation result = some (observeOutput goal output) := by
  cases goal with
  | synth =>
    obtain ⟨result, found, reads⟩ :=
      ResidualGapNormalization.normalizeWritten_checked hints checks host recognizer resolve bases checked rfl
    exact ⟨result, found, terminal (host := host) (recognizer := recognizer) (written := written) result, congrArg some reads⟩
  | check form =>
    obtain ⟨result, found, reads⟩ :=
      ResidualGapNormalization.normalizeWritten_checked hints checks host recognizer resolve bases checked rfl
    exact ⟨result, found, terminal (host := host) (recognizer := recognizer) (written := written) result, congrArg some reads⟩
  | russell kind =>
    obtain ⟨result, returned, _, observed⟩ := NativeRussell.run_complete checked
    exact ⟨result, returned, terminal (written := written) result, observed⟩

theorem run_sound (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {goal : Goal c mode}
    {written : Written scope decls goal} {result : Result host recognizer written}
    (returned : run hints checks host recognizer resolve bases written = some result) :
    ∃ output, Written.Checks host recognizer written output ∧ observation result = some (observeOutput goal output) := by
  cases goal with
  | synth =>
    obtain ⟨output, checked, term, selected, reads⟩ :=
      ResidualGapNormalization.normalizeWritten_sound hints checks host recognizer resolve bases returned
    change some output = some term at selected
    cases Option.some.inj selected
    exact ⟨output, checked, congrArg some reads⟩
  | check form =>
    obtain ⟨output, checked, term, selected, reads⟩ :=
      ResidualGapNormalization.normalizeWritten_sound hints checks host recognizer resolve bases returned
    change some (.ofDecorated output.term) = some term at selected
    cases Option.some.inj selected
    exact ⟨output, checked, congrArg some reads⟩
  | russell kind =>
    exact ⟨result.program.readback, result.source_checked, result.execution.result_exact⟩

theorem run_iff_checked (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {goal : Goal c mode} (written : Written scope decls goal) :
    (run hints checks host recognizer resolve bases written).isSome = true ↔
      ∃ output, Written.Checks host recognizer written output := by
  constructor
  · intro ready
    obtain ⟨result, returned⟩ := Option.isSome_iff_exists.mp ready
    obtain ⟨output, checked, _⟩ := run_sound hints checks host recognizer resolve bases returned
    exact ⟨output, checked⟩
  · rintro ⟨output, checked⟩
    obtain ⟨result, returned, _⟩ := run_complete hints checks host recognizer resolve bases checked
    exact Option.isSome_iff_exists.mpr ⟨result, returned⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CompletedJudgementExecution
