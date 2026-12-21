import CubicalNativeSourceRegisteredExecution
import CubicalNativeKanRegistrationTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceRegisteredKanExecution

open ScheduledRussellProducts (Small)
open GeneratedFormation (Payload)
open GeneratedFormation.SourceRegistration (Compare Registry Registered buildProof proofFields)
open GeneratedFormation.NameRetention (Retains)
open ResidualSigmaKeys (AtomReader Atoms)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedKanSelection (Hit)
open KanRegistrationTransport (rebindRegistered)
open NativeCutProof.NatNormalization
open Integrated.Partial (LocalChecks)
open NativeJudgement.StepSearch (Inspection)
open NativeTerms (GuardBases)
open ResidualReceiptDiscovery (Hints)
open WrittenNat (Recognizer)

noncomputable section

variable {probe : Compare} (seed : Registry probe)
  {kanAtoms : ScopedKanSelection.Atoms} (readKan : ScopedKanSelection.AtomReader kanAtoms)
  (base : ScopedKanSelection.Registry seed.resolve readKan)

section Rolling

variable {C : Presheaf.{0}} {m : Nat} {original : Telescope C m} {decls : VariableDeclarations original}
  {mode : Judgement} {goal : Goal C mode} {host : Host} {recognizer : Recognizer}
  {written : Written original decls goal}

/-- Reuse all prior exact keys under the fresh resolver, then try the
checked written source with that same resolver. -/
def roll {input : List Payload} (built : Registered probe seed.table input)
    (origin : Option (WrittenKanRegistrations.Checked host recognizer written)) :
    ScopedKanSelection.Registry built.registry.resolve readKan :=
  let earlier := rebindRegistered built seed.resolve readKan base
  match origin.bind (WrittenKanRegistrations.bind built.registry.resolve readKan) with
  | none => earlier
  | some entry => WrittenKanRegistrations.add built.registry.resolve readKan earlier entry

theorem roll_install {input : List Payload} (built : Registered probe seed.table input)
    (checked : WrittenKanRegistrations.Checked host recognizer written)
    {entry : WrittenKanRegistrations.SourceBinding built.registry.resolve readKan host recognizer written}
    (bound : WrittenKanRegistrations.bind built.registry.resolve readKan checked = some entry) :
    roll seed readKan base built (some checked) =
      WrittenKanRegistrations.add built.registry.resolve readKan (rebindRegistered built seed.resolve readKan base) entry := by
  simp only [roll, Option.bind_some, bound]

theorem roll_reuses {input : List Payload} (built : Registered probe seed.table input)
    (entry : WrittenKanRegistrations.SourceBinding seed.resolve readKan host recognizer written) :
    roll seed readKan base built (some entry.checked) =
      rebindRegistered built seed.resolve readKan (WrittenKanRegistrations.add seed.resolve readKan base entry) := by
  let retains : Retains seed.table.names built.registry.table.names := Retains.ofRegistered built
  rw [roll_install seed readKan base built entry.checked
    (KanRegistrationTransport.rebindSource_bind seed.resolve built.registry.resolve readKan retains
      built.registry.complete entry)]
  exact (KanRegistrationTransport.rebind_add seed.resolve built.registry.resolve readKan retains
    built.registry.complete base entry).symm

variable (origin : Option (WrittenKanRegistrations.Checked host recognizer written))
  {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

def raw (proof : NativeJudgement true scope a) : Option (Inspection strategyRoots.moves proof) :=
  (buildProof probe seed.table (pack proof)).bind fun built =>
    ScopedKanSelection.strategyInspection built.registry.resolve readKan (roll seed readKan base built origin) proof

def mixed (site : ScopedProof) : Option (Hit site) :=
  (buildProof probe seed.table site.proof).bind fun built =>
    ScopedKanSelection.findMixed built.registry.resolve readKan (roll seed readKan base built origin) site

/-- The joint-cover reply remains in its original covering relation. -/
def proper (site : ScopedProof) : Option {next // CoveringKan.Root site.proof next} :=
  (buildProof probe seed.table site.proof).bind fun built =>
    ScopedKanSelection.findProperCover built.registry.resolve readKan (roll seed readKan base built origin) site

def rolledHints : Hints := fun proof =>
  (buildProof probe seed.table (pack proof)).bind fun built =>
    ScopedKanSelection.hints built.registry.resolve readKan (roll seed readKan base built origin) proof

theorem raw_unavailable (proof : NativeJudgement true scope a)
    (missing : buildProof probe seed.table (pack proof) = none) :
    raw seed readKan base origin proof = none := by
  simp only [raw, missing, Option.bind_none]

theorem rolledHints_unavailable (proof : NativeJudgement true scope a)
    (missing : buildProof probe seed.table (pack proof) = none) :
    rolledHints seed readKan base origin proof = none := by
  simp only [rolledHints, missing, Option.bind_none]

def withKan (checks : LocalChecks) : LocalChecks :=
  {checks with ordinary := fun proof eligible =>
    (checks.ordinary proof eligible).orElse fun _ => raw seed readKan base origin proof}

def withHints (previous : Hints) : Hints :=
  fun proof => (previous proof).orElse fun _ => rolledHints seed readKan base origin proof

theorem withKan_preserves (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) {answer : Inspection strategyRoots.moves proof}
    (existing : checks.ordinary proof eligible = some answer) :
    (withKan seed readKan base origin checks).ordinary proof eligible = some answer := by
  simp only [withKan, existing, Option.orElse_some]

theorem withKan_pending (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) (unanswered : checks.ordinary proof eligible = none)
    (unbuilt : buildProof probe seed.table (pack proof) = none) :
    (withKan seed readKan base origin checks).ordinary proof eligible = none := by
  simp only [withKan, unanswered, Option.orElse_none, raw_unavailable seed readKan base origin proof unbuilt]

end Rolling

section Installed

variable {C : Presheaf.{0}} {m : Nat} {scope : Telescope C m} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal C mode} {host : Host} {recognizer : Recognizer}
  {written : Written scope decls goal} (checked : WrittenKanRegistrations.Checked host recognizer written)
  {built : Registered probe seed.table (proofFields checked.native)}
  (namesReady : buildProof probe seed.table checked.native = some built)
  {key : ScopedKanSelection.Key}
  (named : (ScopedKanSelection.view built.registry.resolve readKan).key checked.anchor = some key)
  (basis : FiniteGenerators C) (offered : base.generators scope = some basis)

private abbrev installed :=
  (⟨checked, key, named⟩ : WrittenKanRegistrations.SourceBinding built.registry.resolve readKan host recognizer written)

private theorem installed_roll :
    roll seed readKan base built (some checked) =
      WrittenKanRegistrations.add built.registry.resolve readKan (rebindRegistered built seed.resolve readKan base)
        (installed seed readKan checked named) :=
  roll_install seed readKan base built checked (WrittenKanRegistrations.bind_exact built.registry.resolve readKan checked named)

include namesReady named offered

theorem raw_native :
    raw seed readKan base (some checked) checked.native.proof = checked.registeredHead.strategyInspection basis := by
  have reread : buildProof probe seed.table (pack checked.native.proof) = some built := namesReady
  rw [raw, reread]
  change ScopedKanSelection.strategyInspection built.registry.resolve readKan
    (roll seed readKan base built (some checked)) checked.native.proof = _
  rw [installed_roll seed readKan base checked named]
  exact WrittenKanRegistrations.strategyInspection_add built.registry.resolve readKan
    (rebindRegistered built seed.resolve readKan base) (installed seed readKan checked named) basis offered

theorem mixed_native :
    mixed seed readKan base (some checked) checked.anchor = checked.registeredHead.selectMixed basis := by
  have reread : buildProof probe seed.table checked.anchor.proof = some built := namesReady
  rw [mixed, reread]
  change ScopedKanSelection.findMixed built.registry.resolve readKan
    (roll seed readKan base built (some checked)) checked.anchor = _
  rw [installed_roll seed readKan base checked named]
  exact WrittenKanRegistrations.findMixed_add built.registry.resolve readKan
    (rebindRegistered built seed.resolve readKan base) (installed seed readKan checked named) basis offered

end Installed

section Entry

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {mode : Judgement}
  {goal : Goal c mode} {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)

abbrev writtenOrigin (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) :=
  WrittenKanRegistrations.readWritten host recognizer written

/-- Read the original written Kan once. The existing source evaluator
owns preparation, ordinary-family priority, and residual replay. -/
def runWritten (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls goal) :=
  let origin := writtenOrigin host recognizer written
  SourceRegisteredExecution.runWritten resolve methods probe seed.table seed.resolve
    (withHints seed readKan base origin hints) (withKan seed readKan base origin checks)
    host recognizer guards covers generators written

theorem runWritten_iff (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls goal) :
    (runWritten seed readKan base resolve methods hints checks host recognizer guards covers generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true :=
  SourceRegisteredExecution.runWritten_iff resolve methods probe seed.table seed.resolve
    (withHints seed readKan base (writtenOrigin host recognizer written) hints)
    (withKan seed readKan base (writtenOrigin host recognizer written) checks)
    host recognizer guards covers generators written

theorem runWritten_reads (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten seed readKan base resolve methods hints checks host recognizer guards covers generators written =
      some result ∧ result.search.search.last.inferredMember = term.inferredMember :=
  SourceRegisteredExecution.runWritten_reads resolve methods probe seed.table seed.resolve
    (withHints seed readKan base (writtenOrigin host recognizer written) hints)
    (withKan seed readKan base (writtenOrigin host recognizer written) checks)
    host recognizer guards covers generators checked selects

end Entry
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceRegisteredKanExecution
