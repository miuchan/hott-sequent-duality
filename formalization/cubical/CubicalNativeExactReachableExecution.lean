import CubicalNativeDefinitiveWrittenExecution
import CubicalNativeDefinitiveMixedKanInspection
import CubicalNativeDefinitiveMixedPathInspection
import CubicalNativeDefinitiveMixedGlueInspection
import CubicalNativeDefinitiveMovedNatInspection
import CubicalNativeRebuiltRootExclusion
import CubicalNativeBoundarySourceInspection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ExactReachableExecution

open ScheduledRussellProducts (Small)
open GeneratedFormation.SourceRegistration (Compare Registry Table)
open NativeCutProof.NatNormalization
open Integrated.Partial (LocalChecks movedNatHead)
open Integrated.Partial.RuleFamilyDecisions (Gap Family)
open PartialPrincipalSearch (Marker Located)
open NativeTerms (GuardBases)
open WrittenNat (Recognizer)
open ResidualReceiptDiscovery (Hints)
open ResidualSigmaKeys (Atoms AtomReader)
open ResidualReceiptCatalogue (ScopedProof)
open DefinitiveMixedKanInspection (withRegistered)
open RebuiltRootExclusion (adjacentConversions inspectPiAdjacent inspectSigmaAdjacent)

noncomputable section

set_option maxHeartbeats 1150000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private def withRebuilt (checks : LocalChecks) : LocalChecks :=
  {checks with
    rebuiltPi := fun proof eligible =>
      (checks.rebuiltPi proof eligible).orElse fun _ => inspectPiAdjacent proof
    rebuiltSigma := fun proof eligible =>
      (checks.rebuiltSigma proof eligible).orElse fun _ => inspectSigmaAdjacent proof}

/-- Refine the existing exact local families at the current native
    proof. Each additional inspection retains earlier answers. -/
def residualChecks (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  withRebuilt
    (Integrated.Partial.BoundarySourceInspection.withCheck probe
      (DefinitiveMovedNatInspection.withCheck
        (DefinitiveMixedGlueInspection.withNativeMixedGlue bases
          (DefinitiveMixedPathInspection.withNativeMixedPath bases
            (DefinitiveWrittenExecution.localChecks probe initial bases checks)))))

variable {probe : Compare} (seed : Registry probe)
  {kanAtoms : ScopedKanSelection.Atoms} (readKan : ScopedKanSelection.AtomReader kanAtoms)
  (registry : ScopedKanSelection.Registry seed.resolve readKan)
  {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)
  {start : Presheaf.{0}} {d : Nat} {initialScope : Telescope start d}
  {decls : VariableDeclarations initialScope} {mode : Judgement} {goal : Goal start mode}
  {host : Host} {recognizer : Recognizer} {written : Written initialScope decls goal}

private abbrev WrittenHead := WrittenKanRegistrations.Checked host recognizer written

def selectedChecks (origin : Option (WrittenHead (written := written) (host := host) (recognizer := recognizer)))
    (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  SourceRegisteredKanExecution.withKan seed readKan registry origin
    (withRegistered seed readKan registry origin bases (residualChecks probe seed.table bases checks))

abbrev effective (origin : Option (WrittenHead (written := written) (host := host) (recognizer := recognizer)))
    (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  SourceRegisteredExecution.preferRegistered resolve methods probe seed.table
    (selectedChecks seed readKan registry origin bases checks)

/-- The original accepted-source evaluator with the additional
    reached-proof inspections. A checked Kan origin is read once and
    reused both for the full-wall replies and for contextual hints. -/
def runWritten (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written initialScope decls goal) :=
  let origin := SourceRegisteredKanExecution.writtenOrigin host recognizer written
  SourceRegisteredExecution.runWritten resolve methods probe seed.table seed.resolve
    (SourceRegisteredKanExecution.withHints seed readKan registry origin hints)
    (selectedChecks seed readKan registry origin covers checks)
    host recognizer guards covers generators written

theorem runWritten_iff (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written initialScope decls goal) :
    (runWritten seed readKan registry resolve methods hints checks host recognizer guards covers generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true :=
  SourceRegisteredExecution.runWritten_iff resolve methods probe seed.table seed.resolve
    (SourceRegisteredKanExecution.withHints seed readKan registry (SourceRegisteredKanExecution.writtenOrigin host recognizer written) hints)
    (selectedChecks seed readKan registry (SourceRegisteredKanExecution.writtenOrigin host recognizer written) covers checks)
    host recognizer guards covers generators written

theorem runWritten_reads (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written initialScope decls goal} {output : Output initialScope goal} {term : SurfaceReading initialScope}
    (accepted : Written.Checks host recognizer written output)
    (selected : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten seed readKan registry resolve methods hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember :=
  SourceRegisteredExecution.runWritten_reads resolve methods probe seed.table seed.resolve
    (SourceRegisteredKanExecution.withHints seed readKan registry (SourceRegisteredKanExecution.writtenOrigin host recognizer written) hints)
    (selectedChecks seed readKan registry (SourceRegisteredKanExecution.writtenOrigin host recognizer written) covers checks)
    host recognizer guards covers generators accepted selected

variable (origin : Option (WrittenHead (written := written) (host := host) (recognizer := recognizer)))
  (covers : CoveringKan.Bases) (checks : LocalChecks)

/-- A moved Nat request cannot survive structural search at any
    actual remaining proof premise, including under a dependent frame. -/
theorem noMovedNatGap {query : Integrated.Partial.Query} {source : NativeCutProof scope}
    (finished : Integrated.Partial.Run query source) {mark : Marker}
    (location : Located mark finished.last.proof)
    (gap : Gap (effective seed readKan registry resolve methods origin covers checks) location.proof) :
    gap.family ≠ .movedNat := by
  intro kind
  obtain ⟨tag, eligible, missing⟩ := gap
  change tag = .movedNat at kind
  subst tag
  change movedNatHead location.proof = true at eligible
  let old := DefinitiveMixedGlueInspection.withNativeMixedGlue covers
    (DefinitiveMixedPathInspection.withNativeMixedPath covers
      (DefinitiveWrittenExecution.localChecks probe seed.table covers checks))
  change (DefinitiveMovedNatInspection.withCheck old).movedNat location.proof eligible = none at missing
  have answered := DefinitiveMovedNatInspection.withCheck_cutFree old location.proof eligible
    (DefinitiveMovedNatInspection.exhaustedPremise_cutFree finished location)
  rw [missing] at answered
  contradiction

/-- A positive rolling receipt resolves the mixed family itself;
    it need not wait for a separate contextual hint scan. -/
theorem mixedKan_available (proof : NativeJudgement true scope a)
    (eligible : Integrated.Partial.mixedKanHead proof = true)
    (found : (SourceRegisteredKanExecution.mixed seed readKan registry origin (ScopedProof.ofProof (pack proof))).isSome = true) :
    ((effective seed readKan registry resolve methods origin covers checks).mixedKan proof eligible).isSome = true :=
  DefinitiveMixedKanInspection.withRegistered_available seed readKan registry origin covers
    (residualChecks probe seed.table covers checks) proof eligible found

theorem mixedKan_negative_available (proof : NativeJudgement true scope a)
    (eligible : Integrated.Partial.mixedKanHead proof = true)
    {basis : FiniteGenerators c} (provided : covers scope = some basis)
    {table : List (DependentKan.Exterior c)} (observed : DefinitiveMixedKanInspection.faces proof = some table)
    (denied : ¬ ∃ wall ∈ table, DefinitiveKanInspection.Full wall) :
    ((effective seed readKan registry resolve methods origin covers checks).mixedKan proof eligible).isSome = true :=
  DefinitiveMixedKanInspection.withRegistered_negative_available seed readKan registry origin covers
    (residualChecks probe seed.table covers checks) proof eligible provided observed denied

private theorem answerPi (previous : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : Integrated.Partial.rebuiltPiHead proof = true) (missingPair : adjacentConversions proof = false) :
    ((withRebuilt previous).rebuiltPi proof eligible).isSome = true := by
  unfold withRebuilt
  dsimp only
  cases previous.rebuiltPi proof eligible with
  | some _ => rfl
  | none => simp only [Option.orElse_none, inspectPiAdjacent, dite_eq_left missingPair, Option.isSome_some]

private theorem answerSigma (previous : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : Integrated.Partial.rebuiltSigmaHead proof = true) (missingPair : adjacentConversions proof = false) :
    ((withRebuilt previous).rebuiltSigma proof eligible).isSome = true := by
  unfold withRebuilt
  dsimp only
  cases previous.rebuiltSigma proof eligible with
  | some _ => rfl
  | none => simp only [Option.orElse_none, inspectSigmaAdjacent, dite_eq_left missingPair, Option.isSome_some]

/-- Each rebuilt ordinary family is decided at an actual proof with
    no adjacent conversions, independently of endpoint or mixed cuts. -/
theorem noRebuiltOrdinaryGap (proof : NativeJudgement true scope a) (missingPair : adjacentConversions proof = false)
    (gap : Gap (effective seed readKan registry resolve methods origin covers checks) proof) :
    gap.family ≠ .rebuiltPi ∧ gap.family ≠ .rebuiltSigma := by
  let old := Integrated.Partial.BoundarySourceInspection.withCheck probe
    (DefinitiveMovedNatInspection.withCheck
      (DefinitiveMixedGlueInspection.withNativeMixedGlue covers
        (DefinitiveMixedPathInspection.withNativeMixedPath covers
          (DefinitiveWrittenExecution.localChecks probe seed.table covers checks))))
  constructor
  · intro kind
    obtain ⟨tag, eligible, missing⟩ := gap
    change tag = .rebuiltPi at kind
    subst tag
    change Integrated.Partial.rebuiltPiHead proof = true at eligible
    change (withRebuilt old).rebuiltPi proof eligible = none at missing
    have answered := answerPi old proof eligible missingPair
    rw [missing] at answered
    contradiction
  · intro kind
    obtain ⟨tag, eligible, missing⟩ := gap
    change tag = .rebuiltSigma at kind
    subst tag
    change Integrated.Partial.rebuiltSigmaHead proof = true at eligible
    change (withRebuilt old).rebuiltSigma proof eligible = none at missing
    have answered := answerSigma old proof eligible missingPair
    rw [missing] at answered
    contradiction


/-- An exact boundary-source inspection closes that family at the
    actual queried premise, independently of the other families. -/
theorem noBoundaryGap (proof : NativeJudgement true scope a)
    (ready : ∀ eligible, ((Integrated.Partial.BoundarySourceInspection.check probe) proof eligible).isSome = true)
    (gap : Gap (effective seed readKan registry resolve methods origin covers checks) proof) :
    gap.family ≠ .boundary := by
  intro kind
  obtain ⟨tag, eligible, missing⟩ := gap
  change tag = .boundary at kind
  subst tag
  change Integrated.Partial.boundaryHead proof = true at eligible
  let old := DefinitiveMovedNatInspection.withCheck
    (DefinitiveMixedGlueInspection.withNativeMixedGlue covers
      (DefinitiveMixedPathInspection.withNativeMixedPath covers
        (DefinitiveWrittenExecution.localChecks probe seed.table covers checks)))
  change (Integrated.Partial.BoundarySourceInspection.withCheck probe old).boundary proof eligible = none at missing
  have actual : ((old.boundary proof eligible).orElse fun _ =>
      Integrated.Partial.BoundarySourceInspection.check probe proof eligible) = none := missing
  cases before : old.boundary proof eligible with
  | some _ => rw [before, Option.orElse_some] at actual; contradiction
  | none =>
    rw [before, Option.orElse_none] at actual
    have decided := ready eligible
    rw [actual] at decided
    contradiction

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ExactReachableExecution
