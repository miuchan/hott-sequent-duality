import CubicalNativeCombinedResidualExecution
import CubicalNativeContextualCoveringKanDependentSpines
import CubicalNativeContextualCoveringKanLiteralChains
import CubicalNativeContextualKanGuardSpines
import CubicalNativeKanGuardStage
import CubicalNativeScopedPathApplication
import CubicalNativeScopedGlueElimination
import CubicalNativeScopedNatElimination
import CubicalNativeRuleFamilyDecisions
import CubicalNativeUnifiedExecution
import CubicalNativeRegisteredPrincipalExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CheckedWrittenExecution

open NativeCutProof.NatNormalization
open NativeCutProof (NativeWithCutSpecialization SymmetricConversion)
open WrittenNat (Recognizer)
open GeneratedFormation (Names Resolver)
open NativeTerms (GuardBases)
open ResidualReceiptDiscovery (Hints)
open NativeExecution (Observation observeOutput)
open Lexical (SubstitutionContext)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {host : Host} {recognizer : Recognizer}

/-- The first checked source computation reads the entire original
    compilation and preserves the original symmetric conversion. -/
structure Prepared (host : Host) (recognizer : Recognizer) {goal : Goal c mode} (written : Written scope decls goal) where
  source : NativeCutProof scope
  ready : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer written = some source
  reads : ready.inferredMember = source.inferredMember
  conversion : SymmetricConversion NativeWithCutSpecialization source ready

private def Prepared.ofCover {goal : Goal c mode} {written : Written scope decls goal}
    (candidate : CoveringKan.Candidate host recognizer written) : Prepared host recognizer written :=
  ⟨candidate.initial, candidate.target, candidate.compiles, candidate.reduction.reads.symm, candidate.reduction.replays⟩

private def Prepared.ofContextualCover {written : Written scope decls .synth}
    (candidate : ContextualCoveringKan.SourceStep host recognizer written) : Prepared host recognizer written :=
  ⟨candidate.initial, candidate.target, candidate.compiles, candidate.reads.symm, candidate.originalConversion⟩

private def Prepared.ofLiteralCover {goal : Goal c mode} {written : Written scope decls goal}
    (candidate : ContextualCoveringKan.LiteralChains.Packet host recognizer written) : Prepared host recognizer written :=
  ⟨candidate.initial, candidate.target, candidate.compiles, candidate.reads, candidate.originalConversion⟩

private def Prepared.ofGuardedSpine {goal : Goal c mode} {written : Written scope decls goal}
    (candidate : ContextualCoveringKan.GuardSpines.WrittenMove host recognizer written) :
    Prepared host recognizer written :=
  ⟨candidate.initial, candidate.target, candidate.compiles, candidate.reads, candidate.originalConversion⟩

private def Prepared.ofPrincipal {goal : Goal c mode} {written : Written scope decls goal}
    (candidate : RegisteredPrincipalExecution.Prelude host recognizer written) : Prepared host recognizer written :=
  have observed := ContextualNatReplay.trace_reads candidate.trace
  ⟨candidate.source, candidate.target, candidate.compiles, observed.symm,
    NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital observed)⟩

private def Prepared.underCut (ctx : SubstitutionContext) {oldGoal : Goal ctx.old mode}
    {written : Written ctx.source ctx.sourceDecls oldGoal} (inner : Prepared host recognizer written) :
    Prepared host recognizer (.cut ctx written) :=
  let start := inner.source.underSubstitution ctx.target ctx.geometry.code
  let ready := inner.ready.underSubstitution ctx.target ctx.geometry.code
  have reads : ready.inferredMember = start.inferredMember :=
    (NativeCutProof.underSubstitution_inferred_exact inner.ready ctx.target ctx.geometry.code).trans
      ((congrArg (fun appear => appear.onPullback ctx.geometry.map) inner.reads).trans
        (NativeCutProof.underSubstitution_inferred_exact inner.source ctx.target ctx.geometry.code).symm)
  ⟨start, ready, by simp only [NativeTerms.compile, inner.compiles, Option.map_some, start], reads,
    NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital reads.symm)⟩

private noncomputable def readContextualAtCut (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (ctx : SubstitutionContext) {goal : Goal ctx.old mode}
    (written : Written ctx.source ctx.sourceDecls goal) : Option (Prepared host recognizer (.cut ctx written)) :=
  match written with
  | .raw term => match mode, goal, term with
    | .synth, .synth, body =>
      ((ContextualCoveringKan.DependentSpines.readSource host recognizer bases ctx body).orElse fun _ =>
        ContextualCoveringKan.Spines.readSource host recognizer bases ctx body).map Prepared.ofContextualCover
    | _, _, _ => none
  | _ => none

private noncomputable def readContextual (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) →
      Option (Prepared host recognizer written)
  | _, _, _, _, _, _, @Written.cut _ ctx oldGoal inner =>
    (readContextualAtCut host recognizer bases ctx (goal := oldGoal) inner).orElse fun _ =>
      (readContextual host recognizer bases inner).map (Prepared.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

private noncomputable def contextualPrepared (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (Prepared host recognizer written) :=
  (readContextual host recognizer bases written).orElse fun _ =>
    ((ContextualCoveringKan.LiteralChains.readWritten host recognizer bases written).map Prepared.ofLiteralCover).orElse fun _ =>
      (ContextualCoveringKan.GuardSpines.readWritten host recognizer bases written).map Prepared.ofGuardedSpine

private noncomputable def guardPrepared (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (Prepared host recognizer written) :=
  (KanGuardStage.readWritten host recognizer bases written).bind fun packet =>
    packet.reduce.map fun selected =>
      ⟨packet.initial, selected.val, packet.compiles, packet.reads selected.property,
        packet.originalConversion selected.property⟩

/-- Prefer a checked covering computation, then the registered principal
    prefix. Ordinary compilation remains the identity preparation. -/
noncomputable def readPrepared (host : Host) (recognizer : Recognizer) {names : Names} (forms : Resolver names)
    (guardBases : GuardBases) (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (Prepared host recognizer written) :=
  (contextualPrepared host recognizer coverBases written).orElse fun _ =>
    ((CoveringKan.readWritten host recognizer coverBases written).map Prepared.ofCover).orElse fun _ =>
      (guardPrepared host recognizer coverBases written).orElse fun _ =>
        ((RegisteredPrincipalExecution.read host recognizer forms guardBases generators written).map Prepared.ofPrincipal).orElse fun _ =>
          (NativeTerms.compile host recognizer written).attach.map fun source =>
            ⟨source.val, source.val, source.property, rfl, .refl _⟩

theorem readPrepared_iff (host : Host) (recognizer : Recognizer) {names : Names} (forms : Resolver names)
    (guardBases : GuardBases) (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} (written : Written scope decls goal) :
    (readPrepared host recognizer forms guardBases coverBases generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true := by
  constructor
  · intro ready
    obtain ⟨prepared, _⟩ := Option.isSome_iff_exists.mp ready
    exact Option.isSome_iff_exists.mpr ⟨prepared.source, prepared.compiles⟩
  · intro compiled
    unfold readPrepared
    cases contextualPrepared host recognizer coverBases written
    · cases CoveringKan.readWritten host recognizer coverBases written
      · cases guardPrepared host recognizer coverBases written
        · cases RegisteredPrincipalExecution.read host recognizer forms guardBases generators written
          · simpa only [Option.orElse_none, Option.map_none, Option.isSome_map, Option.isSome_attach] using compiled
          · rfl
        · rfl
      · rfl
    · rfl

variable {names : Names} (forms : Resolver names) (probes : CombinedResidualExecution.Probes)
  (hints : Hints) (checks : Integrated.Partial.Query)

structure TermResult (host : Host) (recognizer : Recognizer) {goal : Goal c mode} (written : Written scope decls goal) where
  preparation : Prepared host recognizer written
  execution : CombinedResidualExecution.Result forms probes hints checks preparation.ready

theorem TermResult.reads {goal : Goal c mode} {written : Written scope decls goal}
    (result : TermResult forms probes hints checks host recognizer written) :
    result.execution.last.inferredMember = result.preparation.source.inferredMember :=
  result.execution.reads.trans result.preparation.reads

theorem TermResult.originalConversion {goal : Goal c mode} {written : Written scope decls goal}
    (result : TermResult forms probes hints checks host recognizer written) :
    SymmetricConversion NativeWithCutSpecialization result.preparation.source result.execution.last :=
  result.preparation.conversion.trans
    (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
      (congrArg InferredMember.unital result.execution.reads.symm))

noncomputable def runTerm (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (TermResult forms probes hints checks host recognizer written) :=
  (readPrepared host recognizer forms guardBases coverBases generators written).map
    fun prepared => ⟨prepared, CombinedResidualExecution.run forms probes hints checks prepared.ready⟩

theorem runTerm_of_first_pass (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} {written : Written scope decls goal} {prepared : Prepared host recognizer written}
    (selected : readPrepared host recognizer forms guardBases coverBases generators written = some prepared)
    {ordinary : FiniteOrdinaryNormalization.Execution prepared.ready.proof}
    (evaluated : CombinedResidualExecution.attemptOrdinary forms prepared.ready = some ordinary)
    {normal : Integrated.Result (pack ordinary.reduct)}
    (converted : NativeCutProof.ConversionStackNormalization.run forms probes (pack ordinary.reduct) = some normal) :
    runTerm forms probes hints checks host recognizer guardBases coverBases generators written =
      some ⟨prepared, .terminal (normal.prepend ordinary.exactTrace)⟩ := by
  unfold runTerm
  rw [selected, Option.map_some, CombinedResidualExecution.run_of_first_pass forms probes hints checks _ evaluated converted]

private theorem runTerm_reads (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runTerm forms probes hints checks host recognizer guardBases coverBases generators written = some result ∧
      result.execution.last.inferredMember = term.inferredMember := by
  obtain ⟨first, compiled, reads⟩ := NativeTerms.compile_checked host recognizer checked selects
  have ready := (readPrepared_iff host recognizer forms guardBases coverBases generators written).mpr
    (Option.isSome_iff_exists.mpr ⟨first, compiled⟩)
  obtain ⟨prepared, found⟩ := Option.isSome_iff_exists.mp ready
  have same := Option.some.inj (prepared.compiles.symm.trans compiled)
  let result : TermResult forms probes hints checks host recognizer written :=
    ⟨prepared, CombinedResidualExecution.run forms probes hints checks prepared.ready⟩
  refine ⟨result, ?_, result.reads.trans ((congrArg NativeCutProof.inferredMember same).trans reads)⟩
  rw [runTerm, found]
  rfl

private theorem TermResult.sound {goal : Goal c mode} {written : Written scope decls goal}
    (result : TermResult forms probes hints checks host recognizer written) :
    ∃ output, Written.Checks host recognizer written output ∧
      ∃ term, NativeTerms.termReading goal output = some term ∧ result.execution.last.inferredMember = term.inferredMember := by
  have observed := NativeTerms.compile_reads host recognizer written
  rw [result.preparation.compiles, Option.map_some] at observed
  cases found : Written.read host recognizer written with
  | none =>
    simp only [found, Option.bind_none, Option.map_none] at observed
    contradiction
  | some output =>
    rw [found, Option.bind_some] at observed
    obtain ⟨term, reading, same⟩ := Option.map_eq_some_iff.mp observed.symm
    exact ⟨output, Written.sound host recognizer written found, term, reading, result.reads.trans same.symm⟩

/-- Classify accepted written terms by a certified terminal or by their
    actual remaining proof. Standalone Russell execution is unchanged. -/
def Result (host : Host) (recognizer : Recognizer) : {goal : Goal c mode} → Written scope decls goal → Type 1 :=
  fun {goal} written => match goal, written with
  | .synth, written | .check _, written => TermResult forms probes hints checks host recognizer written
  | .russell _, written => NativeRussell.Run host recognizer written

noncomputable def run (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} (written : Written scope decls goal) : Option (Result forms probes hints checks host recognizer written) :=
  match goal, written with
  | .synth, written | .check _, written =>
    runTerm forms probes hints checks host recognizer guardBases coverBases generators written
  | .russell _, written => NativeRussell.run host recognizer written

def observe : {goal : Goal c mode} → {written : Written scope decls goal} →
    Result forms probes hints checks host recognizer written → Option (Observation goal)
  | .synth, _, result | .check _, _, result => some result.execution.last.inferredMember
  | .russell _, _, result => result.execution.result

theorem run_reads (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal} (checked : Written.Checks host recognizer written output) :
    ∃ result, run forms probes hints checks host recognizer guardBases coverBases generators written = some result ∧
      observe forms probes hints checks result = some (observeOutput goal output) := by
  cases goal with
  | synth =>
    obtain ⟨result, returned, same⟩ :=
      runTerm_reads forms probes hints checks host recognizer guardBases coverBases generators checked rfl
    exact ⟨result, returned, congrArg some same⟩
  | check form =>
    obtain ⟨result, returned, same⟩ :=
      runTerm_reads forms probes hints checks host recognizer guardBases coverBases generators checked rfl
    exact ⟨result, returned, congrArg some same⟩
  | russell kind =>
    obtain ⟨result, returned, _, same⟩ := NativeRussell.run_complete checked
    exact ⟨result, returned, same⟩

theorem sound {goal : Goal c mode} {written : Written scope decls goal} (result : Result forms probes hints checks host recognizer written) :
    ∃ output, Written.Checks host recognizer written output ∧
      observe forms probes hints checks result = some (observeOutput goal output) := by
  cases goal with
  | synth =>
    obtain ⟨output, checking, term, read, same⟩ := TermResult.sound forms probes hints checks result
    change some output = some term at read
    cases Option.some.inj read
    exact ⟨output, checking, congrArg some same⟩
  | check form =>
    obtain ⟨output, checking, term, read, same⟩ := TermResult.sound forms probes hints checks result
    change some (.ofDecorated output.term) = some term at read
    cases Option.some.inj read
    exact ⟨output, checking, congrArg some same⟩
  | russell kind => exact ⟨result.program.readback, result.source_checked, result.execution.result_exact⟩

theorem run_iff_checked (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators) {goal : Goal c mode} (written : Written scope decls goal) :
    (run forms probes hints checks host recognizer guardBases coverBases generators written).isSome = true ↔
      ∃ output, Written.Checks host recognizer written output := by
  constructor
  · intro returned
    obtain ⟨result, _⟩ := Option.isSome_iff_exists.mp returned
    obtain ⟨output, checking, _⟩ := sound forms probes hints checks result
    exact ⟨output, checking⟩
  · rintro ⟨output, checking⟩
    obtain ⟨result, returned, _⟩ := run_reads forms probes hints checks host recognizer guardBases coverBases generators checking
    exact Option.isSome_iff_exists.mpr ⟨result, returned⟩

/-- Use registered canonical Path heads at any actual proof position
    after trying the caller's positive receipts. -/
def withRegisteredPaths : Hints :=
  fun proof => (hints proof).orElse fun _ => ScopedPathApplication.hints forms proof

noncomputable def runRegisteredPaths (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators) {goal : Goal c mode}
    (written : Written scope decls goal) :
    Option (Result forms probes (withRegisteredPaths forms hints) checks host recognizer written) :=
  run forms probes (withRegisteredPaths forms hints) checks host recognizer guardBases coverBases generators written

theorem runRegisteredPaths_reads (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators) {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal} (checked : Written.Checks host recognizer written output) :
    ∃ result, runRegisteredPaths forms probes hints checks host recognizer guardBases coverBases generators written = some result ∧
      observe forms probes (withRegisteredPaths forms hints) checks result = some (observeOutput goal output) :=
  run_reads forms probes (withRegisteredPaths forms hints) checks host recognizer guardBases coverBases generators checked

/-- Extend the positive registry with native Path and Glue β, at the
    actual proof premise returned by the residual scan. -/
def withRegisteredEliminations : Hints :=
  fun proof => (withRegisteredPaths forms hints proof).orElse fun _ => ScopedGlueElimination.hints forms proof

noncomputable def runRegisteredEliminations (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators) {goal : Goal c mode}
    (written : Written scope decls goal) :
    Option (Result forms probes (withRegisteredEliminations forms hints) checks host recognizer written) :=
  run forms probes (withRegisteredEliminations forms hints) checks host recognizer guardBases coverBases generators written

theorem runRegisteredEliminations_reads (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators) {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal} (checked : Written.Checks host recognizer written output) :
    ∃ result, runRegisteredEliminations forms probes hints checks host recognizer guardBases coverBases generators written =
      some result ∧ observe forms probes (withRegisteredEliminations forms hints) checks result =
      some (observeOutput goal output) :=
  run_reads forms probes (withRegisteredEliminations forms hints) checks host recognizer guardBases coverBases generators checked

def withRegisteredRecursors {atoms : ResidualSigmaKeys.Atoms} (resolve : ResidualSigmaKeys.AtomReader atoms)
    (registry : ScopedNatElimination.Registry atoms) : Hints :=
  fun proof => (withRegisteredEliminations forms hints proof).orElse fun _ =>
    ScopedNatElimination.hints forms resolve registry proof

/-- The written entry uses the original Path/Glue computations, the
    actual selected dependent Nat methods, and optional typed replies
    for individual unresolved rule families. -/
noncomputable def runRegisteredFamilies (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {atoms : ResidualSigmaKeys.Atoms} (resolve : ResidualSigmaKeys.AtomReader atoms)
    (registry : ScopedNatElimination.Registry atoms) (localChecks : Integrated.Partial.LocalChecks)
    (respond : Integrated.Partial.RuleFamilyDecisions.Responder localChecks)
    {goal : Goal c mode} (written : Written scope decls goal) :
    Option (Result forms probes (withRegisteredRecursors forms hints resolve registry)
      (Integrated.Partial.RuleFamilyDecisions.withResponses localChecks respond) host recognizer written) :=
  run forms probes (withRegisteredRecursors forms hints resolve registry)
    (Integrated.Partial.RuleFamilyDecisions.withResponses localChecks respond) host recognizer guardBases coverBases generators written

theorem runRegisteredFamilies_reads (host : Host) (recognizer : Recognizer) (guardBases : GuardBases)
    (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {atoms : ResidualSigmaKeys.Atoms} (resolve : ResidualSigmaKeys.AtomReader atoms)
    (registry : ScopedNatElimination.Registry atoms) (localChecks : Integrated.Partial.LocalChecks)
    (respond : Integrated.Partial.RuleFamilyDecisions.Responder localChecks)
    {goal : Goal c mode} {written : Written scope decls goal} {output : Output scope goal}
    (checked : Written.Checks host recognizer written output) :
    ∃ result, runRegisteredFamilies forms probes hints host recognizer guardBases coverBases generators
        resolve registry localChecks respond written = some result ∧
      observe forms probes (withRegisteredRecursors forms hints resolve registry)
        (Integrated.Partial.RuleFamilyDecisions.withResponses localChecks respond) result = some (observeOutput goal output) :=
  run_reads forms probes (withRegisteredRecursors forms hints resolve registry)
    (Integrated.Partial.RuleFamilyDecisions.withResponses localChecks respond) host recognizer guardBases coverBases generators checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CheckedWrittenExecution
