import CubicalNativeCheckedWrittenExecution
import CubicalNativeScopedMixedEvaluation
import CubicalNativeScopedKanSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredRootResponses

open ScheduledRussellProducts (Small)
open GeneratedFormation (Names Resolver)
open ResidualSigmaKeys (Atoms AtomReader)
open NativeCutProof (boundaryPrincipalPackedRoots)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection OptionalQuery cutQuery)
open Integrated.Partial (LocalChecks)
open Integrated.Partial.RuleFamilyDecisions (Responder)
open WrittenNat (Recognizer)
open NativeTerms (GuardBases)
open ResidualReceiptDiscovery (Hints)
open NativeExecution (observeOutput)
open DependentNat (Methods natural naturalForm zero successor zeroReduct successorReduct stepIndex)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
  {names : Names} {atoms : Atoms} (forms : Resolver names) (resolve : AtomReader atoms)
  (registry : ScopedNatElimination.Registry atoms)

private abbrev PackedOrdinary (source target : NativeCutProof scope) :=
  boundaryPrincipalPackedRoots.moves source target ∨ LeafRoot source target

private theorem packed_reads {source target : NativeCutProof scope} (move : PackedOrdinary source target) :
    source.inferredMember = target.inferredMember :=
  move.elim NativeCutProof.boundaryPrincipalPackedRoots_preservesJudgement
    (fun leaf => leaf.full.preserves_inferredMember)

/-- Align the selected native target at the original dependent section
    and certify the actual ordinary-family root, not only its context. -/
def align {proof : NativeJudgement true scope a} {target : NativeCutProof scope}
    (move : PackedOrdinary (pack proof) target) :
    {answer : {after // strategyRoots.moves proof after} // pack answer.val = target} := by
  obtain ⟨type, member, next⟩ := target
  have same := InferredMember.mk.inj (packed_reads move)
  have typeEq : A = type := same.1
  subst type
  have memberEq : a = member := eq_of_heq same.2.1
  subst member
  exact ⟨⟨next, move⟩, rfl⟩

private theorem path_root {source : NativeCutProof scope} (head : ScopedPathApplication.Head source) :
    PackedOrdinary source head.betaTarget := by
  cases head with
  | computed body position =>
    exact .inl (.inl (.inl (.inl (.contract body position (MixedSubstitution.Code.factor _ (DependentPaths.siteMap position))))))
  | declared boundary body checked position =>
    exact .inl (.inl (.inr (.beta boundary body checked position (MixedSubstitution.Code.factor _ (DependentPaths.siteMap position)))))

private theorem glue_root {source : NativeCutProof scope} (head : ScopedGlueElimination.Head source) :
    PackedOrdinary source head.target :=
  .inl (.inr (.inl head.beta))

private theorem selected_nat_root {source : NativeCutProof scope} (head : ScopedNatElimination.Head source)
    (shape : UniformNatHead.Decision head.argument) {selected : ScopedPathApplication.Selected source}
    (found : head.select shape = some selected) : LeafRoot source selected.target := by
  cases head with
  | checked form methods argument =>
    cases shape with
    | zero read =>
      have exactTarget := congrArg (Option.map ScopedPathApplication.Selected.target) found
      rw [ScopedNatElimination.Head.select_zero form methods argument read] at exactTarget
      have same := Option.some.inj exactTarget
      change argument = zero at read
      cases read
      rw [← same]
      exact .zero form methods (.pull form zero.member)
    | successor pred read =>
      have exactTarget := congrArg (Option.map ScopedPathApplication.Selected.target) found
      rw [ScopedNatElimination.Head.select_successor form methods argument pred read] at exactTarget
      have same := Option.some.inj exactTarget
      change argument = successor pred.value at read
      cases read
      rw [← same]
      exact .successor form methods pred (.pull form (stepIndex _))
    | mixed zeroSite succSite => contradiction

private theorem nat_root {source : NativeCutProof scope} {selected : ScopedPathApplication.Selected source}
    (found : ScopedNatElimination.find forms resolve registry source = some selected) : PackedOrdinary source selected.target := by
  unfold ScopedNatElimination.find at found
  obtain ⟨head, _, afterHead⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨probes, _, chosen⟩ := Option.bind_eq_some_iff.mp afterHead
  exact .inr (selected_nat_root head (UniformNatHead.decideHead probes.down head.argument) chosen)

def readNat (proof : NativeJudgement true scope a) :
    Option {after // strategyRoots.moves proof after} :=
  (ScopedNatElimination.find forms resolve registry (pack proof)).attach.map fun chosen =>
    (align (nat_root forms resolve registry chosen.property)).val

theorem readNat_selected (proof : NativeJudgement true scope a) {selected : ScopedPathApplication.Selected (pack proof)}
    (chosen : ScopedNatElimination.find forms resolve registry (pack proof) = some selected) :
    ∃ result, readNat forms resolve registry proof = some result ∧ pack result.val = selected.target := by
  unfold readNat
  have attached : ∀ {α : Type 1} {read : Option α} {value : α} (seen : read = some value),
      read.attach = some ⟨value, seen⟩ := by
    intro α read value seen
    cases seen
    rfl
  rw [attached chosen, Option.map_some]
  exact ⟨_, rfl, (align (nat_root forms resolve registry chosen)).property⟩

def readPath (proof : NativeJudgement true scope a) :
    Option {after // strategyRoots.moves proof after} :=
  (ScopedPathApplication.expose forms proof).map fun head => (align (path_root head)).val

def readGlue (proof : NativeJudgement true scope a) :
    Option {after // strategyRoots.moves proof after} :=
  (ScopedGlueElimination.expose forms proof).map fun head => (align (glue_root head)).val

def readOrdinary (proof : NativeJudgement true scope a) :
    Option {after // strategyRoots.moves proof after} :=
  (AutomaticOrdinaryCuts.readReceipt forms (pack proof)).map fun selected =>
    (align (.inl (.inl (.inl (.inr selected.beta))))).val

/-- Prefer a registered Nat computation to ordinary λ β on the same
    encoded application. All recognizers return a step of the original
    ordinary family, at the literal current proof. -/
def select (proof : NativeJudgement true scope a) : Option {after // strategyRoots.moves proof after} :=
  (readNat forms resolve registry proof).orElse fun _ =>
    (readPath forms proof).orElse fun _ =>
      (readGlue forms proof).orElse fun _ => readOrdinary forms proof

theorem selectNat_first (proof : NativeJudgement true scope a) {selected : ScopedPathApplication.Selected (pack proof)}
    (chosen : ScopedNatElimination.find forms resolve registry (pack proof) = some selected) :
    ∃ result, select forms resolve registry proof = some result ∧ pack result.val = selected.target := by
  obtain ⟨result, read, same⟩ := readNat_selected forms resolve registry proof chosen
  exact ⟨result, by simp only [select, read, Option.orElse_some], same⟩

/-- Install only the registered native positives at the ordinary gate.
    Every other family retains its original reader. -/
def preferRegistered (checks : LocalChecks) : LocalChecks :=
  { checks with ordinary := fun proof eligible =>
    ((select forms resolve registry proof).map (fun answer => .found answer)).orElse fun _ =>
      checks.ordinary proof eligible }

theorem preferRegistered_ordinary (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) {chosen : {after // strategyRoots.moves proof after}}
    (read : select forms resolve registry proof = some chosen) :
    (preferRegistered forms resolve registry checks).ordinary proof eligible = some (.found chosen) := by
  simp only [preferRegistered, read, Option.map_some, Option.orElse_some]

/-- At a certified cut-free root, the integrated query itself returns
    the selected registered answer before considering later families. -/
theorem preferRegistered_query (checks : LocalChecks) (proof : NativeJudgement true scope a)
    {absent : ∀ after, ¬ NativeJudgement.innermostCutRoots.moves proof after}
    (structural : cutQuery proof = .absent absent)
    {chosen : {after // strategyRoots.moves proof after}} (read : select forms resolve registry proof = some chosen) :
    (preferRegistered forms resolve registry checks).query proof =
      some (.found ⟨chosen.val, .inl (.inr (.inl (.inl chosen.property)))⟩) := by
  have eligible := principalHead_required chosen.property
  have selected := preferRegistered_ordinary forms resolve registry checks proof eligible read
  simp only [LocalChecks.query, OptionalQuery.union, OptionalQuery.complete, structural, OptionalQuery.gate,
    dite_eq_left eligible, selected]
  rfl

/-- The actual registered ordinary roots and the separately checked
    conversion tests can also answer a named family request. -/
def respond (checks : LocalChecks) (probes : Integrated.ConversionDecision.ProbeLookup) : Responder checks :=
  fun proof request => match request with
  | ⟨.ordinary, _, _⟩ => (select forms resolve registry proof).map (fun chosen => .found chosen)
  | ⟨.identity, _, _⟩ => Integrated.ConversionDecision.identity forms probes proof
  | ⟨.inverse, _, _⟩ => Integrated.ConversionDecision.inversePair forms probes proof
  | _ => none

section Written

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer}

structure Result (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    (written : Written scope decls goal) where
  prepared : CheckedWrittenExecution.Prepared host recognizer written
  search : ResidualReceiptDiscovery.Result hints checks prepared.ready

theorem Result.reads {hints : Hints} {checks : Integrated.Partial.Query} {written : Written scope decls goal}
    (result : Result hints checks host recognizer written) :
    result.search.search.last.inferredMember = result.prepared.source.inferredMember :=
  result.search.search.reads.trans result.prepared.reads

private noncomputable def runOnPrepared (hints : Hints) (checks : Integrated.Partial.Query)
    (runner : ∀ source : NativeCutProof scope, ResidualReceiptDiscovery.Result hints checks source)
    (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) : Option (Result hints checks host recognizer written) :=
  (CheckedWrittenExecution.readPrepared host recognizer forms guards covers generators written).map fun prepared =>
    ⟨prepared, runner prepared.ready⟩

private theorem runOnPrepared_reads (hints : Hints) (checks : Integrated.Partial.Query)
    (runner : ∀ source : NativeCutProof scope, ResidualReceiptDiscovery.Result hints checks source)
    (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runOnPrepared forms hints checks runner host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember := by
  obtain ⟨source, compiled, reads⟩ := NativeTerms.compile_checked host recognizer checked selects
  have ready := (CheckedWrittenExecution.readPrepared_iff host recognizer forms guards covers generators written).mpr
    (Option.isSome_iff_exists.mpr ⟨source, compiled⟩)
  obtain ⟨prepared, found⟩ := Option.isSome_iff_exists.mp ready
  let result : Result hints checks host recognizer written := ⟨prepared, runner prepared.ready⟩
  have same := Option.some.inj (prepared.compiles.symm.trans compiled)
  refine ⟨result, ?_, result.reads.trans ((congrArg NativeCutProof.inferredMember same).trans reads)⟩
  rw [runOnPrepared, found]
  rfl

/-- The original source prefix enters the native local scheduler with
    registered ordinary roots before syntactic alternatives, including
    ordinary β on the encoding of a Nat eliminator. -/
noncomputable def runWritten (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :
    Option (Result hints (preferRegistered forms resolve registry checks).query host recognizer written) :=
  runOnPrepared forms hints (preferRegistered forms resolve registry checks).query
    (ResidualReceiptDiscovery.run hints (preferRegistered forms resolve registry checks).query)
    host recognizer guards covers generators written

theorem runWritten_reads (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten forms resolve registry hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember :=
  runOnPrepared_reads forms hints (preferRegistered forms resolve registry checks).query
    (ResidualReceiptDiscovery.run hints (preferRegistered forms resolve registry checks).query)
    host recognizer guards covers generators checked selects

/-- A successful scoped evaluation supplies the actual prefix to the
    residual scheduler. Its local registered roots remain available. -/
def runMixed (queries : ScopedMixedEvaluation.Queries atoms) (hints : Hints) (checks : LocalChecks)
    (source : NativeCutProof scope) :
    ResidualReceiptDiscovery.Result hints (preferRegistered forms resolve queries.naturals checks).query source :=
  let effective : Integrated.Partial.Query := (preferRegistered forms resolve queries.naturals checks).query
  match ScopedMixedEvaluation.execute forms resolve queries source with
  | none => ResidualReceiptDiscovery.run hints effective source
  | some executed =>
    (ResidualReceiptDiscovery.run hints effective (pack executed.reduct)).prepend hints effective executed.exactTrace

noncomputable def runMixedWritten (queries : ScopedMixedEvaluation.Queries atoms) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls goal) :
    Option (Result hints (preferRegistered forms resolve queries.naturals checks).query host recognizer written) :=
  runOnPrepared forms hints (preferRegistered forms resolve queries.naturals checks).query
    (runMixed forms resolve queries hints checks) host recognizer guards covers generators written

theorem runMixedWritten_reads (queries : ScopedMixedEvaluation.Queries atoms) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) {written : Written scope decls goal} {output : Output scope goal}
    {term : SurfaceReading scope} (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runMixedWritten forms resolve queries hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember :=
  runOnPrepared_reads forms hints (preferRegistered forms resolve queries.naturals checks).query
    (runMixed forms resolve queries hints checks) host recognizer guards covers generators checked selects

variable {kanAtoms : ScopedKanSelection.Atoms} (readKan : ScopedKanSelection.AtomReader kanAtoms)

/-- The finite raw Kan inspection answers gaps in the ordinary family;
    contextual full-wall receipts keep their original mixed relation. -/
def withKan (kan : ScopedKanSelection.Registry forms readKan) (checks : LocalChecks) : LocalChecks :=
  { checks with ordinary := fun proof eligible =>
    (checks.ordinary proof eligible).orElse fun _ =>
      ScopedKanSelection.strategyInspection forms readKan kan proof }

def withKanHints (kan : ScopedKanSelection.Registry forms readKan) (hints : Hints) : Hints := fun proof =>
  (hints proof).orElse fun _ => ScopedKanSelection.hints forms readKan kan proof

noncomputable def runMixedWithKanWritten (queries : ScopedMixedEvaluation.Queries atoms)
    (kan : ScopedKanSelection.Registry forms readKan) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls goal) :
    Option (Result (withKanHints forms readKan kan hints)
      (preferRegistered forms resolve queries.naturals (withKan forms readKan kan checks)).query host recognizer written) :=
  runMixedWritten forms resolve queries (withKanHints forms readKan kan hints) (withKan forms readKan kan checks)
    host recognizer guards covers generators written

theorem runMixedWithKanWritten_reads (queries : ScopedMixedEvaluation.Queries atoms)
    (kan : ScopedKanSelection.Registry forms readKan) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) {written : Written scope decls goal} {output : Output scope goal}
    {term : SurfaceReading scope} (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runMixedWithKanWritten forms resolve readKan queries kan hints checks host recognizer guards covers generators written =
      some result ∧ result.search.search.last.inferredMember = term.inferredMember :=
  runMixedWritten_reads forms resolve queries (withKanHints forms readKan kan hints) (withKan forms readKan kan checks)
    host recognizer guards covers generators checked selects

end Written

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredRootResponses
