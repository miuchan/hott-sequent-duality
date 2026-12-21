import CubicalNativeSourceFormationRegistration
import CubicalNativeRegisteredRootResponses

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceRegisteredExecution

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver)
open GeneratedFormation.SourceRegistration (Compare Table buildProof headFields_listed siteFields_listed)
open NativeCutProof (computedPathRedex declaredPathRedex glueRedex)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection cutQuery)
open Integrated.Partial (LocalChecks)
open Integrated.Partial.RuleFamilyDecisions (Responder)
open ResidualSigmaKeys (Atoms AtomReader)
open ResidualReceiptCatalogue (ScopedProof)
open ResidualReceiptDiscovery (Hints)
open NativeTerms (GuardBases)
open WrittenNat (Recognizer)
open DependentPaths (Ambient Interval BoundaryMatches Endpoints)
open DependentNat (eliminateProof natural naturalForm)

set_option maxHeartbeats 950000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
  {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)
  (probe : Compare) (initial : Table)

private inductive Family
  | recursor
  | path
  | glue
  | other

private def family : NativeJudgement true scope a → Family
  | .apply _ _ _ => .recursor
  | .pathApply _ _ _ _ => .path
  | .unglue _ _ => .glue
  | _ => .other

/-- A local registration has its own fresh name table. Only the exact
ordinary-family root survives the lookup, with no dependency on those
names in its public result. -/
def select (proof : NativeJudgement true scope a) :
    Option {after // strategyRoots.moves proof after} :=
  (buildProof probe initial (pack proof)).bind fun matched =>
    let forms := matched.registry.resolve
    match family proof with
    | .recursor => RegisteredRootResponses.readNat forms resolve methods proof
    | .path => RegisteredRootResponses.readPath forms proof
    | .glue => RegisteredRootResponses.readGlue forms proof
    | .other => none

theorem select_unavailable (proof : NativeJudgement true scope a)
    (unavailable : buildProof probe initial (pack proof) = none) :
    select resolve methods probe initial proof = none := by
  simp only [select, unavailable, Option.bind_none]

/-- Supply an actual root only for a missing ordinary-family request.
A failed registration or failed consultation leaves it pending. -/
def respond (checks : LocalChecks) : Responder checks :=
  fun proof request =>
    match request with
    | ⟨.ordinary, _, _⟩ => (select resolve methods probe initial proof).map (fun selected => .found selected)
    | _ => none

theorem respond_ordinary (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) (missing : checks.ordinary proof eligible = none) :
    respond resolve methods probe initial checks proof ⟨.ordinary, eligible, missing⟩ =
      (select resolve methods probe initial proof).map (fun selected => .found selected) := rfl

/-- Prefer a freshly registered Nat computation to ordinary λ β on the
encoded recursor. An unanswered query uses exactly the old check. -/
def preferRegistered (checks : LocalChecks) : LocalChecks :=
  {checks with ordinary := fun proof eligible =>
    ((select resolve methods probe initial proof).map (fun selected => .found selected)).orElse fun _ => checks.ordinary proof eligible }

theorem preferRegistered_found (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) {selected : {after // strategyRoots.moves proof after}}
    (found : select resolve methods probe initial proof = some selected) :
    (preferRegistered resolve methods probe initial checks).ordinary proof eligible = some (.found selected) := by
  simp only [preferRegistered, found, Option.map_some, Option.orElse_some]

theorem preferRegistered_fallback (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : principalHead proof = true) (unavailable : select resolve methods probe initial proof = none) :
    (preferRegistered resolve methods probe initial checks).ordinary proof eligible = checks.ordinary proof eligible := by
  simp only [preferRegistered, unavailable, Option.map_none, Option.orElse_none]

theorem preferRegistered_query (checks : LocalChecks) (proof : NativeJudgement true scope a)
    {absent : ∀ after, ¬ NativeJudgement.innermostCutRoots.moves proof after}
    (structural : cutQuery proof = .absent absent)
    {selected : {after // strategyRoots.moves proof after}}
    (found : select resolve methods probe initial proof = some selected) :
    (preferRegistered resolve methods probe initial checks).query proof =
      some (.found ⟨selected.val, .inl (.inr (.inl (.inl selected.property)))⟩) := by
  have eligible := principalHead_required selected.property
  have chosen := preferRegistered_found resolve methods probe initial checks proof eligible found
  simp only [LocalChecks.query, NativeJudgement.StepSearch.OptionalQuery.union,
    NativeJudgement.StepSearch.OptionalQuery.complete, structural, NativeJudgement.StepSearch.OptionalQuery.gate,
    dite_eq_left eligible, chosen]
  rfl

section PathGlue

theorem computed_available {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) (position : Map c Interval)
    (ready : (buildProof probe initial (computedPathRedex body position)).isSome = true) :
    (select resolve methods probe initial (computedPathRedex body position).proof).isSome = true := by
  have exposed := GeneratedFormation.SourceRegistration.expose_computed_available probe initial body position ready
  obtain ⟨registered, namesRead⟩ := Option.isSome_iff_exists.mp ready
  simp only [GeneratedFormation.SourceRegistration.exposePath, namesRead] at exposed
  change (ScopedPathApplication.expose registered.registry.resolve (computedPathRedex body position).proof).isSome = true at exposed
  have reread : buildProof probe initial (pack (computedPathRedex body position).proof) = some registered := namesRead
  rw [select, reread]
  change (RegisteredRootResponses.readPath registered.registry.resolve
    (computedPathRedex body position).proof).isSome = true
  simpa only [RegisteredRootResponses.readPath, Option.isSome_map] using exposed

theorem declared_available {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)
    (position : Map c Interval)
    (ready : (buildProof probe initial (declaredPathRedex boundary body checked position)).isSome = true) :
    (select resolve methods probe initial (declaredPathRedex boundary body checked position).proof).isSome = true := by
  have exposed := GeneratedFormation.SourceRegistration.expose_declared_available probe initial boundary body checked position ready
  obtain ⟨registered, namesRead⟩ := Option.isSome_iff_exists.mp ready
  simp only [GeneratedFormation.SourceRegistration.exposePath, namesRead] at exposed
  change (ScopedPathApplication.expose registered.registry.resolve (declaredPathRedex boundary body checked position).proof).isSome = true at exposed
  have reread : buildProof probe initial (pack (declaredPathRedex boundary body checked position).proof) = some registered := namesRead
  rw [select, reread]
  change (RegisteredRootResponses.readPath registered.registry.resolve
    (declaredPathRedex boundary body checked position).proof).isSome = true
  simpa only [RegisteredRootResponses.readPath, Option.isSome_map] using exposed

theorem glue_available (formed : DependentGlue.Formation c)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side) (chosen : base.formation = formed.base)
    (ready : (buildProof probe initial (glueRedex formed base part valid)).isSome = true) :
    (select resolve methods probe initial (glueRedex formed base part valid).proof).isSome = true := by
  have exposed := GeneratedFormation.SourceRegistration.expose_glue_available probe initial formed base part valid chosen ready
  obtain ⟨registered, namesRead⟩ := Option.isSome_iff_exists.mp ready
  simp only [GeneratedFormation.SourceRegistration.exposeGlue, namesRead] at exposed
  change (ScopedGlueElimination.expose registered.registry.resolve (glueRedex formed base part valid).proof).isSome = true at exposed
  have reread : buildProof probe initial (pack (glueRedex formed base part valid).proof) = some registered := namesRead
  rw [select, reread]
  change (RegisteredRootResponses.readGlue registered.registry.resolve
    (glueRedex formed base part valid).proof).isSome = true
  simpa only [RegisteredRootResponses.readGlue, Option.isSome_map] using exposed

end PathGlue

section Nat

private abbrev natSource (entry : ScopedNatElimination.Entry atoms c) (form : Derivation _ entry.motive)
    (input : Section (natural c)) : NativeCutProof scope :=
  pack (eliminateProof form entry.methods (.supplied (scope := scope) (naturalForm c) input))

private theorem natArgument_listed (entry : ScopedNatElimination.Entry atoms c) (form : Derivation _ entry.motive)
    (input : Section (natural c)) :
    ScopedProof.ofProof (pack (.supplied (scope := scope) (naturalForm c) input)) ∈
      AdaptiveResidualDecisions.premises (natSource (scope := scope) entry form input).proof := by
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises _ ++
    AdaptiveResidualDecisions.premises (.supplied (scope := scope) (naturalForm c) input)
  apply List.mem_append_right
  rw [AdaptiveResidualDecisions.premises.eq_def]
  exact List.mem_cons_self

/-- The fresh table names the original recursor motive and the supplied
argument formation. Method names and finite geometric probes remain
explicit registrations, and uniformity is still tested. -/
theorem nat_available (entry : ScopedNatElimination.Entry atoms c)
    (listed : entry ∈ (methods.methods scope).entries)
    (observed : resolve (.member entry.methods.recursor) = some entry.registered)
    (form : Derivation _ entry.motive) (input : Section (natural c))
    {probes : FiniteGenerators c} (generated : methods.generators scope = some probes)
    (uniform : UniformNatHead.ConstructorCase
      (⟨input, .supplied (scope := scope) (naturalForm c) input⟩ : Scoped.Read scope))
    (ready : (buildProof probe initial (natSource (scope := scope) entry form input)).isSome = true) :
    (select resolve methods probe initial (natSource (scope := scope) entry form input).proof).isSome = true := by
  obtain ⟨registered, namesRead⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨natNamed⟩ := registered.certificate (naturalForm c) fun item named =>
    siteFields_listed (natSource (scope := scope) entry form input)
      (natArgument_listed entry form input) (List.mem_append_left _ named)
  obtain ⟨motiveNamed⟩ := registered.certificate form fun item named =>
    headFields_listed (natSource (scope := scope) entry form input) (List.mem_cons_of_mem _ named)
  have matched := (ScopedNatElimination.find_registered registered.registry.resolve resolve methods
    entry listed observed form input registered.registry.complete natNamed motiveNamed generated).mpr uniform
  obtain ⟨picked, pickedRead⟩ := Option.isSome_iff_exists.mp matched
  obtain ⟨result, found, _⟩ := RegisteredRootResponses.readNat_selected registered.registry.resolve resolve methods
    (natSource (scope := scope) entry form input).proof pickedRead
  have reread : buildProof probe initial (pack (natSource (scope := scope) entry form input).proof) = some registered := namesRead
  rw [select, reread]
  change (RegisteredRootResponses.readNat registered.registry.resolve resolve methods
    (natSource (scope := scope) entry form input).proof).isSome = true
  rw [found]
  rfl

end Nat

section Written

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer}

/-- Choose the original checked preparation once. Each subsequent
ordinary-family query builds its names from its present residual. -/
noncomputable def runWritten {names : Names} (baseline : Resolver names)
    (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :
    Option (RegisteredRootResponses.Result hints (preferRegistered resolve methods probe initial checks).query host recognizer written) :=
  (CheckedWrittenExecution.readPrepared host recognizer baseline guards covers generators written).map fun prepared =>
    ⟨prepared, ResidualReceiptDiscovery.run hints (preferRegistered resolve methods probe initial checks).query prepared.ready⟩

theorem runWritten_iff {names : Names} (baseline : Resolver names)
    (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :
    (runWritten resolve methods probe initial baseline hints checks host recognizer guards covers generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true := by
  rw [runWritten, Option.isSome_map, CheckedWrittenExecution.readPrepared_iff]

theorem runWritten_reads {names : Names} (baseline : Resolver names)
    (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten resolve methods probe initial baseline hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember := by
  obtain ⟨source, compiled, reads⟩ := NativeTerms.compile_checked host recognizer checked selects
  have ready := (runWritten_iff resolve methods probe initial baseline hints checks host recognizer guards covers generators written).mpr
    (Option.isSome_iff_exists.mpr ⟨source, compiled⟩)
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp ready
  have same := Option.some.inj (result.prepared.compiles.symm.trans compiled)
  exact ⟨result, found, result.reads.trans ((congrArg NativeCutProof.inferredMember same).trans reads)⟩

theorem runWritten_originalConversion {names : Names} (baseline : Resolver names)
    (hints : Hints) (checks : LocalChecks) {written : Written scope decls goal}
    {result : RegisteredRootResponses.Result hints (preferRegistered resolve methods probe initial checks).query host recognizer written}
    (_returned : runWritten resolve methods probe initial baseline hints checks host recognizer guards covers generators written =
      some result) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      result.prepared.source result.search.search.last :=
  result.prepared.conversion.trans (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital result.search.search.reads.symm))


end Written

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceRegisteredExecution
