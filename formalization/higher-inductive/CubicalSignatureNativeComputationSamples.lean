import CubicalSignatureCheckedComputationSources
import CubicalSignatureAdmittedInferenceReplay
import CubicalSignatureAdmittedNativeRules

namespace NatCubical.Glue.Sections.SignatureNativeComputationSamples

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureConstructorObservation (Configuration)
open SignatureFormedNativeCallReplay (SamplesAlong)
open SignatureAdmittedNativeRules (Configured)
open SignatureAdmittedInferenceReplay (selected_sample_along)
open SignatureReplayAdmission (ReachedScope)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputInferredSites (Request)

universe m

section Samples

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {Y : Diagram.{m,m,m} J}
  (config : Configuration signature Y)

/-- A selected sample is the actual result of the represented host's
    single lookup at the written sort and cubical degree. -/
abbrev Sample (Γ : Context.{m}) (grade : J.Obj × Nat) :=
  {point : Γ.At grade.2 // config.point Γ grade.1 grade.2 = some point}

def readSample (Γ : Context.{m}) (grade : J.Obj × Nat) : Option (Sample config Γ grade) :=
  (config.point Γ grade.1 grade.2).attach

variable {config} {Γ Δ : Context.{m}} {grade : J.Obj × Nat}

def Sample.parameter (sample : Sample config Γ grade) : (d : Nat) × Γ.At d :=
  ⟨grade.2, sample.val⟩

theorem readSample_replay (sample : Sample config Γ grade) :
    readSample config Γ grade = some sample :=
  Option.attach_eq_some _ sample

theorem readSample_none_iff : readSample config Γ grade = none ↔ config.point Γ grade.1 grade.2 = none :=
  Option.attach_eq_none_iff

theorem readSample_present_iff : (readSample config Γ grade).isSome ↔ (config.point Γ grade.1 grade.2).isSome := by
  rw [readSample, Option.isSome_attach]

theorem Sample.agrees (change : Map Δ Γ) (samples : SamplesAlong config change)
    (old : Sample config Γ grade) (next : Sample config Δ grade) : change.apply next.val = old.val :=
  selected_sample_along config change samples grade.1 old.parameter next.parameter rfl old.property next.property

/-- A successful source sample replays at the same written grade.
    Reflection of negative lookups is unnecessary for this direction. -/
theorem Sample.recheck (change : Map Δ Γ) (samples : SamplesAlong config change) (old : Sample config Γ grade) :
    ∃ next : Sample config Δ grade, readSample config Δ grade = some next ∧ change.apply next.val = old.val := by
  obtain ⟨point, chosen, _⟩ := samples grade.1 grade.2 old.property
  let next : Sample config Δ grade := ⟨point, chosen⟩
  exact ⟨next, readSample_replay next, old.agrees change samples next⟩

/-- Preserving a rejected lookup requires only the backward presence
    implication at the grade actually written at this site. -/
theorem readSample_presence_reindex (change : Map Δ Γ) (samples : SamplesAlong config change)
    (reflect : (config.point Δ grade.1 grade.2).isSome → (config.point Γ grade.1 grade.2).isSome) :
    (readSample config Δ grade).isSome ↔ (readSample config Γ grade).isSome := by
  constructor
  · intro found
    exact readSample_present_iff.mpr (reflect (readSample_present_iff.mp found))
  · intro found
    obtain ⟨old, _⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨next, chosen, _⟩ := old.recheck change samples
    exact Option.isSome_of_eq_some chosen

end Samples

section Request

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {registry : HeadResolution.Registry signature} {SortLabel VarLabel : Type m}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

/-- The policy data supplied by the written classifier and result
    catalogue, independent of a native parameter sample. -/
structure RequestFields (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) (VarLabel : Type m)
    (scope motive : Context.{m}) where
  labels : SignatureInferredParameters.Labels VarLabel
  classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) scope
  retain : Nat → Synthesized scope → Bool
  sortEq : DecidableEq J.Obj
  catalog : List (SignatureInferredResultSorts.Candidate sorts X motive)

variable {sorts : Names SortLabel J.Obj} {state : State.{m} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {config : Configuration signature Y} {grade : J.Obj × Nat}

def RequestFields.request (fields : RequestFields sorts X VarLabel state.context reading.binder.scope)
    (sample : Sample config state.context grade) : Request sorts X VarLabel state reading :=
  ⟨sample.parameter, fields.labels, fields.classes, fields.retain, fields.sortEq, fields.catalog⟩

theorem RequestFields.request_sample_exact (fields : RequestFields sorts X VarLabel state.context reading.binder.scope)
    (sample : Sample config state.context grade) :
    config.point state.context grade.1 (fields.request (reading := reading) sample).parameter.1 =
      some (fields.request (reading := reading) sample).parameter.2 :=
  sample.property

end Request

section Located

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (locations : Index → Location current (registry := registry) written)
  (config : Configuration current.stage.compiled.headers.interleaved current.carrier)
  (grade : Index → J.Obj × Nat)

set_option hygiene false in
local notation "Place" state:arg site:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations site

/-- The site determines both the actual lexical state read by the
    compiler and the grade at which to sample it. -/
abbrev LocatedSample (initial : State.{m} Value) (site : Index) :=
  (place : Place initial site) × Sample config place.val.1.context (grade site)

noncomputable def readLocated (initial : State.{m} Value) (site : Index) :
    Option (LocatedSample current locations config grade (environment := environment) (external := external)
      (full := full) (supplier := supplier) (output := output) initial site) :=
  (locateAt current initial locations site).bind fun place : Place initial site =>
    (readSample config place.val.1.context (grade site)).map (fun sample => ⟨place, sample⟩)

set_option hygiene false in
local notation "ReadAt" => readLocated current locations config grade (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output)

theorem readLocated_replay {initial : State.{m} Value} {site : Index} (place : Place initial site)
    (sample : Sample config place.val.1.context (grade site)) :
    ReadAt initial site = some ⟨place, sample⟩ := by
  unfold readLocated
  rw [locateAt_replay current initial locations place, Option.bind_some, readSample_replay sample]
  rfl

theorem readLocated_none_at {initial : State.{m} Value} {site : Index} (place : Place initial site) :
    ReadAt initial site = none ↔
      config.point place.val.1.context (grade site).1 (grade site).2 = none := by
  unfold readLocated
  rw [locateAt_replay current initial locations place, Option.bind_some, Option.map_eq_none_iff, readSample_none_iff]

/-- Admission is used at the actual reached states. The source and
    target queries use one written grade at the preserved address. -/
theorem readLocated_recheck {old next : State.{m} Value} {site : Index}
    (first : Place old site) (shifted : Place next site) {values : ValueRelation.{m}}
    (scope : ReachedScope values (Configured config) first.val.1 shifted.val.1)
    (sample : Sample config first.val.1.context (grade site)) :
    ∃ moved : Sample config shifted.val.1.context (grade site),
      ReadAt next site = some ⟨shifted, moved⟩ ∧
        scope.change.apply moved.val = sample.val := by
  obtain ⟨moved, _, aligned⟩ := sample.recheck scope.change scope.allowed.1
  exact ⟨moved, readLocated_replay current locations config grade shifted moved, aligned⟩

variable (initial : State.{m} Value)
  (fields : ∀ (site : Index) (place : Place initial site),
    RequestFields sorts current.carrier VarLabel place.val.1.context place.val.2.binder.scope)

/-- Materialize a request only after the actual locator and the
    actual configured sample lookup have both succeeded. -/
noncomputable def readRequestAt (site : Index) :
    Option ((place : Place initial site) × Request sorts current.carrier VarLabel place.val.1 place.val.2) :=
  (ReadAt initial site).map fun ⟨place, sample⟩ => ⟨place, (fields site place).request sample⟩

theorem readRequestAt_replay (site : Index) (place : Place initial site)
    (sample : Sample config place.val.1.context (grade site)) :
    readRequestAt current locations config grade initial fields site = some ⟨place, (fields site place).request sample⟩ := by
  unfold readRequestAt
  rw [readLocated_replay current locations config grade place sample]
  rfl

theorem request_parameters_along {old next : State.{m} Value} {site : Index}
    (first : Place old site) (shifted : Place next site) {values : ValueRelation.{m}}
    (scope : ReachedScope values (Configured config) first.val.1 shifted.val.1)
    (prior : RequestFields sorts current.carrier VarLabel first.val.1.context first.val.2.binder.scope)
    (later : RequestFields sorts current.carrier VarLabel shifted.val.1.context shifted.val.2.binder.scope)
    (sample : Sample config first.val.1.context (grade site)) (moved : Sample config shifted.val.1.context (grade site)) :
    let source := prior.request (reading := first.val.2) sample
    let target := later.request (reading := shifted.val.2) moved
    ∃ same : target.parameter.1 = source.parameter.1,
      scope.change.apply (same ▸ target.parameter.2) = source.parameter.2 :=
  ⟨rfl, sample.agrees scope.change scope.allowed.1 moved⟩

end Located

section Written

open SignatureCheckedComputationSources (Marks locateGenerated)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (initial : State.{m} Value) (config : Configuration current.stage.compiled.headers.interleaved current.carrier)
  (grade : Marks written → J.Obj × Nat)

set_option hygiene false in
local notation "WrittenSites" => SignatureCheckedComputationSources.locations (registry := registry) (written := written) current
set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output

/-- The declaration supplies the location and the source policy
    supplies the grade at that location. The cube comes from the host. -/
noncomputable abbrev readMarked (site : Marks written) := readLocated current (WrittenSites) config grade
  (environment := environment) (external := external) (full := full) (supplier := supplier) (output := output) initial site

variable {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
  (checked : SignatureCompleteSignature.elaborate Host initial.context initial.locals written = some telescope)

set_option hygiene false in
local notation "MarkScope" site:arg => (locateGenerated current initial checked site).val.1.context
set_option hygiene false in
local notation "ReadMarked" => readMarked current initial config grade (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output)

theorem readMarked_replay (site : Marks written) (sample : Sample config (MarkScope site) (grade site)) :
    ReadMarked site = some ⟨locateGenerated current initial checked site, sample⟩ :=
  readLocated_replay current (WrittenSites) config grade (locateGenerated current initial checked site) sample

theorem readMarked_none_iff (site : Marks written) :
    ReadMarked site = none ↔ config.point (MarkScope site) (grade site).1 (grade site).2 = none :=
  readLocated_none_at current (WrittenSites) config grade (locateGenerated current initial checked site)

end Written

end NatCubical.Glue.Sections.SignatureNativeComputationSamples
