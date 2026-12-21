import CubicalSignatureInferredParameters
import CubicalSignatureInferredResultSorts

namespace NatCubical.Glue.Sections.SignatureInferredComputationSemantics

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State Reads)
open SignatureGeneratedComputations (Address Occurrence Reading Runtime Site)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "ReadingAt" => Reading environment external full supplier Adapter

set_option hygiene false in
local notation "Host" => environment.localCompiler.identity

/-- Input to profile inference at the actual local state. The host
provides classifiers, written labels and declared sort realizations. -/
structure Request (supplier : SignatureCompleteTerms.Supplier registry environment Value)
    (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) (VarLabel : Type m)
    (state : State.{u} Value) (source : Occurrence registry) where
  parameter : (d : Nat) × state.context.At d
  labels : SignatureInferredParameters.Labels VarLabel
  classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) state.context
  retain : Nat → Synthesized state.context → Bool
  sortEq : DecidableEq J.Obj
  catalog : (reading : ReadingAt state.locals source) →
    List (SignatureInferredResultSorts.Candidate sorts X reading.binder.scope)

namespace Request

variable {state : State.{u} Value} {source : Occurrence registry}
  (request : Request (external := external) (full := full) supplier sorts X VarLabel state source)

abbrev Trace :=
  SignatureInferredParameters.Trace request.labels sorts request.classes request.retain state.locals
    SignatureInferredParameters.PrefixState.empty (SignatureInferredParameters.order state)

noncomputable abbrev readParameters :=
  SignatureInferredParameters.infer request.labels sorts state request.classes request.retain

noncomputable abbrev readSort (reading : ReadingAt state.locals source) :=
  SignatureInferredResultSorts.forReading Host reading request.sortEq (request.catalog reading)

/-- The generated site remembers the exact lexical reading and both
profile checks which determine its constructor head. -/
structure Checked where
  reading : ReadingAt state.locals source
  trace : request.Trace
  parameterRead : request.readParameters = some trace
  result : SignatureInferredResultSorts.Match Host reading.motive.code sorts X
  resultRead : request.readSort reading = some result

noncomputable def infer : Option request.Checked :=
  match SignatureGeneratedComputations.read environment external full supplier Adapter state.locals source with
  | none => none
  | some reading =>
    match request.readParameters.attach with
    | none => none
    | some parameters => (request.readSort reading).attach.map fun result =>
      ⟨reading, parameters.val, parameters.property, result.val, result.property⟩

theorem infer_replay (checked : request.Checked) : request.infer = some checked := by
  unfold infer
  rw [SignatureGeneratedComputations.read_replay environment external full supplier Adapter state.locals checked.reading]
  dsimp only
  rw [Option.attach_eq_some _ ⟨checked.trace, checked.parameterRead⟩]
  dsimp only
  rw [Option.attach_eq_some _ ⟨checked.result, checked.resultRead⟩]
  cases checked
  rfl

theorem infer_iff : request.infer.isSome ↔ Nonempty request.Checked :=
  ⟨fun found => ⟨request.infer.get found⟩, fun ⟨checked⟩ => Option.isSome_of_eq_some (request.infer_replay checked)⟩

/-- Inference succeeds exactly when the retained parameters have a
valid trace and the actual checked motive has a unique declared sort. -/
theorem infer_profile_iff :
    request.infer.isSome ↔ Nonempty request.Trace ∧
      ∃ reading : ReadingAt state.locals source,
        ∃ candidate ∈ request.catalog reading, (Host).converts reading.motive.code candidate.code ∧
          ∀ other ∈ request.catalog reading, (Host).converts reading.motive.code other.code →
            other.sort = candidate.sort := by
  rw [request.infer_iff]
  constructor
  · rintro ⟨checked⟩
    exact ⟨⟨checked.trace⟩, checked.reading, (SignatureInferredResultSorts.resolve_iff
      Host checked.reading.motive.code request.sortEq (request.catalog checked.reading)).mp
        (Option.isSome_of_eq_some checked.resultRead)⟩
  · rintro ⟨⟨trace⟩, reading, resolved⟩
    have readSort := (SignatureInferredResultSorts.resolve_iff
      Host reading.motive.code request.sortEq (request.catalog reading)).mpr resolved
    let result := (request.readSort reading).get readSort
    exact ⟨⟨reading, trace, SignatureInferredParameters.infer_replay request.labels sorts state
      request.classes request.retain trace, result, (Option.some_get readSort).symm⟩⟩

/-- A classifier may provide actual operands in the original
constructor environment at the profiles it assigns to lexical locals. -/
def ProvidesInputs : Prop :=
  ∀ {Scope : Type m} (prior : Prefix J Scope) (names : Names VarLabel Scope) (origin : Scope → Nat)
    (index : Nat) (core : Synthesized state.context) (shape : Shape SortLabel VarLabel) (profile : J.Obj × Nat),
    request.classes prior names origin index core shape profile →
      ∃ cube : (Y.carrier profile.1).At profile.2, (environment.host state.context).operand core cube

namespace Checked

variable {request} (checked : request.Checked)

noncomputable def site : Site (VarLabel := VarLabel) sorts registry :=
  SignatureInferredResultSorts.makeSite checked.reading checked.result request.parameter checked.trace.parameters

theorem source_exact :
    SignatureCompleteTerms.elaborate registry environment external full supplier Adapter
      state.context state.locals checked.site.source.raw = some checked.reading.lexicalValue :=
  checked.reading.lexical_exact

theorem input_exact : checked.site.parameters.inputs = checked.trace.final.prior.arity :=
  checked.trace.inputs_exact

noncomputable def inputOrigin (slot : checked.site.parameters.inputs.scope.Variable) :=
  Classical.choice (checked.trace.inferred_slot slot)

private theorem operand_present (provided : request.ProvidesInputs)
    (slot : checked.site.parameters.inputs.scope.Variable) :
    ((environment.host state.context).read (i := checked.site.parameters.inputs.scope.sort slot)
      (d := checked.site.parameters.inputs.scope.cube slot) (checked.inputOrigin slot).core).isSome := by
  let source := checked.inputOrigin slot
  let realizes (profile : J.Obj × Nat) :=
    ∃ cube : (Y.carrier profile.1).At profile.2, (environment.host state.context).operand source.core cube
  have atRead := provided source.before.prior source.before.names source.before.origin _
    source.core source.classified.val.shape source.classified.val.profile source.classified.val.explains
  obtain ⟨cube, operand⟩ :
      realizes (checked.site.parameters.inputs.scope.sort slot, checked.site.parameters.inputs.scope.cube slot) :=
    source.profile_exact ▸ atRead
  exact Option.isSome_of_eq_some (((environment.host state.context).read_exact source.core cube).mpr operand)

/-- Reuse actual host lookups at inferred slots to fill the tuple. -/
noncomputable def operandTuple (provided : request.ProvidesInputs) : checked.site.parameters.inputs.scope.Env Y :=
  fun slot => ((environment.host state.context).read (checked.inputOrigin slot).core).get (checked.operand_present provided slot)

theorem operand_exact (provided : request.ProvidesInputs) (slot : checked.site.parameters.inputs.scope.Variable) :
    let source := checked.inputOrigin slot
    state.locals[checked.trace.final.origin (checked.trace.rawSlot slot)]? = some source.value ∧
      source.value.eraseCore = some source.core ∧
      (environment.host state.context).operand source.core (checked.operandTuple provided slot) := by
  let source := checked.inputOrigin slot
  exact ⟨source.found, source.read,
    ((environment.host state.context).read_exact source.core _).mp (Option.some_get (checked.operand_present provided slot)).symm⟩

/-- Every emitted raw slot is spelled by the assigned name of its
original lexical position. -/
def emittedToken {Token : Type m} (label : SortLabel) (degree : Nat)
    (slot : (((checked.trace.parameters.emit (Token := Token) label degree).layout .empty
      (checked.trace.parameters.rawChoice (Token := Token) label degree))).Slot) :
    { token : VarLabel // (checked.trace.emittedNames (Token := Token) label degree).denotes token slot } :=
  ⟨request.labels.print (checked.trace.emittedOrigin label degree slot),
    (checked.trace.emitted_name_exact label degree _ slot).mpr rfl⟩

/-- The generated runtime uses the projection of the inferred sort.
Any re-read of the same source uses the same checked motive. -/
noncomputable def interpretation (reading : ReadingAt state.locals source) :
    Map reading.target (X.carrier checked.site.resultSort) :=
  cast (congrArg (fun read : ReadingAt state.locals source => Map read.target (X.carrier checked.site.resultSort))
    (checked.reading.unique reading))
    (SignatureInferredResultSorts.interpretation checked.reading checked.result)

end Checked
end Request

section Located

variable {root : SignatureCompleteTerms.Raw registry}
  (initial : State.{u} Value) (rootRead : Reads registry environment external full supplier Adapter initial root)
  (selected : Address root → Prop)

set_option hygiene false in
local notation "Locations" => {address : Address root // selected address}

set_option hygiene false in
local notation "StateAt" => fun (address : Locations) =>
  SignatureGeneratedComputations.pathState initial rootRead address.val

variable (request : ∀ address : Locations,
    Request (external := external) (full := full) supplier sorts X VarLabel (StateAt address) address.val.1)

/-- Infer the computation sites of a checked root at their recovered
lexical scopes. -/
noncomputable def inferSites : Option (∀ address : Locations, (request address).Checked) := by
  classical
  exact if inferred : ∀ address, (request address).infer.isSome
    then some (fun address => (request address).infer.get (inferred address)) else none

theorem inferSites_iff :
    (inferSites initial rootRead selected request).isSome ↔ ∀ address : Locations, Nonempty (request address).Checked := by
  classical
  unfold inferSites
  split
  · rename_i all
    exact ⟨fun _ address => (request address).infer_iff.mp (all address), fun _ => rfl⟩
  · rename_i missing
    constructor
    · intro impossible
      cases impossible
    · intro found
      exact (missing fun address => (request address).infer_iff.mpr (found address)).elim

variable (checked : ∀ address : Locations, (request address).Checked)

noncomputable abbrev generatedSites (address : Locations) := (checked address).site

/-- The runtime uses the inferred scopes, sort projections and
retained argument profiles of the entire batch. -/
noncomputable def runtime (parameters : Locations → Type m)
    (point : ∀ address, parameters address → (StateAt address).context.At (request address).parameter.1)
    (inputs : ∀ address, parameters address →
      (generatedSites initial rootRead selected request checked address).parameters.inputs.scope.Env X) :
    Runtime (generatedSites initial rootRead selected request checked) environment external full supplier Adapter X where
  locals address := (StateAt address).locals
  Parameter := parameters
  point := point
  inputs := inputs
  interpretation address := (checked address).interpretation

end Located

section NamedChart

variable {root : SignatureCompleteTerms.Raw registry}
  (initial : State.{u} Value) (rootRead : Reads registry environment external full supplier Adapter initial root)
  (selected : Address root → Prop)

set_option hygiene false in
local notation "Locations" => {address : Address root // selected address}

set_option hygiene false in
local notation "StateAt" => fun (address : Locations) =>
  SignatureGeneratedComputations.pathState initial rootRead address.val

variable (request : ∀ address : Locations,
    Request (external := external) (full := full) supplier sorts Y VarLabel (StateAt address) address.val.1)
  (checked : ∀ address : Locations, (request address).Checked)

/-- At the supplied chart, the inferred profile also supplies the
runtime input tuple through its checked lexical operand names. -/
noncomputable def chartRuntime (provided : ∀ address, (request address).ProvidesInputs) :
    Runtime (generatedSites initial rootRead selected request checked) environment external full supplier Adapter Y :=
  runtime initial rootRead selected request checked (fun _ => PUnit)
    (fun address _ => (request address).parameter.2)
    (fun address _ => (checked address).operandTuple (provided address))

end NamedChart

end NatCubical.Glue.Sections.SignatureInferredComputationSemantics
