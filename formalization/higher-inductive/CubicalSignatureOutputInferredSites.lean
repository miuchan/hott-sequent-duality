import CubicalSignatureOutputDeclarationScope
import CubicalSignatureInferredDomainGuards

namespace NatCubical.Glue.Sections.SignatureOutputInferredSites

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State ReadsWithOutput)
open SignatureGeneratedComputations (Address Occurrence Position ReadingWithOutput Site
  pathStateWithOutput pathReadingWithOutput readWithOutput)
open SignatureGeneratedDeclarationProgram (DeclarationAddress)
open SignatureOutputDeclarationScope (locateComputation)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

set_option hygiene false in
local notation "NativeHost" => environment.localCompiler.identity

/-- Classification and declared sort data for the actual native context
    and the motive of its checked occurrence. -/
structure Request (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) (VarLabel : Type m)
    (state : State.{u} Value) {source : Occurrence registry} (reading : ReadingAt state.locals source) where
  parameter : (d : Nat) × state.context.At d
  labels : SignatureInferredParameters.Labels VarLabel
  classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) state.context
  retain : Nat → Synthesized state.context → Bool
  sortEq : DecidableEq J.Obj
  catalog : List (SignatureInferredResultSorts.Candidate sorts X reading.binder.scope)

namespace Request

variable {state : State.{u} Value} {source : Occurrence registry} {reading : ReadingAt state.locals source}
  (request : Request sorts X VarLabel state reading)

abbrev Trace := SignatureInferredParameters.Trace request.labels sorts request.classes request.retain state.locals
  SignatureInferredParameters.PrefixState.empty (SignatureInferredParameters.order state)

abbrev readParameters : Option request.Trace :=
  SignatureInferredParameters.infer request.labels sorts state request.classes request.retain

abbrev readSort : Option (SignatureInferredResultSorts.Match NativeHost reading.motive.code sorts X) :=
  SignatureInferredResultSorts.resolve NativeHost reading.motive.code request.sortEq request.catalog

/-- The two selected profiles and exact replay of both existing readers. -/
structure Checked where
  trace : request.Trace
  parameterRead : request.readParameters = some trace
  result : SignatureInferredResultSorts.Match NativeHost reading.motive.code sorts X
  resultRead : request.readSort = some result

def infer : Option request.Checked :=
  request.readParameters.attach.bind fun parameters => request.readSort.attach.map fun result =>
    ⟨parameters.val, parameters.property, result.val, result.property⟩

theorem infer_replay (checked : request.Checked) : request.infer = some checked := by
  unfold infer
  rw [Option.attach_eq_some _ ⟨checked.trace, checked.parameterRead⟩]
  dsimp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.result, checked.resultRead⟩]
  cases checked
  rfl

theorem infer_iff : request.infer.isSome ↔ Nonempty request.Trace ∧
    ∃ candidate ∈ request.catalog, (NativeHost).converts reading.motive.code candidate.code ∧
      ∀ other ∈ request.catalog, (NativeHost).converts reading.motive.code other.code → other.sort = candidate.sort := by
  have sortExact := SignatureInferredResultSorts.resolve_iff NativeHost reading.motive.code request.sortEq request.catalog
  constructor
  · intro found
    let checked := request.infer.get found
    exact ⟨⟨checked.trace⟩, sortExact.mp (Option.isSome_of_eq_some checked.resultRead)⟩
  · rintro ⟨⟨trace⟩, uniqueSort⟩
    have selected := sortExact.mpr uniqueSort
    let result := request.readSort.get selected
    exact Option.isSome_of_eq_some (request.infer_replay ⟨trace,
      SignatureInferredParameters.infer_replay request.labels sorts state request.classes request.retain trace,
      result, (Option.some_get selected).symm⟩)

/-- Each classified lexical core can be read as an operand at the
    profile the classifier assigns to it. -/
def ProvidesInputs : Prop :=
  ∀ {Scope : Type m} (prior : Prefix J Scope) (names : Names VarLabel Scope) (origin : Scope → Nat)
    (index : Nat) (core : Synthesized state.context) (shape : Shape SortLabel VarLabel) (profile : J.Obj × Nat),
    request.classes prior names origin index core shape profile →
      ∃ cube : (Y.carrier profile.1).At profile.2, (environment.host state.context).operand core cube

namespace Checked

variable {request} (checked : request.Checked)

/-- Assemble the typed site from the actual occurrence, actual parameter
    cube, inferred parameter telescope, and selected declared result. -/
def site : Site (VarLabel := VarLabel) sorts registry :=
  ⟨source, state.context, request.parameter, checked.result.candidate.token,
    checked.result.candidate.sort, checked.result.candidate.declared, checked.trace.parameters⟩

theorem source_exact :
    SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
      state.context state.locals checked.site.source.raw = some reading.lexicalValue :=
  reading.lexical_exact

theorem inputs_exact : checked.site.parameters.inputs = checked.trace.final.prior.arity :=
  checked.trace.inputs_exact

def inputOrigin (slot : checked.site.parameters.inputs.scope.Variable) :=
  Classical.choice (checked.trace.inferred_slot slot)

private theorem operand_present (provided : request.ProvidesInputs)
    (slot : checked.site.parameters.inputs.scope.Variable) :
    ((environment.host state.context).read (i := checked.site.parameters.inputs.scope.sort slot)
      (d := checked.site.parameters.inputs.scope.cube slot) (checked.inputOrigin slot).core).isSome := by
  let source := checked.inputOrigin slot
  let realizes (profile : J.Obj × Nat) :=
    ∃ cube : (Y.carrier profile.1).At profile.2, (environment.host state.context).operand source.core cube
  have atProfile := provided source.before.prior source.before.names source.before.origin _
    source.core source.classified.val.shape source.classified.val.profile source.classified.val.explains
  obtain ⟨cube, operand⟩ :
      realizes (checked.site.parameters.inputs.scope.sort slot, checked.site.parameters.inputs.scope.cube slot) :=
    source.profile_exact ▸ atProfile
  exact Option.isSome_of_eq_some (((environment.host state.context).read_exact source.core cube).mpr operand)

/-- The generated operands come from the retained locals of the
    output-aware scope, using the actual constructor operand reader. -/
def operandTuple (provided : request.ProvidesInputs) : checked.site.parameters.inputs.scope.Env Y :=
  fun slot => ((environment.host state.context).read (checked.inputOrigin slot).core).get (checked.operand_present provided slot)

theorem operand_exact (provided : request.ProvidesInputs) (slot : checked.site.parameters.inputs.scope.Variable) :
    let source := checked.inputOrigin slot
    state.locals[checked.trace.final.origin (checked.trace.rawSlot slot)]? = some source.value ∧
      source.value.eraseCore = some source.core ∧
      (environment.host state.context).operand source.core (checked.operandTuple provided slot) := by
  let source := checked.inputOrigin slot
  exact ⟨source.found, source.read,
    ((environment.host state.context).read_exact source.core _).mp (Option.some_get (checked.operand_present provided slot)).symm⟩

theorem sort_exact : checked.result.candidate ∈ request.catalog ∧
    ∀ other ∈ request.catalog, (NativeHost).converts reading.motive.code other.code →
      other.sort = checked.site.resultSort :=
  SignatureInferredResultSorts.output_exact NativeHost reading.motive.code request.sortEq request.catalog checked.resultRead

def interpretation : Map reading.target (X.carrier checked.site.resultSort) :=
  checked.result.interpret

end Checked

section Guards

open SignatureInferredDomainGuards (Reifies Plan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

variable {Token Root RootLabel : Type m} {table : Table SortLabel VarLabel Token Root RootLabel}
  (reifies : Reifies (J := J) table state.context)

/-- Reify only the retained domains of the exact inferred parameter trace. -/
def inferGuarded : Option (Σ checked : request.Checked, Plan reifies checked.trace) :=
  request.infer.bind fun checked => (SignatureInferredDomainGuards.infer reifies checked.trace).map
    fun plan => ⟨checked, plan⟩

theorem inferGuarded_replay (checked : request.Checked) (plan : Plan reifies checked.trace) :
    request.inferGuarded reifies = some ⟨checked, plan⟩ :=
  Option.bind_eq_some_iff.mpr ⟨checked, request.infer_replay checked,
    Option.map_eq_some_iff.mpr ⟨plan, SignatureInferredDomainGuards.infer_replay reifies plan, rfl⟩⟩

end Guards
end Request

section Paths

variable {root : SignatureCompleteTerms.Raw registry} (initial : State.{u} Value)
  (rootRead : ReadsWithOutput registry environment external full supplier Adapter output initial root)
  (address : Address root)

/-- An inference request at the exact state and reading of a checked
    term address, including each intervening let and motive binder. -/
abbrev PathRequest (sorts : Names SortLabel J.Obj) (X : Diagram.{m,m,m} J) (VarLabel : Type m) :=
  Request sorts X VarLabel (pathStateWithOutput initial rootRead address) (pathReadingWithOutput initial rootRead address)

theorem path_read_replay (request : PathRequest initial rootRead address sorts X VarLabel) (checked : request.Checked) :
    readWithOutput environment external full supplier Adapter output (pathStateWithOutput initial rootRead address).locals
      checked.site.source = some (pathReadingWithOutput initial rootRead address) :=
  SignatureGeneratedComputations.pathReadingWithOutput_replays initial rootRead address

end Paths

section Declarations

variable {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  {root : SignatureCompleteTerms.Raw registry} {source : Occurrence registry}
  (initial : State.{u} Value) (address : DeclarationAddress written root) (position : Position root source.raw)

abbrev ScopedReading (source : Occurrence registry) :=
  Σ state : State.{u} Value, ReadingAt state.locals source

set_option hygiene false in
local notation "Scoped" => ScopedReading (external := external) (full := full) (supplier := supplier) (output := output) source

variable (request : (located : Scoped) → Request sorts X VarLabel located.1 located.2)

/-- Locate a computation in the original output-aware declarations and
    infer the site from the classifier associated with that exact reading. -/
def inferDeclaration : Option (Σ located : Scoped, (request located).Checked) :=
  (locateComputation registry environment external full supplier output initial address position).bind fun located =>
    (request located).infer.map fun checked => ⟨located, checked⟩

theorem inferDeclaration_replay {located : Scoped}
    (reached : locateComputation registry environment external full supplier output initial address position = some located)
    (checked : (request located).Checked) :
    inferDeclaration initial address position request = some ⟨located, checked⟩ :=
  Option.bind_eq_some_iff.mpr ⟨located, reached, Option.map_eq_some_iff.mpr ⟨checked, (request located).infer_replay checked, rfl⟩⟩

theorem inferDeclaration_eq_some_iff {located : Scoped} (checked : (request located).Checked) :
    inferDeclaration initial address position request = some ⟨located, checked⟩ ↔
      locateComputation registry environment external full supplier output initial address position = some located := by
  constructor
  · intro found
    obtain ⟨actual, reached, profiles⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨chosen, _, same⟩ := Option.map_eq_some_iff.mp profiles
    exact reached.trans (congrArg (fun site : Σ place : Scoped, (request place).Checked => some site.1) same)
  · exact fun reached => inferDeclaration_replay initial address position request reached checked

theorem inferDeclaration_iff : (inferDeclaration initial address position request).isSome ↔
    ∃ located : Scoped,
      locateComputation registry environment external full supplier output initial address position = some located ∧
      Nonempty (request located).Trace ∧
      ∃ candidate ∈ (request located).catalog, (NativeHost).converts located.2.motive.code candidate.code ∧
        ∀ other ∈ (request located).catalog, (NativeHost).converts located.2.motive.code other.code →
          other.sort = candidate.sort := by
  constructor
  · intro found
    let selected := (inferDeclaration initial address position request).get found
    have exactScope := (inferDeclaration_eq_some_iff initial address position request selected.2).mp (Option.some_get found).symm
    have profiles := (request selected.1).infer_iff.mp
      (Option.isSome_of_eq_some ((request selected.1).infer_replay selected.2))
    exact ⟨selected.1, exactScope, profiles⟩
  · rintro ⟨located, reached, profiles⟩
    let checked := (request located).infer.get ((request located).infer_iff.mpr profiles)
    exact Option.isSome_of_eq_some (inferDeclaration_replay initial address position request reached checked)

theorem inferDeclaration_checked
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate (fullHostWithOutput registry environment external full supplier output)
      initial.context initial.locals written = some telescope) :
    ∃ located : Scoped,
      locateComputation registry environment external full supplier output initial address position = some located ∧
      ∀ checked : (request located).Checked,
        inferDeclaration initial address position request = some ⟨located, checked⟩ := by
  obtain ⟨located, reading, reached, _⟩ :=
    SignatureOutputDeclarationScope.locateComputation_checked registry environment external full supplier output
      initial address position accepted
  exact ⟨⟨located.scope, reading⟩, reached, inferDeclaration_replay initial address position request reached⟩

end Declarations
end

end NatCubical.Glue.Sections.SignatureOutputInferredSites
