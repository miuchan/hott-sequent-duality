import CubicalSignatureInferredResultRealizationDriver
import CubicalSignatureDependentResultRealization

namespace NatCubical.Glue.Sections.SignatureDependentResultRealizationDriver

open SignatureGeneratedDeclarationProgram
open SignatureDependentResultRealization
open SignatureInferredResultRealizationDriver (InputProfile)
open SignatureGeneratedComputations (Occurrence Reading)
open SignatureInferredComputationSemantics (generatedSites)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureDynamicComputationSource (Program)
open SignatureGeneratedComputations (Address pathState withCompanions)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m


/-- A named sort, its structural arrow in the current diagram, and
    the evaluated index at the recovered scope. The code and
    realization map are generated from these data. -/
structure IndexReading {J : SortCategory.{m,m}} {SortLabel : Type m}
    (sorts : Names SortLabel J.Obj) (model : Diagram.{m,m,m} J) (Γ : Context.{m}) where
  token : SortLabel
  named : sorts.Reference token
  base : J.Obj
  arrow : J.Hom named.val base
  chosen : Kan Cofibrations.original (model.arrow arrow)
  index : Map Γ (model.carrier base)

def IndexReading.candidate {J : SortCategory.{m,m}} {SortLabel : Type m}
    {sorts : Names SortLabel J.Obj} {model : Diagram.{m,m,m} J} {Γ : Context.{m}}
    (source : IndexReading sorts model Γ) : SignatureInferredResultSorts.Candidate sorts model Γ :=
  indexedCandidate source.named source.arrow source.chosen source.index

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{m}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Term" => SignatureCompleteTerms.Raw registry


/-- Indexed results refer to the family of each actual checked reading.
    The input profile is independent of how that motive is classified. -/
structure ProfileAt (state : SignatureComputationScopes.State.{m} Value) (occurrence : Occurrence registry) where
  input : InputProfile J SortLabel VarLabel state.context
  indices : ∀ reading : Reading environment external full supplier Adapter state.locals occurrence,
    List (IndexReading sorts current.carrier reading.binder.scope)

section Configure

variable {root : Term} (initial : SignatureComputationScopes.State.{m} Value)
  (rootRead : SignatureComputationScopes.Reads registry environment external full supplier Adapter initial root)

/-- Generate the result catalog at the actual based scope of each
    recovered computation occurrence. -/
noncomputable def profiles (selected : Address root → Prop)
    (inputs : ∀ place : {address : Address root // selected address},
      ProfileAt current (environment := environment) (external := external) (full := full)
        (supplier := supplier) (pathState initial rootRead place.val) place.val.1) :
    ∀ place : {address : Address root // selected address},
    SignatureInferredComputationSemantics.Request (external := external) (full := full) supplier sorts
      current.carrier VarLabel (pathState initial rootRead place.val) place.val.1 :=
  fun place =>
    let data := inputs place
    ⟨data.input.parameter, data.input.labels, data.input.classes, data.input.retain,
      sortEq, fun reading => (data.indices reading).map IndexReading.candidate⟩

set_option hygiene false in
local notation "IndexedProfiles" => profiles current initial rootRead

/-- The dependent driver uses the ordinary declaration and guard
    compiler, with only the indexed result data in place of an arbitrary
    result catalog. -/
structure IndexedConfiguration where
  selected : Address root → Prop
  inputs : ∀ place : {address : Address root // selected address},
    ProfileAt current (environment := environment) (external := external) (full := full)
      (supplier := supplier) (pathState initial rootRead place.val) place.val.1
  domains : ∀ checked : ∀ place, (IndexedProfiles selected inputs place).Checked,
    ∀ place : {address : Address root // selected address}, SignatureInferredDomainGuards.Reifies (J := J)
      (SignatureAppendedDomainAssembly.JoinedTable (Token := Token) current.stage
        (withCompanions (generatedSites initial rootRead selected (IndexedProfiles selected inputs) checked)))
      (pathState initial rootRead place.val).context
  methods : ∀ checked : ∀ place, (IndexedProfiles selected inputs place).Checked,
    Option (∀ position : BetaSites (generatedSites initial rootRead selected (IndexedProfiles selected inputs) checked),
      UpperMethod current initial rootRead selected (IndexedProfiles selected inputs) checked position)
  operands : ∀ place, (IndexedProfiles selected inputs place).ProvidesInputs

noncomputable def IndexedConfiguration.toConfiguration
    (source : IndexedConfiguration current initial rootRead) :
    Configuration current initial rootRead :=
  ⟨source.selected, IndexedProfiles source.selected source.inputs, source.domains, source.methods, source.operands⟩

theorem IndexedConfiguration.catalog_exact
    (source : IndexedConfiguration current initial rootRead)
    (place : {address : Address root // source.selected address})
    (checked : (source.toConfiguration.profiles place).Checked) :
    ∃ indexed ∈ (source.inputs place).indices checked.reading,
      checked.result.candidate = indexed.candidate ∧
        checked.reading.motive.code = code indexed.chosen indexed.index := by
  have present := (SignatureInferredResultSorts.output_exact environment.localCompiler.identity checked.reading.motive.code
    sortEq _ checked.resultRead).1
  obtain ⟨indexed, listed, same⟩ := List.mem_map.mp present
  exact ⟨indexed, listed, same.symm,
    (environment.localCompiler.identity.sound checked.result.converts).trans
      (congrArg (fun item => item.code) same.symm)⟩

end Configure

section Driver

variable {written : List (SignatureLargeFormations.Raw Term)} {root : Term}
  (initial : SignatureComputationScopes.State.{m} Value) (address : DeclarationAddress written root)

set_option hygiene false in
local notation "RootAt" => LocatedRoot current (environment := environment) (external := external)
  (full := full) (supplier := supplier) initial address

variable (source : ∀ found : RootAt, IndexedConfiguration current found.active found.lexical)

set_option hygiene false in
local notation "Configured" => (fun found => (source found).toConfiguration)

variable (rest : ∀ (found : RootAt)
    (prepared : Prepared current found.active found.lexical (Configured found))
    (accepted : (prepared.request).Accepted), Program.{m,m} (current.advance accepted))

/-- Start the existing end-to-end checker without accepting any
    caller-supplied catalog of result codes or projection maps. -/
noncomputable def runDeclaration :
    Option (DeclarationRun current initial address Configured rest) :=
  SignatureGeneratedDeclarationProgram.runDeclaration current initial address Configured rest

theorem declaration_replay (actual : DeclarationRun current initial address Configured rest) :
    runDeclaration current initial address source rest = some actual :=
  SignatureGeneratedDeclarationProgram.declaration_replay current initial address Configured rest actual

/-- Every selected computation in a successful declaration run has the
    actual motive code generated for its selected indexed native fibre. -/
theorem selected_result
    (actual : DeclarationRun current initial address Configured rest)
    (place : {address : Address root // (source actual.root).selected address}) :
    let checked := actual.result.prepared.profiles place
    ∃ indexed ∈ ((source actual.root).inputs place).indices checked.reading,
      checked.result.candidate = indexed.candidate ∧
        checked.reading.motive.code = code indexed.chosen indexed.index :=
  IndexedConfiguration.catalog_exact current actual.root.active actual.root.lexical
    (source actual.root) place (actual.result.prepared.profiles place)

/-- A successful invocation returns the checked terminal state of the
    same native adaptive compiler and its full model. -/
theorem successful_terminal
    (success : (runDeclaration current initial address source rest).isSome) :
    let actual := (runDeclaration current initial address source rest).get success
    let terminal := actual.result.checked.terminal
    terminal.stage.Full terminal.rows ∧
      PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.check
        terminal.stage.body C sorts sortEq = some terminal.stage.compiled :=
  SignatureGeneratedDeclarationProgram.terminal_compiled current initial address Configured rest
    ((runDeclaration current initial address source rest).get success)

end Driver

end NatCubical.Glue.Sections.SignatureDependentResultRealizationDriver
