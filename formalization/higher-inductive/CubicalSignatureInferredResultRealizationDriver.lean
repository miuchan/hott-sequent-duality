import CubicalSignatureGeneratedDeclarationProgramDriver
import CubicalSignatureInferredResultRealization

namespace NatCubical.Glue.Sections.SignatureInferredResultRealizationDriver

open SignatureGeneratedDeclarationProgram
open SignatureInferredResultRealization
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

/-- The remaining information about each written computation site.
    Result codes and their interpretation are deliberately derived
    from the chosen compositions of the current carriers. -/
structure InputProfile (J : SortCategory.{m,m}) (SortLabel VarLabel : Type m) (Γ : Context.{m}) where
  parameter : (d : Nat) × Γ.At d
  labels : SignatureInferredParameters.Labels VarLabel
  classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ
  retain : Nat → Synthesized Γ → Bool

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{m}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  (operations : Operations current.carrier) (declaredNames : List SortLabel)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Term" => SignatureCompleteTerms.Raw registry

section Configure

variable {root : Term} (initial : SignatureComputationScopes.State.{m} Value)
  (rootRead : SignatureComputationScopes.Reads registry environment external full supplier Adapter initial root)

/-- Recover the checked source scope first, then use the same declared
    carrier interpretations regardless of the site's depth. -/
noncomputable def profiles (selected : Address root → Prop)
    (inputs : ∀ place : {address : Address root // selected address},
      InputProfile J SortLabel VarLabel (pathState initial rootRead place.val).context) :
    ∀ place : {address : Address root // selected address},
    SignatureInferredComputationSemantics.Request (external := external) (full := full) supplier sorts
      current.carrier VarLabel (pathState initial rootRead place.val) place.val.1 :=
  fun place =>
    let source := inputs place
    computationRequest sorts operations declaredNames source.parameter source.labels source.classes source.retain sortEq

set_option hygiene false in
local notation "NativeProfiles" => profiles current operations declaredNames initial rootRead

/-- The native driver shares the ordinary declaration driver. It asks
    for input profiles, dependent field reifiers, upper-method readings
    and actual operands, and builds the result catalog itself. -/
structure NativeConfiguration where
  selected : Address root → Prop
  inputs : ∀ place : {address : Address root // selected address},
    InputProfile J SortLabel VarLabel (pathState initial rootRead place.val).context
  domains : ∀ checked : ∀ place, (NativeProfiles selected inputs place).Checked,
    ∀ place : {address : Address root // selected address}, SignatureInferredDomainGuards.Reifies (J := J)
      (SignatureAppendedDomainAssembly.JoinedTable (Token := Token) current.stage
        (withCompanions (generatedSites initial rootRead selected (NativeProfiles selected inputs) checked)))
      (pathState initial rootRead place.val).context
  methods : ∀ checked : ∀ place, (NativeProfiles selected inputs place).Checked,
    Option (∀ position : BetaSites (generatedSites initial rootRead selected (NativeProfiles selected inputs) checked),
      UpperMethod current initial rootRead selected (NativeProfiles selected inputs) checked position)
  operands : ∀ place, (NativeProfiles selected inputs place).ProvidesInputs

noncomputable def NativeConfiguration.toConfiguration
    (source : NativeConfiguration current operations declaredNames initial rootRead) :
    Configuration current initial rootRead :=
  ⟨source.selected, NativeProfiles source.selected source.inputs, source.domains, source.methods, source.operands⟩

theorem NativeConfiguration.catalog_exact
    (source : NativeConfiguration current operations declaredNames initial rootRead)
    (place : {address : Address root // source.selected address})
    (checked : ((source.toConfiguration).profiles place).Checked) :
    ∃ token ∈ declaredNames, ∃ entry : sorts.Reference token,
      checked.result.candidate = candidate operations checked.reading.binder.scope entry ∧
        checked.reading.motive.code = code (operations entry.val) checked.reading.binder.scope :=
  reading_code_exact sorts operations declaredNames checked.reading sortEq checked.resultRead

end Configure

section Driver

variable {written : List (SignatureLargeFormations.Raw Term)} {root : Term}
  (initial : SignatureComputationScopes.State.{m} Value) (address : DeclarationAddress written root)

set_option hygiene false in
local notation "RootAt" => LocatedRoot current (environment := environment) (external := external)
  (full := full) (supplier := supplier) initial address

variable (source : ∀ found : RootAt, NativeConfiguration current operations declaredNames found.active found.lexical)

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
    runDeclaration current operations declaredNames initial address source rest = some actual :=
  SignatureGeneratedDeclarationProgram.declaration_replay current initial address Configured rest actual

/-- Every selected computation in a successful declaration run has the
    actual motive code generated for its selected native carrier. -/
theorem selected_result
    (actual : DeclarationRun current initial address Configured rest)
    (place : {address : Address root // (source actual.root).selected address}) :
    let checked := actual.result.prepared.profiles place
    ∃ token ∈ declaredNames, ∃ entry : sorts.Reference token,
      checked.result.candidate = candidate operations checked.reading.binder.scope entry ∧
        checked.reading.motive.code = code (operations entry.val) checked.reading.binder.scope :=
  NativeConfiguration.catalog_exact current operations declaredNames actual.root.active actual.root.lexical
    (source actual.root) place (actual.result.prepared.profiles place)

end Driver

end NatCubical.Glue.Sections.SignatureInferredResultRealizationDriver
