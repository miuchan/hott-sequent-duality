import CubicalSignatureGeneratedDeclarationProgramScope
import CubicalSignatureDynamicComputationCompilation

namespace NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureInferredComputationSemantics (generatedSites)
open SignatureInferredComputationAssembly (BetaSites generatedPair inferredNames companionRuntime)
open SignatureAppendedDomainAssembly (DomainPlan)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "TypeReader" => SignatureCompleteSignature.fullHost registry environment external full supplier

/-- Each chosen term of a checked declaration can seed the native
    computation reader in the actual current model. -/
theorem locateNativeRoot {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
    {term : SignatureCompleteTerms.Raw registry} (address : DeclarationAddress written term)
    (initial : SignatureComputationScopes.State.{u} Value)
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
    (accepted : SignatureCompleteSignature.elaborate TypeReader initial.context initial.locals written = some telescope) :
    ∃ active, followDeclarations TypeReader initial address = some active ∧
      SignatureComputationScopes.Reads registry environment external full supplier Adapter active term := by
  obtain ⟨active, followed, ⟨found⟩⟩ := locate_checked TypeReader address initial accepted
  exact ⟨active, followed, found.value, found.read⟩

variable {root : SignatureCompleteTerms.Raw registry}
  (initial : SignatureComputationScopes.State.{u} Value)
  (rootRead : SignatureComputationScopes.Reads registry environment external full supplier Adapter initial root)
  (selected : Address root → Prop)

set_option hygiene false in
local notation "Places" => {address : Address root // selected address}
set_option hygiene false in
local notation "AtScope" => fun (address : Places) => pathState initial rootRead address.val

variable (request : ∀ address : Places,
  SignatureInferredComputationSemantics.Request (external := external) (full := full) supplier sorts
    current.carrier VarLabel (AtScope address) address.val.1)
  (checked : ∀ address : Places, (request address).Checked)

/-- The pointwise independently checked readings are exactly the result
    of running the original scoped profile inference. -/
theorem profiles_replay :
    SignatureInferredComputationSemantics.inferSites initial rootRead selected request = some checked := by
  classical
  unfold SignatureInferredComputationSemantics.inferSites
  let ready := fun address => Option.isSome_of_eq_some ((request address).infer_replay (checked address))
  rw [dite_eq_left ready]
  exact congrArg some (funext fun address => Option.get_of_eq_some _ ((request address).infer_replay (checked address)))

set_option hygiene false in
local notation "Sites" => generatedSites initial rootRead selected request checked
set_option hygiene false in
local notation "Expanded" => withCompanions Sites
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "JoinedTable" => SignatureAppendedDomainAssembly.JoinedTable (Token := Token) current.stage Expanded
set_option hygiene false in
local notation "Joined" => SignatureAppendedDomainAssembly.JoinedHeader (Token := Token) current.stage Expanded
set_option hygiene false in
local notation "NamesByTrace" => inferredNames (Token := Token) initial rootRead selected request checked
set_option hygiene false in
local notation "Pairs" => generatedPair Sites

variable (reifies : ∀ address : Places, SignatureInferredDomainGuards.Reifies JoinedTable (AtScope address).context)

/-- Package the original trace with a successfully reified domain plan.
    Slot declarations and names come from inference, not a new table. -/
noncomputable def declaredPlans (plans : ∀ address, SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace)
    (address : Places) : DomainPlan (sorts := sorts) JoinedTable (Sites address).context (Sites address).parameters :=
  ⟨(request address).labels, (request address).classes, (request address).retain, (AtScope address).locals,
    SignatureInferredParameters.order (AtScope address), (checked address).trace, rfl, reifies address, plans address⟩

/-- Run the domain reifier on every retained slot of the inferred family. -/
noncomputable def inferPlans : Option (∀ address,
    SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace) := by
  classical
  exact if ready : ∀ address, (SignatureInferredDomainGuards.infer (reifies address) (checked address).trace).isSome then
    some (fun address => (SignatureInferredDomainGuards.infer (reifies address) (checked address).trace).get (ready address))
  else none

theorem inferPlans_replay (plans : ∀ address, SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace) :
    inferPlans current initial rootRead selected request checked reifies = some plans := by
  classical
  unfold inferPlans
  have exactAt := fun (address : Places) => SignatureInferredDomainGuards.infer_replay (reifies address) (plans address)
  let ready := fun address => Option.isSome_of_eq_some (exactAt address)
  rw [dite_eq_left ready]
  exact congrArg some (funext fun address => Option.get_of_eq_some _ (exactAt address))

theorem inferPlans_iff : (inferPlans current initial rootRead selected request checked reifies).isSome ↔
    ∀ address, Nonempty (SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace) := by
  constructor
  · intro found address
    exact ⟨(inferPlans current initial rootRead selected request checked reifies).get found address⟩
  · intro witnesses
    exact Option.isSome_of_eq_some (inferPlans_replay current initial rootRead selected request checked reifies
      (fun address => Classical.choice (witnesses address)))

variable (plans : ∀ address, SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace)

set_option hygiene false in
local notation "Plans" => declaredPlans current initial rootRead selected request checked reifies plans
set_option hygiene false in
local notation "ExpandedPlans" => SignatureAppendedDomainAssembly.companionPlans current.stage Sites Plans

/-- The true face retains a checked symbolic reading of an embedding
    of the actual original method, in the joined header's scope. -/
structure UpperMethod (position : BetaSites Sites) where
  registry : HeadResolution.Registry (Joined).interleaved
  heads : SignatureLexicalBoundaryLowering.HeadNames (Joined) registry
  extra : SignatureIntrinsicBoundaries.Extension (Joined)
    (SignatureAppendedComputationGuards.variables current.stage Expanded (Pairs position) (NamesByTrace position)) registry
  locals : List (Option (SignatureIntrinsicBoundaries.Local (Joined)
    (SignatureAppendedComputationGuards.variables current.stage Expanded (Pairs position) (NamesByTrace position))))
  source : SignatureCompleteTerms.Raw registry
  embeds : SignatureGeneratedComputationGuards.Embeds (Pairs position).method source
  checked : SignatureIntrinsicBoundaries.Checked (Joined)
    (SignatureAppendedComputationGuards.variables current.stage Expanded (Pairs position) (NamesByTrace position))
    registry heads extra locals source (Pairs position).sort (Pairs position).degree

variable (methods : ∀ position : BetaSites Sites, UpperMethod current initial rootRead selected request checked position)

noncomputable def methodBodies (position : BetaSites Sites) := (methods position).checked.body

set_option hygiene false in
local notation "Bodies" => methodBodies current initial rootRead selected request checked methods
set_option hygiene false in
local notation "RawDomains" => SignatureAppendedDomainAssembly.rawDomains current.stage Expanded ExpandedPlans

variable (planRead : ∀ tag, (((ExpandedPlans) tag).named (Joined)).Checked)

/-- The exact named argument checker for all expanded declarations also
    includes both copies of each inferred beta plan. -/
theorem planScopes_replay :
    SignatureAppendedDomainAssembly.checkPlans current.stage Expanded ExpandedPlans = some planRead :=
  SignatureAppendedDomainAssembly.checkPlans_replay current.stage Expanded ExpandedPlans planRead

set_option hygiene false in
local notation "DomainsRead" => SignatureAppendedComputationAssembly.domainsRead current.stage Sites Plans planRead NamesByTrace Bodies
set_option hygiene false in
local notation "Read" => SignatureAppendedComputationGuards.read current.stage Expanded Pairs NamesByTrace Bodies RawDomains DomainsRead
set_option hygiene false in
local notation "Additions" => SignatureAppendedComputationAssembly.additions current.stage Sites Plans NamesByTrace Bodies
set_option hygiene false in
local notation "Scope" => (AdaptiveSequential.scopedAppend current.stage (Fresh) Additions Read).scope

variable (provided : ∀ address, (request address).ProvidesInputs)

noncomputable abbrev nativeRuntime :=
  SignatureInferredComputationSemantics.chartRuntime initial rootRead selected request checked provided

noncomputable def expandedRuntime := companionRuntime
  (nativeRuntime current initial rootRead selected request checked provided) (fun address => (checked address).reading)

noncomputable def signedRequest : SignatureSequentialComputationSource.Request.{m,u} current.stage current.carrier :=
  current.nativeRequest (expandedRuntime current initial rootRead selected request checked provided) Additions

variable (reflexive : ∀ position (code : Map (Sites position).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)
  (prefixes : ∀ op : (Fresh).signature.Operation,
    AdaptiveGuards.PrefixReads (C := C) (Scope).domains ((DomainsRead) op).checked.context)
  (upper : ∀ position, (Bodies position).code.Licensed (Scope).domains C
    (AdaptiveGuards.Writer ((Scope).domains.context (Allocated.appendedOp Expanded current.stage.compiled.headers ((Pairs) position).beta))))

/-- Construct the actual local admission and all lexical readings from
    separately checked domains and methods, including derived companions. -/
noncomputable def accepted : (signedRequest current initial rootRead selected request checked reifies plans methods provided).Accepted where
  evidence := SignatureAppendedComputationAssembly.admitted current.stage Sites Plans planRead NamesByTrace Bodies prefixes upper
  readings := withCompanionReadings Sites (nativeRuntime current initial rootRead selected request checked provided).locals
    (fun address => (checked address).reading) reflexive (fun _ _ => rfl)

theorem signed_replay :
    (signedRequest current initial rootRead selected request checked reifies plans methods provided).check =
    some (accepted current initial rootRead selected request checked reifies plans methods planRead provided reflexive prefixes upper) :=
  SignatureSequentialComputationSource.Request.check_replay _ _

end NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram
