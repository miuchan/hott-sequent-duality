import CubicalSignatureAdmittedLexicalReplay
import CubicalSignatureFormedFiniteCallReplay
import CubicalSignatureFormedSmallExternalApplyReplay
import CubicalSignatureStrictExternalFormationReplay
import CubicalSignatureMovingPositiveApplicationReplay
import CubicalSignatureFormedIdentityReplay
import CubicalSignatureOutputOperandTupleReindex

namespace NatCubical.Glue.Sections.SignatureAdmittedNativeRules

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureConstructorObservation (Configuration environment)
open SignatureUnifiedSurface (LocalCompiler)
open SignatureFiniteIndexedResults (Layouts ResultArrow withFiniteResults)
open SignatureRecursiveIndexedResults (indexedOrOrdinary)
open SignatureCompleteTerms (Supplier)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Binder Context)
open SignatureBasedSourceReindex (binderOf pointed forgetMap)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureFormedValueReplay (ValueChart CoreChart coreReads respectsWeakening)
open SignatureAdmittedLexicalReplay (PrimitiveRules ExternalFormationReplay)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureMovingExternalApplicationReplay (ArgumentReplay)
open SignatureFormedSmallExternalApplyReplay (ProductReplay TokenReplay nativeSmallApply_replay)
open SignatureFormedNativeCallReplay (SamplesAlong ResultParametersAlong configured_catalogue_call_at configured_operands_at)
open SignatureFormedFiniteCallReplay (constructor_replay_of_shared_configuration_at)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)

universe m u

noncomputable section

/-- Compatibility of the represented host's selected samples and
result parameters at one context map. -/
def Configured {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {Y : Diagram.{m,m,m} J}
    (config : Configuration signature Y) : MapCondition.{m} :=
  fun change => SamplesAlong config change ∧ ResultParametersAlong config change

section Samples

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {Y : Diagram.{m,m,m} J}
  (config : Configuration signature Y)
  {Γ Δ : Context.{m}} (change : Map Δ Γ)

/-- If the selected source sample projects to the earlier sample,
the target domain can use the actual cartesian lift of this point. -/
theorem Configured.of_selected_lifts {A B : Context.{m}} {old : Map A Γ} {next : Map B Δ}
    (over : FamilyMap next old change) (lift : over.Lift) (outer : Configured config change)
    (selected : ∀ sort degree {source : A.At degree}, config.point A sort degree = some source →
      config.point Γ sort degree = some (old.apply source) ∧
        ∀ (target : Δ.At degree), config.point Δ sort degree = some target →
          ∀ exactName : old.apply source = change.apply target,
            config.point B sort degree = some (lift.lift target source exactName))
    (parameters : ResultParametersAlong config over.value) : Configured config over.value := by
  refine ⟨?_, parameters⟩
  intro sort degree source found
  obtain ⟨previous, chooses⟩ := selected sort degree found
  obtain ⟨target, targetRead, aligned⟩ := outer.1 sort degree previous
  exact ⟨lift.lift target source aligned.symm, chooses target targetRead aligned.symm,
    lift.lift_value target source aligned.symm⟩

variable (binder : Binder Γ)

set_option hygiene false in
local notation "NextBinder" => binderOf change binder

/-- The opened host chooses the reflexivity sample over the parent's
selected sample and inherits the parent's result names. -/
structure ReflexiveOpening : Prop where
  oldSamples : ∀ sort degree, config.point binder.scope sort degree =
    (config.point Γ sort degree).map binder.refl.apply
  nextSamples : ∀ sort degree, config.point (NextBinder).scope sort degree =
    (config.point Δ sort degree).map (NextBinder).refl.apply
  oldParameters : ∀ op, config.parameters binder.scope op =
    binder.forget.thenMap (config.parameters Γ op)
  nextParameters : ∀ op, config.parameters (NextBinder).scope op =
    (NextBinder).forget.thenMap (config.parameters Δ op)

theorem Configured.of_reflexive_opening (outer : Configured config change) (opening : ReflexiveOpening config change binder) :
    Configured config (forgetMap change binder).value := by
  constructor
  · intro sort degree sample found
    obtain ⟨original, read, exactSample⟩ :=
      Option.map_eq_some_iff.mp ((opening.oldSamples sort degree).symm.trans found)
    obtain ⟨next, named, moved⟩ := outer.1 sort degree read
    refine ⟨(NextBinder).refl.apply next, ?_, ?_⟩
    · rw [opening.nextSamples sort degree, named]
      rfl
    · exact ((pointed change binder).refl next).trans
        ((congrArg binder.refl.apply moved).trans exactSample)
  · intro op
    rw [opening.nextParameters op, opening.oldParameters op, outer.2 op]
    exact Map.equal_of_apply_eq fun sample =>
      congrArg (config.parameters Γ op).apply ((forgetMap change binder).over sample).symm

end Samples

section External

variable (condition : MapCondition.{u}) (external : SignatureExternalProducts.Host.{u})

/-- The external policy returns the actual canonical domain with
admission of its displayed square. The other queries act at the
selected product head and the original argument token. -/
structure ExternalQueries : Prop where
  domains : ∀ {old next : State.{u} Value} (scope : ReachedScope ValueChart condition old next) {token : Nat}
    {domain : Fibrant.{u+1,u} old.context}, external.domain old.context token = some domain →
      external.domain next.context token = some (domain.reindex scope.change) ∧
        condition (domain.family.reindexFamilyMap scope.change).value
  products : ∀ {old next : State.{u} Value} (scope : ReachedScope ValueChart condition old next),
    ProductReplay external external scope.change
  arguments : ∀ {old next : State.{u} Value} (scope : ReachedScope ValueChart condition old next),
    ArgumentReplay scope.change external external

theorem externalFormation (queries : ExternalQueries condition external) :
    ExternalFormationReplay external ValueChart CoreChart condition := by
  intro old next scope token domain selected
  obtain ⟨target, supported⟩ := queries.domains scope selected
  exact ⟨domain.reindex scope.change, target, domain.family.reindexFamilyMap scope.change,
    ⟨domain.family.reindexLift scope.change⟩, supported,
    fun chart => SignatureStrictExternalFormationReplay.product_replay scope.change domain chart⟩

end External

section Constructors

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (config : Configuration signature Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C)) (registry : HeadResolution.Registry signature)
  (external : SignatureExternalProducts.Host.{m}) (layouts : Layouts domains)
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow Y (signature.lower.head op).sort))

set_option hygiene false in
local notation "Model" => environment rows config compiler full
set_option hygiene false in
local notation "Native" => withFiniteResults registry (Model) full layouts indices
set_option hygiene false in
local notation "Supply" => Supplier.classical (Value := Value) registry (Native)
set_option hygiene false in
local notation "Output" => indexedOrOrdinary (Native) indices full (SignatureCompleteSignature.termAdapter compiler.identity external)
set_option hygiene false in
local notation "Scope" => ReachedScope ValueChart (Configured config)

/-- Both actual constructor callbacks use the local evidence. In the
arbitrary-index case their supplier is the complete native supplier. -/
theorem primitives (converts : ConversionReplay compiler.identity compiler.identity)
    (globals : ∀ {old next : State.{m} Value} (scope : Scope old next) name,
      ReadAgrees (CoreChart scope.change) (compiler.identity.lookup old.context name) (compiler.identity.lookup next.context name))
    (externalQueries : ExternalQueries (Configured config) external) :
    PrimitiveRules registry (Native) external (Supply) (Output) ValueChart CoreChart (Configured config) where
  core := coreReads
  weakening := respectsWeakening
  externalFormation := externalFormation (Configured config) external externalQueries
  global := globals
  finiteCall := by
    intro old next scope head labels count first shifted charts
    exact constructor_replay_of_shared_configuration_at registry full layouts config compiler indices converts
      scope.change scope.allowed.1 scope.allowed.2 head labels first shifted charts
  call := by
    intro old next scope head labels resolved written first shifted charts
    exact configured_catalogue_call_at rows config (Native).localCompiler full registry external indices converts
      scope.scope scope.allowed.1 scope.allowed.2 resolved written first shifted charts
  memberIdentity := by
    intro old next scope first last newFirst newLast lower upper
    exact SignatureFormedIdentityReplay.memberIdentity_replay compiler.identity compiler.identity converts lower upper
  reflexivity := by
    intro old next scope first shifted chart
    exact SignatureFormedIdentityReplay.reflexivity_replay chart
  externalApply := by
    intro old next scope first shifted chart token
    exact nativeSmallApply_replay external external scope.change (externalQueries.products scope)
      (TokenReplay.of_large external external scope.change (externalQueries.arguments scope)) chart token
  positiveApply := by
    intro old next scope first argument shifted nextArgument fn input
    exact SignatureMovingPositiveApplicationReplay.positiveApply_replay compiler.identity compiler.identity converts scope.change fn input
  externalLargeApply := by
    intro old next scope first shifted chart token
    exact SignatureMovingExternalApplicationReplay.externalLargeApply_replay scope.change external external
      (externalQueries.arguments scope) chart token

/-- Installed retained locals use the same native samples as the
constructor checker at the admitted lexical map. -/
theorem input_reads (converts : ConversionReplay compiler.identity compiler.identity)
    {old next : State.{m} Value} (scope : Scope old next) :
    OperandObservationReplay (environment := (Native)) scope.scope := by
  intro sort degree first shifted firstCore nextCore cube values erased nextErased observed
  obtain ⟨actual, read, chart⟩ := coreReads.erase values firstCore erased
  cases Option.some.inj (read.symm.trans nextErased)
  exact configured_operands_at rows config compiler full converts scope.allowed.1 chart observed

end Constructors

end
end NatCubical.Glue.Sections.SignatureAdmittedNativeRules
