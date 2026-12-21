import CubicalSignatureNativeRequestSources
import CubicalSignatureNativeRequestReindex
import CubicalSignatureNativeParameterReindex
import CubicalSignatureNativeResultReindex

namespace NatCubical.Glue.Sections.SignatureNativeRequestSourceReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureReplayAdmission (MapCondition)
open SignatureConstructorObservation (Configuration)
open SignatureFormedNativeCallReplay (SamplesAlong)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)
open SignatureNativeParameterClassifier (Policy)
open SignatureNativeParameterReindex (traceReplay)
open SignatureNativeResultCatalogue (Alternatives catalog)
open SignatureNativeResultReindex (reindexAlternatives catalog_reindex ConversionAt candidateConversions)
open SignatureMemberChartDescent (DegreewiseSurjective)
open SignatureNativeRequestSources (SitePolicy packet reader reader_replay)
open SignatureNativeRequestReindex (Queries)
open SignatureRecheckedInference (LocatedChart)

universe m

noncomputable section

/-- The information attached to a written address is unchanged when its scope is rechecked. -/
structure Written (J : SortCategory.{m,m}) (SortLabel VarLabel Index : Type m) where
  grade : Index → J.Obj × Nat
  operands : Index → Policy SortLabel VarLabel
  result : Index → SortLabel

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{m}) (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (condition : MapCondition.{m})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{m} Value) (locations : Index → Location current (registry := registry) written)
  (config : Configuration current.stage.compiled.headers.interleaved current.carrier)
  (labels : SignatureInferredParameters.Labels VarLabel) (spelling : Written J SortLabel VarLabel Index)

set_option hygiene false in
local notation "Place" state:arg position:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations position

abbrev Realizations (state : State.{m} Value) := ∀ position (found : Place state position),
  Alternatives sorts current.carrier found.val.2.binder.scope (spelling.result position)

def policy {state : State.{m} Value} (families : Realizations current environment external full supplier output locations spelling state) :
    SitePolicy (environment := environment) (external := external) (full := full)
      (supplier := supplier) (output := output) current state locations :=
  ⟨spelling.grade, spelling.operands, spelling.result, families⟩

set_option hygiene false in
local notation "Families" state:arg => Realizations current environment external full supplier output locations spelling state

variable (oldFamilies : Families old) (nextFamilies : Families next)

set_option hygiene false in
local notation "OldPolicy" => policy current environment external full supplier output locations spelling oldFamilies
set_option hygiene false in
local notation "NextPolicy" => policy current environment external full supplier output locations spelling nextFamilies
set_option hygiene false in
local notation "OldReader" => reader current old locations (OldPolicy) config labels
set_option hygiene false in
local notation "NextReader" => reader current next locations (NextPolicy) config labels
set_option hygiene false in
local notation "ChartAt" prior:arg target:arg => LocatedChart current environment external full supplier output ValueChart
  old next locations prior target

variable {position : Index} {prior : Place old position} {target : Place next position}
  (chart : ChartAt prior target)

set_option hygiene false in
local notation "PriorCatalogue" => catalog sorts current.carrier prior.val.2.binder.scope
  (spelling.result position) (oldFamilies position prior)

/-- The remaining local comparisons refer to the actual reached scope and motive. In particular, the
    target uses the same list of result realizations reindexed along the native motive map. -/
structure LocalChecks : Prop where
  samples : SamplesAlong config chart.scope.change
  operands : OperandObservationReplay (environment := environment) chart.scope
  realizations : nextFamilies position target = reindexAlternatives sorts current.carrier (spelling.result position)
    (oldFamilies position prior) chart.native.binderMap
  conversions : ConversionAt sorts current.carrier (spelling.result position) (oldFamilies position prior)
    chart.native.binderMap environment.localCompiler.identity prior.val.2.motive.code

/-- A degreewise surjective motive map reflects the equality of native codes, so the only
    remaining conversion assumptions are the host's reflexive reads of the two actual motives. -/
theorem LocalChecks.of_surjective
    (samples : SamplesAlong config chart.scope.change)
    (operands : OperandObservationReplay (environment := environment) chart.scope)
    (realizations : nextFamilies position target = reindexAlternatives sorts current.carrier (spelling.result position)
      (oldFamilies position prior) chart.native.binderMap)
    (onto : DegreewiseSurjective chart.native.binderMap)
    (reflexive : ∀ {Γ : SignatureIdentityCompiler.Context.{m}} (code : Map Γ russellUniverse.{m}),
      environment.localCompiler.identity.converts code code) :
    LocalChecks current environment external full supplier output old next locations config spelling oldFamilies nextFamilies chart :=
  ⟨samples, operands, realizations, ConversionAt.of_surjective sorts current.carrier (spelling.result position)
    (oldFamilies position prior) chart.native.binderMap environment.localCompiler.identity prior.val.2.motive.code
    onto (reflexive _) (reflexive _)⟩

set_option maxHeartbeats 1400000 in
/-- Derive a target packet and its exact inference comparison from the native local tests.
    The request is neither supplied for every location nor assumed to have inferred a target profile. -/
theorem queries_of_local_checks
    (checks : ∀ (position : Index) (prior : Place old position) (target : Place next position)
      (chart : ChartAt prior target), condition chart.scope.change →
        LocalChecks current environment external full supplier output old next locations config spelling
          oldFamilies nextFamilies chart) :
    Queries current environment external full supplier output ValueChart condition old next locations (OldReader) (NextReader) := by
  intro position found target chart admitted
  obtain ⟨prior, selected, choice, checked⟩ := found
  obtain ⟨sample, _, same⟩ := Option.map_eq_some_iff.mp choice
  subst selected
  let laws := checks position prior target chart admitted
  obtain ⟨shifted, _, aligned⟩ := sample.recheck chart.scope.change laws.samples
  refine ⟨⟨packet current next locations (NextPolicy) config labels position target shifted,
    reader_replay current next locations (NextPolicy) config labels position target shifted,
    ⟨rfl, chart.scope.locals.length_eq,
      traceReplay environment sorts (spelling.operands position) labels chart.scope laws.operands checked.trace,
      chart.native.motive_codes, ?_, candidateConversions sorts current.carrier (spelling.result position)
        (oldFamilies position prior) chart.native.binderMap environment.localCompiler.identity prior.val.2.motive.code
        laws.conversions, rfl, aligned⟩⟩⟩
  change catalog sorts current.carrier target.val.2.binder.scope (spelling.result position)
    (nextFamilies position target) = (PriorCatalogue).map (fun entry => entry.reindex chart.native.binderMap)
  rw [laws.realizations]
  exact catalog_reindex sorts current.carrier (spelling.result position) (oldFamilies position prior) chart.native.binderMap

end
end NatCubical.Glue.Sections.SignatureNativeRequestSourceReindex
