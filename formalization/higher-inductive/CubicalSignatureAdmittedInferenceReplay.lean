import CubicalSignatureAdmittedFormationReplay
import CubicalSignatureAdmittedLocatorReplay
import CubicalSignatureRecheckedInference
import CubicalSignatureFormedNativeCallReplay

namespace NatCubical.Glue.Sections.SignatureAdmittedInferenceReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureGeneratedComputations (Occurrence Position)
open SignatureGeneratedDeclarationProgram (DeclarationAddress followDeclarations)
open SignatureLexicalTypeClosure (Value)
open SignatureReplayAdmission (MapCondition ReachedScope)
open SignatureAdmittedFormationReplay (DeclarationReplay followDeclarations_reindex)
open SignatureAdmittedLocatorReplay (EdgeReplay follow_reindex)
open SignatureAdmittedLexicalReplay (PrimitiveRules BasedRecursion CoreReplay Replay RecheckAt elaborate_replay_of_children)
open SignatureLexicalRecheckAssembly (CoreRelation)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationScope (locate locateComputation)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay Inferred Profiles inferAt inferAt_replay inferAll inferAll_replay)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureRecheckedInference (LocatedChart SiteChart RequestOnChart RequestQueriesAt)

universe m u

noncomputable section

section Occurrences

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (cores : CoreRelation.{u}) (condition : MapCondition.{u})

/-- Read the actual native occurrence by applying its rule to the
scoped replies of its original proper child terms. -/
theorem recheckAt_of_children
    (laws : PrimitiveRules registry environment external supplier output values cores condition)
    (based : BasedRecursion registry environment external full supplier output values cores condition)
    (occurrence : Occurrence registry) :
    RecheckAt registry environment external full supplier output values condition occurrence := by
  let replay (source : SignatureCompleteTerms.Raw registry) :
      CoreReplay registry environment external full supplier output values cores condition source :=
    Replay.toCoreReplay registry environment external full supplier output values cores condition
      (elaborate_replay_of_children registry environment external full supplier output values cores condition laws based source) laws.core
  cases occurrence with
  | j point motive method endpoint proof =>
    intro old next scope selected
    exact based.eliminate point motive method endpoint proof
      (replay point) (replay motive) (replay method) (replay endpoint) (replay proof) scope selected
  | jBeta point motive method =>
    intro old next scope selected
    exact based.compute point motive method (replay point) (replay motive) (replay method) scope selected

end Occurrences

section Inference

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (values : ValueRelation.{u}) (cores : CoreRelation.{u}) (condition : MapCondition.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Place" state:arg index:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations index
set_option hygiene false in
local notation "Host" => fullHostWithOutput registry environment external full supplier output
set_option hygiene false in
local notation "Locate" => locate registry environment external full supplier output
set_option hygiene false in
local notation "LocateComputation" => locateComputation registry environment external full supplier output
set_option hygiene false in
local notation "AtChart" prior:arg shifted:arg =>
  LocatedChart current environment external full supplier output values old next locations prior shifted

variable (declarations : DeclarationReplay Host Host values condition)
  (edges : EdgeReplay registry environment external full supplier output values condition)
  (laws : PrimitiveRules registry environment external supplier output values cores condition)
  (based : BasedRecursion registry environment external full supplier output values cores condition)
  (initial : ReachedScope values condition old next)

include declarations edges initial in
private theorem locate_scope_rechecked {root node : SignatureCompleteTerms.Raw registry}
    (address : DeclarationAddress written root) (position : Position root node)
    {entered : State.{u} Value} (found : Locate old address position = some entered) :
    ∃ shifted, Locate next address position = some shifted ∧ Nonempty (ReachedScope values condition entered shifted) := by
  obtain ⟨first, follows, termRead⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨target, targetDeclaration, ⟨prefixScope⟩⟩ :=
    followDeclarations_reindex Host Host values condition declarations address initial follows
  obtain ⟨shifted, targetTerm, reached⟩ :=
    follow_reindex registry environment external full supplier output values condition edges prefixScope position termRead
  exact ⟨shifted, Option.bind_eq_some_iff.mpr ⟨target, targetDeclaration, targetTerm⟩, reached⟩

variable {index : Index}

include declarations edges laws based initial in
set_option maxHeartbeats 700000 in
/-- Re-run the actual public location along the admitted declaration
and term paths, then keep its original native recheck chart. -/
theorem locateAt_rechecked (original : Place old index) :
    ∃ shifted : Place next index, locateAt current next locations index = some shifted ∧
      ∃ chart : AtChart original shifted, condition chart.scope.change := by
  have originalRead := original.property
  change LocateComputation old (locations index).declaration (locations index).position = some original.val at originalRead
  obtain ⟨reached, found, read⟩ := Option.bind_eq_some_iff.mp originalRead
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp read
  have scopeAt : Locate old (locations index).declaration (locations index).position = some original.val.1 :=
    found.trans (congrArg some (congrArg Sigma.fst same))
  obtain ⟨active, followed, ⟨scope⟩⟩ := locate_scope_rechecked current environment external full supplier output
    values condition old next declarations edges initial (locations index).declaration (locations index).position scopeAt
  obtain ⟨rechecked, lexical⟩ := recheckAt_of_children registry environment external full supplier output values cores condition
    laws based (locations index).source scope original.val.2
  have actual : LocateComputation next (locations index).declaration (locations index).position =
      some ⟨active, rechecked.reading⟩ :=
    Option.bind_eq_some_iff.mpr ⟨active, followed, Option.map_eq_some_iff.mpr ⟨rechecked.reading, rechecked.replays, rfl⟩⟩
  let shifted : Place next index := ⟨⟨active, rechecked.reading⟩, actual⟩
  exact ⟨shifted, locateAt_replay current next locations shifted,
    ⟨scope.scope, lexical, rechecked.comparison⟩, scope.allowed⟩

variable (oldRequests : ∀ position (located : Place old position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Place next position), Request sorts current.carrier VarLabel located.val.1 located.val.2)

set_option hygiene false in
local notation "Original" position:arg => Inferred current old locations oldRequests position
set_option hygiene false in
local notation "Shifted" position:arg => Inferred current next locations nextRequests position
set_option hygiene false in
local notation "SiteAt" original:arg shifted:arg =>
  SiteReplay current environment external full supplier output values old next locations oldRequests nextRequests original shifted
set_option hygiene false in
local notation "SiteChartAt" original:arg shifted:arg =>
  SiteChart current environment external full supplier output values old next locations oldRequests nextRequests original shifted

def RequestOnAdmittedChart : Prop :=
  ∀ (position : Index) (original : Original position) (shifted : Place next position)
    (chart : AtChart original.1 shifted), condition chart.scope.change →
    Nonempty (Request.Pullback (oldRequests position original.1) (nextRequests position shifted)
      original.2 chart.scope.change chart.native.binderMap)

/-- Ask for the actual parameter and sort tests only at reached
charts that satisfy the selected admission condition. -/
def RequestQueries : Prop :=
  ∀ (position : Index) (original : Original position) (shifted : Place next position)
    (chart : AtChart original.1 shifted), condition chart.scope.change →
    Nonempty (RequestQueriesAt current environment external full supplier output values
      old next locations oldRequests nextRequests position original shifted chart)

theorem requests_of_queries
    (queries : RequestQueries current environment external full supplier output values condition old next locations oldRequests nextRequests) :
    RequestOnAdmittedChart current environment external full supplier output values condition old next locations oldRequests nextRequests := by
  intro position original shifted chart admitted
  obtain ⟨fields⟩ := queries position original shifted chart admitted
  exact ⟨⟨fields.labels, chart.scope.locals.length_eq, fields.trace, chart.native.motive_codes,
    fields.catalogue, fields.conversions, fields.grade, fields.sample⟩⟩

theorem requests_of_unrestricted
    (requests : RequestOnChart current environment external full supplier output values old next locations oldRequests nextRequests) :
    RequestOnAdmittedChart current environment external full supplier output values condition old next locations oldRequests nextRequests :=
  fun position original shifted chart _ => requests position original shifted chart

variable (requests : RequestOnAdmittedChart current environment external full supplier output values condition
  old next locations oldRequests nextRequests)

include declarations edges laws based initial requests in
set_option maxHeartbeats 700000 in
theorem inferAt_rechecked (original : Original index) :
    ∃ shifted : Shifted index, inferAt current next locations nextRequests index = some shifted ∧
      ∃ chart : SiteChartAt original shifted, condition chart.site.scope.change := by
  obtain ⟨found, _, chart, admitted⟩ := locateAt_rechecked current environment external full supplier output
    values cores condition old next locations declarations edges laws based initial original.1
  obtain ⟨data⟩ := requests index original found chart admitted
  let shifted : Shifted index := ⟨found, data.checked⟩
  let exactSite : SiteAt original shifted := ⟨chart.scope, chart.lexical, chart.native.binderMap, data, rfl⟩
  exact ⟨shifted, inferAt_replay current next locations nextRequests shifted, ⟨exactSite, chart.native, rfl⟩, admitted⟩

include declarations edges laws based initial requests in
set_option maxHeartbeats 700000 in
/-- Compare every site in the original inferred family with the
literal output of the target inference and retain its admission. -/
theorem inferAll_rechecked (original : Profiles current old locations oldRequests) :
    ∃ shifted : Profiles current next locations nextRequests, inferAll current next locations nextRequests = some shifted ∧
      ∀ position, ∃ chart : SiteChartAt (original position) (shifted position), condition chart.site.scope.change := by
  have moves (position : Index) := inferAt_rechecked current environment external full supplier output
    values cores condition old next locations declarations edges laws based initial oldRequests nextRequests requests (original position)
  let shifted (position : Index) := Classical.choose (moves position)
  exact ⟨shifted, inferAll_replay current next locations nextRequests shifted
    (fun position => (Classical.choose_spec (moves position)).1), fun position => (Classical.choose_spec (moves position)).2⟩

end Inference

section Samples

open SignatureIdentityCompiler (Context)
open SignatureConstructorObservation (Configuration)
open SignatureFormedNativeCallReplay (SamplesAlong)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {Y : Diagram.{m,m,m} J}
  (config : Configuration signature Y) {Γ Δ : Context.{m}} (change : Map Δ Γ)

/-- At a common sort the actual two selected request parameters agree
after transporting the target sample to the checked source grade. -/
theorem selected_sample_along (samples : SamplesAlong config change) (sort : J.Obj)
    (prior : (d : Nat) × Γ.At d) (shifted : (d : Nat) × Δ.At d)
    (grade : shifted.1 = prior.1)
    (sourceRead : config.point Γ sort prior.1 = some prior.2)
    (targetRead : config.point Δ sort shifted.1 = some shifted.2) :
    change.apply (grade ▸ shifted.2) = prior.2 := by
  rcases prior with ⟨oldDegree, oldPoint⟩
  rcases shifted with ⟨nextDegree, nextPoint⟩
  dsimp only at grade sourceRead targetRead
  subst nextDegree
  obtain ⟨moved, selected, named⟩ := samples sort oldDegree sourceRead
  exact (Option.some.inj (selected.symm.trans targetRead)) ▸ named

end Samples

end
end NatCubical.Glue.Sections.SignatureAdmittedInferenceReplay
