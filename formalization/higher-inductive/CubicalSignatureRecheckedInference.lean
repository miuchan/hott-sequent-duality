import CubicalSignatureBasedSourceRecheck
import CubicalSignatureExpandedOutputReplay

namespace NatCubical.Glue.Sections.SignatureRecheckedInference

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation EdgeReplay)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureBasedSourceRecheck (TargetRecheck)
open SignatureOutputValueReindex (ReadingReindex)
open SignatureLocatedSourceReindex (DeclarationReplay locate_reindex)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationScope (locate locateComputation)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located locateAt locateAt_replay Inferred Profiles inferAt inferAt_replay inferAll inferAll_replay)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureExpandedOutputReplay (NativeOutputs)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value) (agrees : ValueRelation.{u})

set_option hygiene false in
local notation "Reading" state:arg occurrence:arg => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output (state).locals occurrence

/-- Supply the native recheck at the reached context. Its target
reading and its chart are the ones used by subsequent inference. -/
def OccurrenceRechecks : Prop :=
  ∀ {before after : State.{u} Value} (scope : ScopeMap agrees before after)
    (occurrence : Occurrence registry) (selected : Reading before occurrence),
    ∃ rechecked : TargetRecheck (before := before) (after := after) scope.change selected,
      agrees scope.change selected.lexicalValue rechecked.reading.lexicalValue

section Declaration

variable {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {nativeRegistry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (nativeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (nativeExternal : SignatureExternalProducts.Host.{u})
  (nativeFull : FullTarget current.rows (current.stage.written.domains.templates C))
  (nativeSupplier : SignatureCompleteTerms.Supplier nativeRegistry nativeEnvironment Value)
  (nativeOutput : SignatureCompleteTerms.OutputReader nativeEnvironment Value)
  (relation : ValueRelation.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw nativeRegistry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := nativeRegistry) written)

set_option hygiene false in
local notation "Place" state:arg index:arg => Located (environment := nativeEnvironment) (external := nativeExternal)
  (full := nativeFull) (supplier := nativeSupplier) (output := nativeOutput) current state locations index
set_option hygiene false in
local notation "Host" => fullHostWithOutput nativeRegistry nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput
set_option hygiene false in
local notation "Edges" => EdgeReplay nativeRegistry nativeEnvironment nativeEnvironment nativeExternal nativeExternal nativeFull nativeFull
  nativeSupplier nativeSupplier nativeOutput nativeOutput relation
set_option hygiene false in
local notation "Rechecks" => OccurrenceRechecks nativeRegistry nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
set_option hygiene false in
local notation "Locate" => locate nativeRegistry nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput
set_option hygiene false in
local notation "LocateComputation" => locateComputation nativeRegistry nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput

variable (declarations : DeclarationReplay Host Host relation) (edges : Edges) (rechecks : Rechecks)
  (initial : ScopeMap relation old next)

variable {index : Index}

structure LocatedChart (original : Place old index) (shifted : Place next index) where
  scope : ScopeMap relation original.val.1 shifted.val.1
  lexical : relation scope.change original.val.2.lexicalValue shifted.val.2.lexicalValue
  native : ReadingReindex scope.change original.val.2 shifted.val.2

include declarations edges rechecks initial in
set_option maxHeartbeats 700000 in
/-- Follow the actual declaration and term path, then use the native
recheck for the exact target result returned by the locator. -/
theorem locateAt_rechecked (original : Place old index) :
    ∃ shifted : Place next index, locateAt current next locations index = some shifted ∧
      Nonempty (LocatedChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
        old next locations original shifted) := by
  have originalRead := original.property
  change (LocateComputation) old (locations index).declaration (locations index).position = some original.val at originalRead
  obtain ⟨reached, found, read⟩ := Option.bind_eq_some_iff.mp originalRead
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp read
  have scopeAt : (Locate) old (locations index).declaration (locations index).position = some original.val.1 :=
    found.trans (congrArg some (congrArg Sigma.fst same))
  obtain ⟨active, followed, ⟨scope⟩⟩ := locate_reindex nativeRegistry nativeEnvironment nativeEnvironment
    nativeExternal nativeExternal nativeFull nativeFull nativeSupplier nativeSupplier nativeOutput nativeOutput relation
    declarations edges initial (locations index).declaration (locations index).position scopeAt
  obtain ⟨rechecked, lexical⟩ := rechecks scope (locations index).source original.val.2
  have actual : (LocateComputation) next (locations index).declaration (locations index).position =
      some ⟨active, rechecked.reading⟩ :=
    Option.bind_eq_some_iff.mpr ⟨active, followed, Option.map_eq_some_iff.mpr ⟨rechecked.reading, rechecked.replays, rfl⟩⟩
  let shifted : Place next index := ⟨⟨active, rechecked.reading⟩, actual⟩
  exact ⟨shifted, locateAt_replay current next locations shifted, ⟨⟨scope, lexical, rechecked.comparison⟩⟩⟩

variable (oldRequests : ∀ position (located : Place old position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Place next position), Request sorts current.carrier VarLabel located.val.1 located.val.2)

set_option hygiene false in
local notation "Original" position:arg => Inferred current old locations oldRequests position
set_option hygiene false in
local notation "Shifted" position:arg => Inferred current next locations nextRequests position
set_option hygiene false in
local notation "AtChart" prior:arg shifted:arg => LocatedChart current nativeEnvironment nativeExternal nativeFull nativeSupplier
  nativeOutput relation old next locations prior shifted

/-- Parameter and result inference use the motive chart of the actual
rechecked occurrence, with no independent choice of binder map. -/
def RequestOnChart : Prop :=
  ∀ (position : Index) (original : Original position) (shifted : Place next position)
    (chart : AtChart original.1 shifted),
    Nonempty (Request.Pullback (oldRequests position original.1) (nextRequests position shifted)
      original.2 chart.scope.change chart.native.binderMap)

section RequestQueries

variable (position : Index) (original : Original position) (shifted : Place next position)
  (chart : AtChart original.1 shifted)

set_option hygiene false in
local notation "PriorRequest" => oldRequests position original.1
set_option hygiene false in
local notation "TargetRequest" => nextRequests position shifted

/-- The request compares the actual parameter tests, catalogue, and
sample. The lengths and the motive equation are read from the chart. -/
structure RequestQueriesAt where
  labels : (PriorRequest).labels = (TargetRequest).labels
  trace : SignatureInferredParameters.Reindex.Replay (TargetRequest).classes (TargetRequest).retain
    shifted.val.1.locals original.2.trace
  catalogue : (TargetRequest).catalog = (PriorRequest).catalog.map (fun entry => entry.reindex chart.native.binderMap)
  conversions : ∀ candidate ∈ (PriorRequest).catalog,
    nativeEnvironment.localCompiler.identity.converts (chart.native.binderMap.thenMap original.1.val.2.motive.code)
      (chart.native.binderMap.thenMap candidate.code) ↔
      nativeEnvironment.localCompiler.identity.converts original.1.val.2.motive.code candidate.code
  grade : (TargetRequest).parameter.1 = (PriorRequest).parameter.1
  sample : chart.scope.change.apply (grade ▸ (TargetRequest).parameter.2) = (PriorRequest).parameter.2

end RequestQueries

def RequestQueries : Prop :=
  ∀ (position : Index) (original : Original position) (shifted : Place next position)
    (chart : AtChart original.1 shifted),
    Nonempty (RequestQueriesAt current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
      old next locations oldRequests nextRequests position original shifted chart)

theorem requests_of_queries
    (queries : RequestQueries current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
      old next locations oldRequests nextRequests) :
    RequestOnChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
      old next locations oldRequests nextRequests := by
  intro position original shifted chart
  obtain ⟨fields⟩ := queries position original shifted chart
  exact ⟨⟨fields.labels, chart.scope.locals.length_eq, fields.trace, chart.native.motive_codes,
    fields.catalogue, fields.conversions, fields.grade, fields.sample⟩⟩

set_option hygiene false in
local notation "SiteAt" original:arg shifted:arg => SiteReplay current nativeEnvironment nativeExternal nativeFull nativeSupplier
  nativeOutput relation old next locations oldRequests nextRequests original shifted

structure SiteChart {position : Index} (original : Original position) (shifted : Shifted position) where
  site : SiteAt original shifted
  native : ReadingReindex site.scope.change original.1.val.2 shifted.1.val.2
  binder : native.binderMap = site.binder

variable (requests : RequestOnChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput
  relation old next locations oldRequests nextRequests)

include declarations edges rechecks initial requests in
set_option maxHeartbeats 700000 in
theorem inferAt_rechecked (original : Original index) :
    ∃ shifted : Shifted index, inferAt current next locations nextRequests index = some shifted ∧
      Nonempty (SiteChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
        old next locations oldRequests nextRequests original shifted) := by
  obtain ⟨found, _, ⟨chart⟩⟩ := locateAt_rechecked current nativeEnvironment nativeExternal nativeFull nativeSupplier
    nativeOutput relation old next locations declarations edges rechecks initial original.1
  obtain ⟨data⟩ := requests index original found chart
  let shifted : Shifted index := ⟨found, data.checked⟩
  let exactSite : SiteAt original shifted := ⟨chart.scope, chart.lexical, chart.native.binderMap, data, rfl⟩
  exact ⟨shifted, inferAt_replay current next locations nextRequests shifted, ⟨⟨exactSite, chart.native, rfl⟩⟩⟩

include declarations edges rechecks initial requests in
set_option maxHeartbeats 700000 in
theorem inferAll_rechecked (original : Profiles current old locations oldRequests) :
    ∃ shifted : Profiles current next locations nextRequests, inferAll current next locations nextRequests = some shifted ∧
      ∀ position, Nonempty (SiteChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
        old next locations oldRequests nextRequests (original position) (shifted position)) := by
  have moves (position : Index) := inferAt_rechecked current nativeEnvironment nativeExternal nativeFull nativeSupplier
    nativeOutput relation old next locations declarations edges rechecks initial oldRequests nextRequests requests (original position)
  let shifted (position : Index) := Classical.choose (moves position)
  exact ⟨shifted, inferAll_replay current next locations nextRequests shifted
    (fun position => (Classical.choose_spec (moves position)).1), fun position => (Classical.choose_spec (moves position)).2⟩

/-- The chart retained by request inference now supplies the exact
native output comparison used by the installed model. -/
theorem nativeOutputs_of_charts (original : Profiles current old locations oldRequests)
    (shifted : Profiles current next locations nextRequests)
    (charts : ∀ position, SiteChart current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
      old next locations oldRequests nextRequests (original position) (shifted position)) :
    NativeOutputs current nativeEnvironment nativeExternal nativeFull nativeSupplier nativeOutput relation
      old next locations oldRequests nextRequests original shifted (fun position => (charts position).site) :=
  fun position => ⟨(charts position).native, (charts position).binder⟩

end Declaration

end

end NatCubical.Glue.Sections.SignatureRecheckedInference
