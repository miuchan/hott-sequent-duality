import CubicalSignatureGuardedFreeReindex
import CubicalSignatureLocatedExecutionReindex
import CubicalSignatureBasedSourceRecheck
import CubicalSignatureNativeOccurrenceChecks
import CubicalSignatureRecheckedInference
import CubicalSignatureLexicalRecheckAssembly
import CubicalSignatureFormationRecheck
import CubicalSignatureFormedLexicalRules
import CubicalSignatureFormedBinderReplay
import CubicalSignatureAdmittedInferenceReplay
import CubicalSignatureAdmittedBasedReplay
import CubicalSignatureFormedGuardFieldReplay
import CubicalSignatureRepresentedGuardFieldReplay
import CubicalSignatureGuardFieldSelectionReplay
import CubicalSignatureRequiredMethodReplay
import CubicalSignatureCoveredMethodReplay

namespace NatCubical.Glue.Sections.SignaturePublicCompilerReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation EdgeReplay)
open SignatureLocatedSourceReindex (DeclarationReplay OccurrenceReplay elaborate_reindex)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites inferAll)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (RequestReplay SiteReplay compileWithMethod_reindexed_inference_at)
open SignatureGuardPreparationReindex (DomainFields LocalGuardsReplay upperReplay_of_raw prepare_reindex)
open SignatureGuardedFreeReindex (ReadsReplay compileWithMethod_free_reindex_local compare_installed_of_step)
open SignatureOutputGeneratedGuardDriver (Reification)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureOutputLocatedMethodDriver (AcceptedWithNumbering compileWithLocatedMethods compileWithLocatedMethods_replay_numbered methodReader)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureLocatedExecutionReindex (NumberingsAgree methodReader_replay_from_sites)
open SignatureLocatedFrameReindex (profileFrame)
open SignatureMethodCaptureReindex (CapturesAgree capturesAgree_none)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureSignedGuardReindex (betaAddress)
open SignatureLocatedReaderReplay (RawReplay)
open SignatureInstalledBatchReindex (FreeComparison selfComparison self_forward self_backward)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureNativeOccurrenceChecks (NativeChecks)
open SignatureRecheckedInference (OccurrenceRechecks RequestQueries requests_of_queries SiteChart inferAll_rechecked nativeOutputs_of_charts)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)
open SignatureLexicalRecheckAssembly (CoreRelation Rules BinderReplay edge_replay_of_rules)
open SignatureFormationRecheck (GenericArgumentsReplay DeclaredVariablesReplay TelescopeChart declaration_of_chart telescope_replay rules_of_lexical)
open SignatureFormedValueReplay (ValueChart CoreChart)
open SignatureFormedLexicalRules (HostQueries)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureReplayAdmission (MapCondition ReachedScope unrestricted)
open SignatureAdmittedBasedReplay (MotiveSupport)
open SignatureInferredDomainPlanReindex (joinedTable carryReifies_exact carryField)
open SignatureOutputSiteAllocationReindex (raw_eq rawAllocation)
open SignatureFormedGuardFieldReplay (AcrossReifierIff fields_across_of_chart_iff)
open SignatureRepresentedGuardFieldReplay (Policy reifies reifies_across_iff)
open SignatureRepresentedMethodCapturePolicy (Entry Materializer resolve)
open SignatureRepresentedFiniteNumberingReplay (Catalogue InputNames)
open SignatureCoveredMethodReplay (SelectedCoverage NumberingQueries targetCaptures queries_at_inferred)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token) (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier Registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (agrees : ValueRelation.{u})
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" state:arg index:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations index

variable (oldRequests : ∀ (position : Index) (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ (position : Index) (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (oldProvides : ∀ (position : Index) (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ (position : Index) (located : Reached next position), (nextRequests position located).ProvidesInputs)

set_option hygiene false in
local notation "OldProfiles" => Profiles current old locations oldRequests
set_option hygiene false in
local notation "NextProfiles" => Profiles current next locations nextRequests

variable (oldReifies : ∀ profiles : OldProfiles, Reification current old locations oldRequests profiles)
  (nextReifies : ∀ profiles : NextProfiles, Reification current next locations nextRequests profiles)
  (oldCaptures : ∀ (profiles : OldProfiles) position,
    Option (CapturesFor current old locations oldRequests oldProvides printing rfl profiles position))
  (nextCaptures : ∀ (profiles : NextProfiles) position,
    Option (CapturesFor current next locations nextRequests nextProvides printing rfl profiles position))
  (oldFinite nextFinite : FiniteNumberingReader Registry)

set_option hygiene false in
local notation "OldReaders" => fun profiles => methodReader current old locations oldRequests oldProvides
  printing rfl profiles (oldCaptures profiles) oldFinite
set_option hygiene false in
local notation "NextReaders" => fun profiles => methodReader current next locations nextRequests nextProvides
  printing rfl profiles (nextCaptures profiles) nextFinite
set_option hygiene false in
local notation "OldAccepted" => AcceptedWithNumbering current old locations oldRequests oldProvides
  printing rfl oldReifies oldCaptures oldFinite
set_option hygiene false in
local notation "NextAccepted" => AcceptedWithNumbering current next locations nextRequests nextProvides
  printing rfl nextReifies nextCaptures nextFinite
set_option hygiene false in
local notation "Comparison" before:arg after:arg => ∀ position,
  SiteReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
    (before position) (after position)
set_option hygiene false in
local notation "SourceSites" before:arg => sites current old locations oldRequests before
set_option hygiene false in
local notation "TargetSites" after:arg => sites current next locations nextRequests after
set_option hygiene false in
local notation "SiteAlignment" compare:arg => fun position => (compare position).allocation
set_option hygiene false in
local notation "Route" before:arg after:arg compare:arg =>
  betaAddress (SourceSites before) (TargetSites after) (SiteAlignment compare)

variable (accepted : OldAccepted)

/-- The reached field comparisons for the actual old preparation. -/
def DomainQueries : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    DomainFields current old next locations oldRequests nextRequests accepted.profiles profiles compared
      (oldReifies accepted.profiles) (nextReifies profiles) ((OldReaders) accepted.profiles) accepted.prepared

/-- Compare fields at the inferred profiles whose actual lexical maps
have all been admitted. -/
def SupportedDomains (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    (∀ position, condition (compared position).scope.change) →
    DomainFields current old next locations oldRequests nextRequests accepted.profiles profiles compared
      (oldReifies accepted.profiles) (nextReifies profiles) ((OldReaders) accepted.profiles) accepted.prepared

/-- Pointwise replay of the selected symbolic methods in the public
driver. The local field proof is separate from this reply comparison. -/
def MethodQueries : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    Nonempty (RawReplay ((OldReaders) accepted.profiles) ((NextReaders) profiles)
      (Route accepted.profiles profiles compared))

/-- The configurable method queries used at corresponding sites.
The retained variables and generated calls are determined by inference. -/
structure ReaderQueriesAt (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles) : Prop where
  availability : ∀ position : BetaSites (SourceSites accepted.profiles),
    (oldCaptures accepted.profiles position).isSome =
      (nextCaptures profiles ((Route accepted.profiles profiles compared) position)).isSome
  captures : CapturesAgree current printing old next locations oldRequests nextRequests accepted.profiles profiles compared
    oldProvides nextProvides (oldCaptures accepted.profiles) (nextCaptures profiles)
  numbering : ∀ position : BetaSites (SourceSites accepted.profiles), NumberingsAgree printing
    (profileFrame current printing old locations oldRequests accepted.profiles position) oldFinite nextFinite

def ReaderQueries : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    ReaderQueriesAt current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite
      accepted profiles compared

/-- Read method captures and numberings at the actual inferred
profiles after checking admission of their lexical maps. -/
def SupportedReaders (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    (∀ position, condition (compared position).scope.change) →
    SignatureRequiredMethodReplay.Queries current printing old next locations oldRequests nextRequests
      accepted.profiles profiles compared oldProvides nextProvides (oldCaptures accepted.profiles)
      (nextCaptures profiles) oldFinite nextFinite

set_option hygiene false in
local notation "DomainsReplay" => DomainQueries current printing environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted
set_option hygiene false in
local notation "MethodsReplay" => MethodQueries current printing environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted
set_option hygiene false in
local notation "ReadsAtSites" => ReaderQueries current printing environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted

set_option hygiene false in
local notation "SupportedDomainsAt" condition:arg => SupportedDomains current printing environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition
set_option hygiene false in
local notation "SupportedReadersAt" condition:arg => SupportedReaders current printing environment external full supplier output agrees old next locations
  oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted condition

theorem readers_at_of_uniform (condition : MapCondition.{u}) (queries : ReadsAtSites) : SupportedReadersAt condition := by
  intro profiles compared _
  let actual := queries profiles compared
  exact ⟨fun position _ _ => actual.availability position, fun position _ => actual.captures position,
    fun position _ _ => actual.numbering position⟩

def method_at_of_reader_queries
    (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles)
    (actual : ReaderQueriesAt current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite
      accepted profiles compared) :
    RawReplay ((OldReaders) accepted.profiles) ((NextReaders) profiles) (Route accepted.profiles profiles compared) :=
  methodReader_replay_from_sites current printing old next locations oldRequests nextRequests
    accepted.profiles profiles compared oldProvides nextProvides (oldCaptures accepted.profiles)
    (nextCaptures profiles) oldFinite nextFinite actual.availability actual.captures actual.numbering

theorem methods_of_reader_queries (queries : ReadsAtSites) : MethodsReplay := by
  intro profiles compared
  exact ⟨method_at_of_reader_queries current printing environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite
    accepted profiles compared (queries profiles compared)⟩

/-- The usual policy with empty captures and a shared finite reader
satisfies the local method-query conditions. -/
theorem default_reader_queries
    (oldEmpty : ∀ profiles, oldCaptures profiles = fun _ => none)
    (nextEmpty : ∀ profiles, nextCaptures profiles = fun _ => none)
    (same : oldFinite = nextFinite) : ReadsAtSites := by
  intro profiles compared
  refine ⟨?_, ?_, ?_⟩
  · intro position
    rw [oldEmpty accepted.profiles, nextEmpty profiles]
    rfl
  · rw [oldEmpty accepted.profiles, nextEmpty profiles]
    exact capturesAgree_none current printing old next locations oldRequests nextRequests
      accepted.profiles profiles compared oldProvides nextProvides
  · intro position
    rw [← same]
    exact NumberingsAgree.refl printing _ oldFinite

/-- Actual reply replay discharges the upper-method premise of the
guard preparation using the witness returned by the target reader. -/
theorem localGuards_of_queries (domains : DomainsReplay) (methods : MethodsReplay) :
    LocalGuardsReplay current (agrees := agrees) old next locations oldRequests nextRequests oldProvides
      oldReifies nextReifies (OldReaders) (NextReaders) accepted := by
  intro profiles compared
  obtain ⟨replay⟩ := methods profiles compared
  exact ⟨domains profiles compared, upperReplay_of_raw current old next locations oldRequests nextRequests
    accepted.profiles profiles compared ((OldReaders) accepted.profiles) ((NextReaders) profiles) replay⟩

set_option hygiene false in
local notation "Host" => fullHostWithOutput Registry environment external full supplier output
set_option hygiene false in
local notation "Terms" => EdgeReplay Registry environment environment external external full full supplier supplier output output agrees
set_option hygiene false in
local notation "Outputs" => OccurrenceReplay Registry environment environment external external full full supplier supplier output output agrees
set_option hygiene false in
local notation "Requests" => RequestReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
set_option hygiene false in
local notation "Observations" => ReadsReplay current environment external full supplier output agrees old next locations oldRequests nextRequests
  oldProvides nextProvides oldReifies nextReifies (OldReaders) (NextReaders) accepted
set_option hygiene false in
local notation "Reflexive" => ∀ {Γ : SignatureIdentityCompiler.Context.{u}} (code : Map Γ russellUniverse.{u}),
  environment.localCompiler.identity.converts code code
set_option hygiene false in
local notation "ComparisonAt" after:arg compared:arg => FreeComparison (SourceSites accepted.profiles)
  (TargetSites (after).profiles) (SiteAlignment compared) accepted.installed (after).installed current.rows
set_option hygiene false in
local notation "NewCompile" => compileWithLocatedMethods current next locations nextRequests nextProvides
  printing rfl nextReifies nextCaptures nextFinite

/-- At a reached occurrence, a native recheck can supply the target
value and its comparison from actual inputs and kernel checks. -/
abbrev RecheckedOccurrences : Prop := OccurrenceRechecks Registry environment external full supplier output agrees

theorem occurrenceReplay_of_rechecks
    (checks : RecheckedOccurrences current printing environment external full supplier output agrees) : Outputs := by
  intro before after scope occurrence selected
  obtain ⟨rechecked, related⟩ := checks scope occurrence selected
  exact ⟨rechecked.reading.lexicalValue, rechecked.lexical_replays, related⟩

/-- The reached target inputs and host tests construct the native
recheck. The lexical relation only compares the result so constructed. -/
def OccurrenceQueries : Prop :=
  ∀ {before after : State.{u} Value} (scope : ScopeMap agrees before after)
    (occurrence : Occurrence Registry)
    (selected : ReadingWithOutput environment external full supplier
      (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output before.locals occurrence),
    ∃ native : NativeChecks (before := before) (after := after) scope.change selected,
      agrees scope.change selected.lexicalValue native.recheck.reading.lexicalValue

theorem rechecks_of_queries
    (queries : OccurrenceQueries current printing environment external full supplier output agrees) :
    RecheckedOccurrences current printing environment external full supplier output agrees := by
  intro before after scope occurrence selected
  obtain ⟨native, compared⟩ := queries scope occurrence selected
  exact ⟨native.recheck, compared⟩

set_option maxHeartbeats 1000000 in
/-- Re-run the actual public compiler. Both generated free models are
identified by inverse strict maps over the original constructor rows. -/
theorem compileWithLocatedMethods_free_reindex_of_replies (declarations : DeclarationReplay Host Host agrees)
    (terms : Terms) (outputs : Outputs) (requests : Requests) (initial : ScopeMap agrees old next)
    (domains : DomainsReplay) (methods : MethodsReplay) (reads : Observations) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) :=
  compileWithMethod_free_reindex_local current environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies (OldReaders) (NextReaders) accepted
    declarations terms outputs requests initial
    (localGuards_of_queries current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite
      accepted domains methods) reads reflexive

set_option maxHeartbeats 1000000 in
/-- The public compiler re-runs from the reached source and inference
laws and the local field, capture and numbering checks. Both free
models are compared over the same inherited seed rows. -/
theorem compileWithLocatedMethods_free_reindex (declarations : DeclarationReplay Host Host agrees)
    (terms : Terms) (outputs : Outputs) (requests : Requests) (initial : ScopeMap agrees old next)
    (domains : DomainsReplay) (queries : ReadsAtSites) (reads : Observations) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) :=
  compileWithLocatedMethods_free_reindex_of_replies current printing environment external full supplier output agrees
    old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures
    oldFinite nextFinite accepted declarations terms outputs requests initial domains
    (methods_of_reader_queries current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted queries)
    reads reflexive

/-- The retained slots still use their host's actual operand reads at
the compared lexical states. The output chart comes from the recheck. -/
def InputObservations : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles),
    ∀ position, OperandObservationReplay (environment := environment) (compared position).scope

/-- An operand read is required only at a supported installed site. -/
def SupportedInputs (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : Comparison accepted.profiles profiles) (position : Index),
    condition (compared position).scope.change → OperandObservationReplay (environment := environment) (compared position).scope

set_option maxHeartbeats 1800000 in
/-- Continue the actual guarded compiler with the two checked options
and the native charts of the inference family. Site support is carried
to the profiles and telescope stored by the actual installation. -/
theorem compileWithLocatedMethods_free_from_inference_at
    (condition : MapCondition.{u})
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context}
    {profiles : NextProfiles}
    (declared : SignatureCompleteSignature.elaborate (Host) next.context next.locals written = some telescope)
    (inferred : inferAll current next locations nextRequests = some profiles)
    (charts : ∀ position, SiteChart current environment external full supplier output agrees old next locations
      oldRequests nextRequests (accepted.profiles position) (profiles position))
    (supported : ∀ position, condition (charts position).site.scope.change)
    (domains : DomainFields current old next locations oldRequests nextRequests accepted.profiles profiles
      (fun position => (charts position).site) (oldReifies accepted.profiles) (nextReifies profiles)
      ((OldReaders) accepted.profiles) accepted.prepared)
    (queries : SignatureRequiredMethodReplay.Queries current printing old next locations oldRequests nextRequests
      accepted.profiles profiles (fun position => (charts position).site) oldProvides nextProvides
      (oldCaptures accepted.profiles) (nextCaptures profiles) oldFinite nextFinite)
    (inputs : ∀ position, OperandObservationReplay (environment := environment) (charts position).site.scope)
    (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ shifted.telescope = telescope ∧ shifted.profiles = profiles ∧ Nonempty (ComparisonAt shifted compared) ∧
        ∀ position, condition (compared position).scope.change := by
  let atSite : Comparison accepted.profiles profiles := fun position => (charts position).site
  let methods := SignatureRequiredMethodReplay.methodReader_replay current printing old next locations oldRequests nextRequests
    accepted.profiles profiles atSite oldProvides nextProvides (oldCaptures accepted.profiles) (nextCaptures profiles)
    oldFinite nextFinite queries
  have upper := upperReplay_of_raw current old next locations oldRequests nextRequests accepted.profiles profiles atSite
    ((OldReaders) accepted.profiles) ((NextReaders) profiles) methods
  obtain ⟨prepared, _, sameGuards⟩ := prepare_reindex current old next locations oldRequests nextRequests
    accepted.profiles profiles atSite (oldReifies accepted.profiles) (nextReifies profiles)
    ((OldReaders) accepted.profiles) ((NextReaders) profiles) accepted.prepared domains upper
  obtain ⟨shifted, compiled, profilesExact, step⟩ := compileWithMethod_reindexed_inference_at current environment external full supplier output
    agrees old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies (OldReaders) (NextReaders)
    accepted telescope profiles declared inferred atSite ⟨prepared, sameGuards⟩ reflexive
  let installedCharts (position : Index) : SiteChart current environment external full supplier output agrees
      old next locations oldRequests nextRequests (accepted.profiles position) (shifted.profiles position) :=
    (congrFun profilesExact position).symm ▸ charts position
  let compared (position : Index) := (installedCharts position).site
  have native := nativeOutputs_of_charts current environment external full supplier output agrees old next locations
    oldRequests nextRequests accepted.profiles shifted.profiles installedCharts
  let points := SignatureExpandedInputReplay.parameterMap current old next locations oldRequests nextRequests
    accepted.profiles shifted.profiles oldProvides nextProvides compared
  have values := SignatureExpandedOutputReplay.evaluatedOutputs current environment external full supplier output agrees
    old next locations oldRequests nextRequests accepted.profiles shifted.profiles compared oldProvides nextProvides
    accepted.installed shifted.installed native points
  have annotations (target : NextProfiles) (same : profiles = target) :
      ∀ position, condition (((congrFun same position ▸ charts position) :
        SiteChart current environment external full supplier output agrees old next locations oldRequests nextRequests
          (accepted.profiles position) (target position)).site.scope.change) ∧
        OperandObservationReplay (environment := environment) (((congrFun same position ▸ charts position) :
          SiteChart current environment external full supplier output agrees old next locations oldRequests nextRequests
            (accepted.profiles position) (target position)).site.scope) := by
    cases same
    exact fun position => ⟨supported position, inputs position⟩
  have onInstalled : ∀ position, condition (compared position).scope.change :=
    fun position => (annotations shifted.profiles profilesExact.symm position).1
  have exactTelescope := Option.some.inj (shifted.declared.symm.trans declared)
  exact ⟨shifted, compared, compiled, exactTelescope, profilesExact, compare_installed_of_step current environment external full supplier output agrees old next
    locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies (OldReaders) (NextReaders)
    compared (fun position => (annotations shifted.profiles profilesExact.symm position).2) step values, onInstalled⟩

set_option maxHeartbeats 1250000 in
theorem compileWithLocatedMethods_free_from_inference
    (condition : MapCondition.{u})
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context}
    {profiles : NextProfiles}
    (declared : SignatureCompleteSignature.elaborate (Host) next.context next.locals written = some telescope)
    (inferred : inferAll current next locations nextRequests = some profiles)
    (charts : ∀ position, SiteChart current environment external full supplier output agrees old next locations
      oldRequests nextRequests (accepted.profiles position) (profiles position))
    (supported : ∀ position, condition (charts position).site.scope.change)
    (domains : SupportedDomainsAt condition) (queries : SupportedReadersAt condition)
    (inputs : SupportedInputs current printing environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides oldReifies oldCaptures oldFinite accepted condition) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ shifted.telescope = telescope ∧ Nonempty (ComparisonAt shifted compared) ∧
        ∀ position, condition (compared position).scope.change := by
  let atSite : Comparison accepted.profiles profiles := fun position => (charts position).site
  obtain ⟨shifted, compared, compiled, checkedTelescope, _, models, each⟩ :=
    compileWithLocatedMethods_free_from_inference_at current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
      condition declared inferred charts supported (domains profiles atSite supported) (queries profiles atSite supported)
      (fun position => inputs profiles atSite position (supported position)) reflexive
  exact ⟨shifted, compared, compiled, checkedTelescope, models, each⟩

set_option maxHeartbeats 1800000 in
private theorem compileWithLocatedMethods_free_from_rechecks (declarations : DeclarationReplay Host Host agrees)
    (terms : Terms) (initial : ScopeMap agrees old next)
    (rechecks : RecheckedOccurrences current printing environment external full supplier output agrees)
    (requests : RequestQueries current environment external full supplier output agrees old next locations oldRequests nextRequests)
    (domains : DomainsReplay) (queries : ReadsAtSites)
    (inputs : InputObservations current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) := by
  obtain ⟨telescope, declared, _⟩ := elaborate_reindex Host Host agrees declarations initial accepted.declared
  have requestReplay := requests_of_queries current environment external full supplier output agrees old next locations
    oldRequests nextRequests requests
  obtain ⟨profiles, inferred, pointwise⟩ := inferAll_rechecked current environment external full supplier output
    agrees old next locations declarations terms rechecks initial oldRequests nextRequests requestReplay accepted.profiles
  let charts (position : Index) := Classical.choice (pointwise position)
  obtain ⟨shifted, compared, compiled, _, models, _⟩ := compileWithLocatedMethods_free_from_inference current printing
    environment external full supplier output agrees old next locations oldRequests nextRequests oldProvides nextProvides
    oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted unrestricted declared inferred charts
    (fun _ => trivial) (fun profiles compared _ => domains profiles compared)
    (readers_at_of_uniform current printing environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted unrestricted queries)
    (fun profiles compared position _ => inputs profiles compared position) reflexive
  exact ⟨shifted, compared, compiled, models⟩

/-- The literal checked telescope and inferred family, with the
native maps and admission evidence used by guard installation. -/
structure AdmittedFamily (condition : MapCondition.{u}) (initial : ReachedScope agrees condition old next) where
  telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals next.context
  declared : SignatureCompleteSignature.elaborate (Host) next.context next.locals written = some telescope
  telescopeChart : SignatureAdmittedFormationReplay.TelescopeChart agrees condition initial accepted.telescope telescope
  profiles : NextProfiles
  inferred : inferAll current next locations nextRequests = some profiles
  charts : ∀ position, SiteChart current environment external full supplier output agrees old next locations
    oldRequests nextRequests (accepted.profiles position) (profiles position)
  admitted : ∀ position, condition (charts position).site.scope.change

set_option hygiene false in
local notation "CheckedFamily" condition:arg initial:arg =>
  AdmittedFamily current printing environment external full supplier output agrees old next locations oldRequests nextRequests
    oldProvides oldReifies oldCaptures oldFinite accepted condition initial

set_option maxHeartbeats 1250000 in
theorem recheck_admitted_family
    (condition : MapCondition.{u}) (initial : ReachedScope agrees condition old next) (cores : CoreRelation.{u})
    (declarations : SignatureAdmittedFormationReplay.DeclarationReplay (Host) (Host) agrees condition)
    (laws : SignatureAdmittedLexicalReplay.PrimitiveRules Registry environment external supplier output agrees cores condition)
    (based : SignatureAdmittedLexicalReplay.BasedRecursion Registry environment external full supplier output agrees cores condition)
    (binders : SignatureAdmittedLocatorReplay.BinderReplay Registry environment external full supplier output agrees condition cores)
    (requests : SignatureAdmittedInferenceReplay.RequestOnAdmittedChart current environment external full supplier output
      agrees condition old next locations oldRequests nextRequests) :
    Nonempty (CheckedFamily condition initial) := by
  let edges := SignatureAdmittedLocatorReplay.edgeReplay_of_children Registry environment external full supplier output
    agrees condition cores laws based binders
  obtain ⟨telescope, declared, ⟨declarationChart⟩⟩ := SignatureAdmittedFormationReplay.telescope_replay_of_declarations
    (Host) (Host) agrees condition declarations initial accepted.declared
  obtain ⟨profiles, inferred, pointwise⟩ := SignatureAdmittedInferenceReplay.inferAll_rechecked current environment external full
    supplier output agrees cores condition old next locations declarations edges laws based initial oldRequests nextRequests requests accepted.profiles
  let charts (position : Index) := Classical.choose (pointwise position)
  exact ⟨⟨telescope, declared, declarationChart, profiles, inferred, charts,
    fun position => (Classical.choose_spec (pointwise position))⟩⟩

set_option maxHeartbeats 1250000 in
/-- Re-run the same public compiler from supported declarations and
syntax paths. Admission is retained on the selected target telescope
and on each installed site's actual lexical map. -/
theorem compileWithLocatedMethods_free_admitted
    (condition : MapCondition.{u}) (initial : ReachedScope agrees condition old next) (cores : CoreRelation.{u})
    (declarations : SignatureAdmittedFormationReplay.DeclarationReplay (Host) (Host) agrees condition)
    (laws : SignatureAdmittedLexicalReplay.PrimitiveRules Registry environment external supplier output agrees cores condition)
    (based : SignatureAdmittedLexicalReplay.BasedRecursion Registry environment external full supplier output agrees cores condition)
    (binders : SignatureAdmittedLocatorReplay.BinderReplay Registry environment external full supplier output agrees condition cores)
    (requests : SignatureAdmittedInferenceReplay.RequestOnAdmittedChart current environment external full supplier output
      agrees condition old next locations oldRequests nextRequests)
    (domains : SupportedDomainsAt condition) (queries : SupportedReadersAt condition)
    (inputs : SupportedInputs current printing environment external full supplier output agrees old next locations oldRequests nextRequests
      oldProvides oldReifies oldCaptures oldFinite accepted condition) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) ∧
        Nonempty (SignatureAdmittedFormationReplay.TelescopeChart agrees condition initial accepted.telescope shifted.telescope) ∧
        ∀ position, condition (compared position).scope.change := by
  obtain ⟨checked⟩ := recheck_admitted_family current printing environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted condition initial cores declarations laws
    based binders requests
  obtain ⟨shifted, compared, compiled, exactTelescope, models, onInstalled⟩ :=
    compileWithLocatedMethods_free_from_inference current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
      condition checked.declared checked.inferred checked.charts checked.admitted domains queries inputs reflexive
  exact ⟨shifted, compared, compiled, models, ⟨exactTelescope.symm ▸ checked.telescopeChart⟩, onInstalled⟩

set_option maxHeartbeats 1100000 in
/-- Keep the native chart from the checked local occurrence queries
through locating, inference, installation, and free comparison. -/
theorem compileWithLocatedMethods_free_rechecked (declarations : DeclarationReplay Host Host agrees)
    (terms : Terms) (initial : ScopeMap agrees old next)
    (occurrences : OccurrenceQueries current printing environment external full supplier output agrees)
    (requests : RequestQueries current environment external full supplier output agrees old next locations oldRequests nextRequests)
    (domains : DomainsReplay) (queries : ReadsAtSites)
    (inputs : InputObservations current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) :=
  compileWithLocatedMethods_free_from_rechecks current printing environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
    declarations terms initial (rechecks_of_queries current printing environment external full supplier output agrees occurrences)
    requests domains queries inputs reflexive

set_option maxHeartbeats 1100000 in
/-- The native primitive rules and the motive-binder comparisons give
the term and scope replay used by the actual public compiler. -/
theorem compileWithLocatedMethods_free_lexical (declarations : DeclarationReplay Host Host agrees)
    (initial : ScopeMap agrees old next) (cores : CoreRelation.{u})
    (rules : Rules Registry environment external full supplier output agrees cores)
    (binders : BinderReplay agrees cores)
    (requests : RequestQueries current environment external full supplier output agrees old next locations oldRequests nextRequests)
    (domains : DomainsReplay) (queries : ReadsAtSites)
    (inputs : InputObservations current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) :=
  compileWithLocatedMethods_free_from_rechecks current printing environment external full supplier output agrees old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
    declarations (edge_replay_of_rules Registry environment external full supplier output agrees cores rules binders) initial
    rules.based requests domains queries inputs reflexive

set_option maxHeartbeats 1400000 in
/-- Re-run the public compiler from lexical and value-chart laws. The
actual checked target telescope is a cartesian comparison, and the
installed free model compares over the original native rows. -/
theorem compileWithLocatedMethods_free_formation
    (initial : ScopeMap agrees old next) (cores : CoreRelation.{u})
    (rules : Rules Registry environment external full supplier output agrees cores)
    (binders : BinderReplay agrees cores)
    (codes : ∀ {Γ Δ : SignatureIdentityCompiler.Context.{u}} {change : Map Δ Γ}
      {code : SignatureSurface.Term Γ russellUniverse.{u}} {shifted : SignatureSurface.Synthesized Δ},
      cores change (.code code) shifted →
        ∃ actual : SignatureSurface.Term Δ russellUniverse.{u}, shifted = .code actual ∧ actual.name = change.thenMap code.name)
    (generic : GenericArgumentsReplay agrees) (fresh : DeclaredVariablesReplay agrees)
    (requests : RequestQueries current environment external full supplier output agrees old next locations oldRequests nextRequests)
    (domains : DomainsReplay) (queries : ReadsAtSites)
    (inputs : InputObservations current printing environment external full supplier output agrees old next locations
      oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : Comparison accepted.profiles shifted.profiles),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) ∧
        Nonempty (TelescopeChart agrees initial accepted.telescope shifted.telescope) := by
  let formations := rules_of_lexical Registry environment external full supplier output agrees cores rules codes generic
  let declarations := declaration_of_chart (Host) (Host) agrees formations fresh
  obtain ⟨shifted, compared, compiled, models⟩ := compileWithLocatedMethods_free_lexical current printing environment external full
    supplier output agrees old next locations oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures
    nextCaptures oldFinite nextFinite accepted declarations initial cores rules binders requests domains queries inputs reflexive
  obtain ⟨telescope, checked, chart⟩ := telescope_replay (Host) (Host) agrees declarations initial accepted.declared
  exact ⟨shifted, compared, compiled, models, Option.some.inj (checked.symm.trans shifted.declared) ▸ chart⟩

set_option maxHeartbeats 1100000 in
/-- Re-run the actual public compiler with the concrete comparison
of formed values and native point binders. Both large applications
keep the actual historical result formation after the cut. -/
theorem compileWithLocatedMethods_free_formed
    (initial : ScopeMap ValueChart old next)
    (host : HostQueries Registry environment external supplier output)
    (requests : RequestQueries current environment external full supplier output ValueChart old next locations oldRequests nextRequests)
    (domains : DomainQueries current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted)
    (queries : ReaderQueries current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted)
    (inputs : InputObservations current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : ∀ position,
        SiteReplay current environment external full supplier output ValueChart old next locations oldRequests nextRequests
          (accepted.profiles position) (shifted.profiles position)),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) ∧
        Nonempty (TelescopeChart ValueChart initial accepted.telescope shifted.telescope) :=
  compileWithLocatedMethods_free_formation current printing environment external full supplier output ValueChart old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
    initial CoreChart (SignatureFormedLexicalRules.rules Registry environment external full supplier output host
      (ConversionReplay.of_reflexive (fun _ code => reflexive code)))
    SignatureFormedBinderReplay.binderReplay (fun chart => chart.code_name) SignatureFormedValueReplay.genericArguments
    SignatureFormedValueReplay.declaredVariables requests domains queries inputs reflexive

set_option hygiene false in
local notation "FormedComparison" profiles:arg => ∀ position,
  SiteReplay current environment external full supplier output ValueChart old next locations oldRequests nextRequests
    (accepted.profiles position) ((profiles) position)
set_option hygiene false in
local notation "WrittenTable" sites:arg => joinedTable (table := current.stage.table) (rawAllocation (Token := Token) (sites))
set_option hygiene false in
local notation "TableChange" profiles:arg compared:arg => congrArg (joinedTable (table := current.stage.table))
  (raw_eq (Token := Token) (SourceSites accepted.profiles) (TargetSites profiles) (SiteAlignment compared))

/-- The actual domain reifier is compared at a retained read, in the
two allocated tables of an admitted site. -/
def FieldQueries (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : FormedComparison profiles) (position : Index),
    condition (compared position).scope.change →
      AcrossReifierIff (compared position).scope (TableChange profiles compared)
        (oldRequests position (accepted.profiles position).1).retain (nextRequests position (profiles position).1).retain
        (oldReifies accepted.profiles position) (nextReifies profiles position)

theorem supported_domains_of_field_queries (condition : MapCondition.{u})
    (fields : FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition) :
    SupportedDomains current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition := by
  intro profiles compared supported position
  exact fields_across_of_chart_iff (compared position).scope (TableChange profiles compared)
    (compared position).data.trace (accepted.prepared.plans position) (fields profiles compared position (supported position))

/-- A written selector is shared by the reached site across both
allocated tables. It may select a free field or a checked earlier slot. -/
def WrittenFieldQueries (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : FormedComparison profiles) (position : Index),
    condition (compared position).scope.change → ∃ policy : Policy J VarLabel,
      oldReifies accepted.profiles position = reifies (WrittenTable (SourceSites accepted.profiles)).2.2 sortEq policy ∧
      nextReifies profiles position = reifies (WrittenTable (TargetSites profiles)).2.2 sortEq policy

theorem field_queries_of_written_fields (condition : MapCondition.{u})
    (writtenFields : WrittenFieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition) :
    FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition := by
  intro profiles compared position supported
  obtain ⟨policy, firstRead, nextRead⟩ := writtenFields profiles compared position supported
  rw [firstRead, nextRead]
  intro earlier index oldValue nextValue oldCore nextCore _ _ _ grade field
  let table := (WrittenTable (TargetSites profiles)).2.2
  let change := TableChange profiles compared
  exact ((carryReifies_exact change _ earlier index oldValue oldCore grade field).symm.trans
    (reifies_across_iff table sortEq policy change earlier index oldValue nextValue oldCore nextCore grade
      (carryField change field)))

/-- A checked written index can retain a constructor application or a
projection. The target callback uses the policy transported to its
actual checked header. -/
def WrittenIndexQueries (condition : MapCondition.{u}) : Prop :=
  ∀ (profiles : NextProfiles) (compared : FormedComparison profiles) (position : Index),
    condition (compared position).scope.change →
      ∃ (firstHeader : Table.Checked sorts (WrittenTable (SourceSites accepted.profiles)).2.2)
        (nextHeader : Table.Checked sorts (WrittenTable (TargetSites profiles)).2.2)
        (policy : SignatureGuardFieldSelectionReplay.Policy firstHeader),
        oldReifies accepted.profiles position = SignatureGuardFieldSelectionReplay.reifies firstHeader
          (SignatureGuardFieldSelectionReplay.Policy.reader firstHeader policy) ∧
        nextReifies profiles position = SignatureGuardFieldSelectionReplay.reifies nextHeader
          (SignatureGuardFieldSelectionReplay.Policy.reader nextHeader
            (SignatureGuardFieldSelectionReplay.Policy.carry (TableChange profiles compared) nextHeader policy))

theorem field_queries_of_written_indices (condition : MapCondition.{u})
    (writtenIndices : WrittenIndexQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition) :
    FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition := by
  intro profiles compared position supported
  obtain ⟨firstHeader, nextHeader, policy, firstRead, nextRead⟩ := writtenIndices profiles compared position supported
  rw [firstRead, nextRead]
  exact SignatureGuardFieldSelectionReplay.Policy.across (TableChange profiles compared) nextHeader (compared position).scope
    (oldRequests position (accepted.profiles position).1).retain (nextRequests position (profiles position).1).retain policy

set_option hygiene false in
local notation "FormedFamily" condition:arg initial:arg =>
  AdmittedFamily current printing environment external full supplier output ValueChart old next locations oldRequests nextRequests
    oldProvides oldReifies oldCaptures oldFinite accepted condition initial

set_option maxHeartbeats 1250000 in
theorem recheck_admitted_formed_family
    (condition : MapCondition.{u}) (initial : ReachedScope ValueChart condition old next)
    (laws : SignatureAdmittedLexicalReplay.PrimitiveRules Registry environment external supplier output ValueChart CoreChart condition)
    (motive : MotiveSupport Registry environment external full supplier output condition)
    (decoded : ∀ {before after : State.{u} Value} (scope : ReachedScope ValueChart condition before after)
      (first : SignatureSurface.Term before.context russellUniverse.{u}) (shifted : SignatureSurface.Term after.context russellUniverse.{u})
      (names : shifted.name = scope.change.thenMap first.name),
      condition (SignatureFormationProductReplay.Cartesian.decoded scope.change first shifted names).map.value)
    (declared : SignatureAdmittedFormationReplay.DeclaredSupport ValueChart condition)
    (requests : SignatureAdmittedInferenceReplay.RequestOnAdmittedChart current environment external full supplier output
      ValueChart condition old next locations oldRequests nextRequests)
    (reflexive : Reflexive) : Nonempty (FormedFamily condition initial) := by
  let based := SignatureAdmittedBasedReplay.basedRecursion Registry environment external full supplier output condition
    (ConversionReplay.of_reflexive (fun _ code => reflexive code)) motive
  let binders : SignatureAdmittedLocatorReplay.BinderReplay Registry environment external full supplier output ValueChart condition CoreChart :=
    SignatureAdmittedBasedReplay.binderReplay Registry environment external full supplier output condition motive
  let types := SignatureAdmittedFormationReplay.rules_of_lexical ValueChart condition Registry environment external full supplier output
    CoreChart laws based (fun related => related.code_name) SignatureFormedValueReplay.genericArguments decoded
  let declarations := SignatureAdmittedFormationReplay.declarations_of_chart (Host) (Host) ValueChart condition
    types SignatureFormedValueReplay.declaredVariables declared
  exact recheck_admitted_family current printing environment external full supplier output ValueChart old next locations
    oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted condition initial CoreChart
    declarations laws based binders requests

set_option maxHeartbeats 1250000 in
/-- Use the formed value charts and native J rules at admitted
scopes. The decoded, declared and motive binders admit precisely the
actual displayed maps used by the rechecked compiler. -/
theorem compileWithLocatedMethods_free_admitted_formed
    (condition : MapCondition.{u}) (initial : ReachedScope ValueChart condition old next)
    (laws : SignatureAdmittedLexicalReplay.PrimitiveRules Registry environment external supplier output ValueChart CoreChart condition)
    (motive : MotiveSupport Registry environment external full supplier output condition)
    (decoded : ∀ {before after : State.{u} Value} (scope : ReachedScope ValueChart condition before after)
      (first : SignatureSurface.Term before.context russellUniverse.{u}) (shifted : SignatureSurface.Term after.context russellUniverse.{u})
      (names : shifted.name = scope.change.thenMap first.name),
      condition (SignatureFormationProductReplay.Cartesian.decoded scope.change first shifted names).map.value)
    (declared : SignatureAdmittedFormationReplay.DeclaredSupport ValueChart condition)
    (requests : SignatureAdmittedInferenceReplay.RequestOnAdmittedChart current environment external full supplier output
      ValueChart condition old next locations oldRequests nextRequests)
    (fields : FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition)
    (queries : SupportedReaders current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies oldCaptures nextCaptures oldFinite nextFinite accepted condition)
    (inputs : SupportedInputs current printing environment external full supplier output ValueChart old next locations oldRequests nextRequests
      oldProvides oldReifies oldCaptures oldFinite accepted condition) (reflexive : Reflexive) :
    ∃ (shifted : NextAccepted) (compared : ∀ position,
        SiteReplay current environment external full supplier output ValueChart old next locations oldRequests nextRequests
          (accepted.profiles position) (shifted.profiles position)),
      (NewCompile) = some shifted ∧ Nonempty (ComparisonAt shifted compared) ∧
        Nonempty (SignatureAdmittedFormationReplay.TelescopeChart ValueChart condition initial accepted.telescope shifted.telescope) ∧
        ∀ position, condition (compared position).scope.change := by
  obtain ⟨family⟩ := recheck_admitted_formed_family current printing environment external full supplier output old next locations
    oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted condition initial laws motive decoded declared requests reflexive
  let domains := supported_domains_of_field_queries current printing environment external full supplier output old next locations
    oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition fields
  obtain ⟨shifted, compared, compiled, exactTelescope, models, onInstalled⟩ :=
    compileWithLocatedMethods_free_from_inference current printing environment external full supplier output ValueChart old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures nextCaptures oldFinite nextFinite accepted
      condition family.declared family.inferred family.charts family.admitted domains queries inputs reflexive
  exact ⟨shifted, compared, compiled, models, ⟨exactTelescope.symm ▸ family.telescopeChart⟩, onInstalled⟩

set_option maxHeartbeats 1600000 in
/-- Finish the actual compiler on the checked family with the capture
callback constructed from the source policy. The target numbering
reader uses the same written tape and the target names. -/
theorem compileWithLocatedMethods_free_from_covered_family
    (condition : MapCondition.{u}) (initial : ReachedScope ValueChart condition old next)
    (family : FormedFamily condition initial)
    {Tag : Type m} [DecidableEq Index] (policy : List (Entry locations Tag))
    (source : Materializer current printing old locations oldRequests oldProvides accepted.profiles policy)
    (sourceCaptures : oldCaptures accepted.profiles =
      resolve current printing old locations oldRequests oldProvides accepted.profiles policy source)
    (catalogue : Catalogue VarLabel)
    (oldNames nextNames : InputNames (native := current.stage.compiled.headers.interleaved) (VarLabel := VarLabel))
    (sourceNumbers : oldFinite = SignatureRepresentedFiniteNumberingReplay.reader Registry catalogue oldNames)
    (observes : ∀ position, OperandObservationReplay (environment := environment) (family.charts position).site.scope)
    (coverage : SelectedCoverage current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
      (fun position => (family.charts position).site) oldProvides policy source)
    (numbered : NumberingQueries current printing old locations oldRequests accepted.profiles oldProvides policy source catalogue oldNames nextNames)
    (fields : FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition) (reflexive : Reflexive) :
    let captures := targetCaptures current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
      (fun position => (family.charts position).site) oldProvides nextProvides policy source (fun position => observes position.val)
      coverage family.inferred
    let numbers := SignatureRepresentedFiniteNumberingReplay.reader Registry catalogue nextNames
    ∃ (shifted : AcceptedWithNumbering current next locations nextRequests nextProvides printing rfl nextReifies captures numbers)
      (compared : FormedComparison shifted.profiles),
      compileWithLocatedMethods current next locations nextRequests nextProvides printing rfl nextReifies captures numbers = some shifted ∧
        shifted.telescope = family.telescope ∧ shifted.profiles = family.profiles ∧ Nonempty (ComparisonAt shifted compared) ∧
        ∀ position, condition (compared position).scope.change := by
  dsimp only
  let atSite : FormedComparison family.profiles := fun position => (family.charts position).site
  let captures := targetCaptures current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
    atSite oldProvides nextProvides policy source (fun position => observes position.val) coverage family.inferred
  let numbers := SignatureRepresentedFiniteNumberingReplay.reader Registry catalogue nextNames
  have queries := queries_at_inferred current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
    atSite oldProvides nextProvides policy source (fun position => observes position.val) coverage catalogue oldNames nextNames
    family.inferred numbered
  rw [← sourceCaptures, ← sourceNumbers] at queries
  have domains := supported_domains_of_field_queries current printing environment external full supplier output old next locations
    oldRequests nextRequests oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition fields
  exact compileWithLocatedMethods_free_from_inference_at current printing environment external full supplier output ValueChart old next locations
    oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures captures oldFinite numbers accepted
    condition family.declared family.inferred family.charts family.admitted (domains family.profiles atSite family.admitted) queries observes reflexive

set_option maxHeartbeats 1600000 in
/-- Infer the actual target family, construct its capture callback,
and install its carried guards over the original inherited rows. -/
theorem compileWithLocatedMethods_free_admitted_covered
    (condition : MapCondition.{u}) (initial : ReachedScope ValueChart condition old next)
    (laws : SignatureAdmittedLexicalReplay.PrimitiveRules Registry environment external supplier output ValueChart CoreChart condition)
    (motive : MotiveSupport Registry environment external full supplier output condition)
    (decoded : ∀ {before after : State.{u} Value} (scope : ReachedScope ValueChart condition before after)
      (first : SignatureSurface.Term before.context russellUniverse.{u}) (shifted : SignatureSurface.Term after.context russellUniverse.{u})
      (names : shifted.name = scope.change.thenMap first.name),
      condition (SignatureFormationProductReplay.Cartesian.decoded scope.change first shifted names).map.value)
    (declared : SignatureAdmittedFormationReplay.DeclaredSupport ValueChart condition)
    (requests : SignatureAdmittedInferenceReplay.RequestOnAdmittedChart current environment external full supplier output
      ValueChart condition old next locations oldRequests nextRequests)
    {Tag : Type m} [DecidableEq Index] (policy : List (Entry locations Tag))
    (source : Materializer current printing old locations oldRequests oldProvides accepted.profiles policy)
    (sourceCaptures : oldCaptures accepted.profiles =
      resolve current printing old locations oldRequests oldProvides accepted.profiles policy source)
    (catalogue : Catalogue VarLabel)
    (oldNames nextNames : InputNames (native := current.stage.compiled.headers.interleaved) (VarLabel := VarLabel))
    (sourceNumbers : oldFinite = SignatureRepresentedFiniteNumberingReplay.reader Registry catalogue oldNames)
    (numbered : NumberingQueries current printing old locations oldRequests accepted.profiles oldProvides policy source catalogue oldNames nextNames)
    (coverage : ∀ family : FormedFamily condition initial,
      SelectedCoverage current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
        (fun position => (family.charts position).site) oldProvides policy source)
    (fields : FieldQueries current printing environment external full supplier output old next locations oldRequests nextRequests
      oldProvides oldReifies nextReifies oldCaptures oldFinite accepted condition)
    (inputs : SupportedInputs current printing environment external full supplier output ValueChart old next locations oldRequests nextRequests
      oldProvides oldReifies oldCaptures oldFinite accepted condition) (reflexive : Reflexive) :
    let numbers := SignatureRepresentedFiniteNumberingReplay.reader Registry catalogue nextNames
    ∃ (captures : ∀ (profiles : NextProfiles) position,
        Option (CapturesFor current next locations nextRequests nextProvides printing rfl profiles position))
      (shifted : AcceptedWithNumbering current next locations nextRequests nextProvides printing rfl nextReifies captures numbers)
      (compared : FormedComparison shifted.profiles),
      compileWithLocatedMethods current next locations nextRequests nextProvides printing rfl nextReifies captures numbers = some shifted ∧
        Nonempty (ComparisonAt shifted compared) ∧
        Nonempty (SignatureAdmittedFormationReplay.TelescopeChart ValueChart condition initial accepted.telescope shifted.telescope) ∧
        ∀ position, condition (compared position).scope.change := by
  dsimp only
  obtain ⟨family⟩ := recheck_admitted_formed_family current printing environment external full supplier output old next locations
    oldRequests nextRequests oldProvides oldReifies oldCaptures oldFinite accepted condition initial laws motive decoded declared requests reflexive
  let atSite : FormedComparison family.profiles := fun position => (family.charts position).site
  have observes (position : Index) : OperandObservationReplay (environment := environment) (atSite position).scope :=
    inputs family.profiles atSite position (family.admitted position)
  let captures := targetCaptures current printing old next locations oldRequests nextRequests accepted.profiles family.profiles
    atSite oldProvides nextProvides policy source (fun position => observes position.val) (coverage family) family.inferred
  obtain ⟨shifted, compared, compiled, exactTelescope, _, models, onInstalled⟩ :=
    compileWithLocatedMethods_free_from_covered_family current printing environment external full supplier output old next locations
      oldRequests nextRequests oldProvides nextProvides oldReifies nextReifies oldCaptures oldFinite accepted condition initial family policy
      source sourceCaptures catalogue oldNames nextNames sourceNumbers observes (coverage family) numbered fields reflexive
  exact ⟨captures, shifted, compared, compiled, models, ⟨exactTelescope.symm ▸ family.telescopeChart⟩, onInstalled⟩

set_option hygiene false in
local notation "SelfComparison" => selfComparison (SourceSites accepted.profiles) accepted.installed current.rows
set_option hygiene false in
local notation "Identity" => RowImage.Strict.id (accepted.installed.freeRows current.rows)

/-- The identity rerun of an already accepted public program returns
the original installation. Its free comparison is the strict identity
on the original native and generated rows. -/
theorem compileWithLocatedMethods_free_identity :
    compileWithLocatedMethods current old locations oldRequests oldProvides printing rfl oldReifies oldCaptures oldFinite = some accepted ∧
      (SelfComparison).free.forward = (Identity) ∧ (SelfComparison).free.backward = (Identity) :=
  ⟨compileWithLocatedMethods_replay_numbered current old locations oldRequests oldProvides printing rfl
      oldReifies oldCaptures oldFinite accepted,
    self_forward (SourceSites accepted.profiles) accepted.installed current.rows,
    self_backward (SourceSites accepted.profiles) accepted.installed current.rows⟩

end

end NatCubical.Glue.Sections.SignaturePublicCompilerReindex
