import CubicalSignatureClosureProfileValuation
import CubicalSignatureRequiredMethodReplay
import CubicalSignatureReplayAdmission
import CubicalSignatureInferredProfilePolicy

namespace NatCubical.Glue.Sections.SignatureCoveredMethodReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites inferAll)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputations (HasFiniteCall NoFiniteCall)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureRepresentedMethodCapturePolicy (Entry Materializer lookup resolve)
open SignatureRepresentedFiniteNumberingReplay (Catalogue InputNames FrameLookups reader)
open SignatureLocatedFrameReindex (profileFrame)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureReplayAdmission (MapCondition)
open SignatureOutputInferredSites.Request.Pullback (OperandObservationReplay)
open SignatureProfileMethodCaptureReplay (BindingAt scopeAt materializeTransported)
open SignatureOperationalClosureNaturality (Coverage)
open SignatureRequiredMethodReplay (Queries queries_of_transported_policy)
open SignatureInferredProfilePolicy (liftCaptures liftCaptures_exact)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token) (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Place" state:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations position

variable (oldRequests : ∀ position (found : Place old position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : Place next position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output ValueChart
    old next locations oldRequests nextRequests (original position) (shifted position))
  (oldProvides : ∀ position (found : Place old position), (oldRequests position found).ProvidesInputs)
  (nextProvides : ∀ position (found : Place next position), (nextRequests position found).ProvidesInputs)
  {Tag : Type m} [DecidableEq Index] (policy : List (Entry locations Tag))
  (source : Materializer current printing old locations oldRequests oldProvides original policy)

set_option hygiene false in
local notation "FirstSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "SourceCapture" position:arg => CapturesFor current old locations oldRequests oldProvides printing rfl original position
set_option hygiene false in
local notation "ReachedMap" position:arg => (scopeAt current printing old next locations oldRequests nextRequests original shifted compared position).change

/-- Only a tag that was selected and returned an actual capture
invokes semantic coverage at the reached beta scope. -/
def SelectedCoverage : Prop :=
  ∀ (position : BetaSites (FirstSites)) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry) (captured : SourceCapture position),
    source position entry found = some captured →
      Coverage current.stage.compiled.headers environment environment external external (ReachedMap position)

omit [DecidableEq Index] in
/-- The actual beta address only changes the proof of membership in
the inferred family. Admission moves with the exact reached map. -/
theorem scopeAt_admitted (condition : MapCondition.{u}) (position : BetaSites (FirstSites))
    (admitted : condition (compared position.val).scope.change) : condition (ReachedMap position) := by
  have move (index : Index) (same : position.val = index) :
      condition ((cast (congrArg (fun site => ScopeMap ValueChart (original position.val).1.val.1 (shifted site).1.val.1) same)
        (compared position.val).scope).change) := by
    cases same
    exact admitted
  exact move _ (betaAddress_val (FirstSites) (sites current next locations nextRequests shifted)
    (fun index => (compared index).allocation) position).symm

theorem selected_coverage_of_admitted_sites (condition : MapCondition.{u})
    (admitted : ∀ position, condition (compared position).scope.change)
    (atBeta : ∀ position : BetaSites (FirstSites), condition (ReachedMap position) →
      Coverage current.stage.compiled.headers environment environment external external (ReachedMap position)) :
    SelectedCoverage current printing old next locations oldRequests nextRequests original shifted compared oldProvides policy source := by
  intro position _ _ _ _
  exact atBeta position (scopeAt_admitted current printing old next locations oldRequests nextRequests original shifted compared
    condition position (admitted position.val))

variable (observes : ∀ position : BetaSites (FirstSites),
    OperandObservationReplay (environment := environment) (compared position.val).scope)
  (coverage : SelectedCoverage current printing old next locations oldRequests nextRequests original shifted compared oldProvides policy source)

include observes coverage in
theorem bindings_of_coverage (position : BetaSites (FirstSites)) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry) (captured : SourceCapture position)
    (selected : source position entry found = some captured) :
    BindingAt current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides position captured :=
  SignatureClosureProfileValuation.BindingAt.of_coverage current printing old next locations oldRequests nextRequests original shifted
    compared oldProvides nextProvides position captured (observes position) (coverage position entry found captured selected)

set_option hygiene false in
local notation "Bindings" => bindings_of_coverage current printing old next locations oldRequests nextRequests original shifted compared
  oldProvides nextProvides policy source observes coverage

/-- Build the actual target capture reader using native coverage and
the retained valuation obtained from the two real input reads. -/
def targetMaterializer : Materializer current printing next locations nextRequests nextProvides shifted policy :=
  materializeTransported current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides policy source (Bindings)

variable (catalogue : Catalogue VarLabel)
  (oldNames nextNames : InputNames (native := current.stage.compiled.headers.interleaved) (VarLabel := VarLabel))

set_option hygiene false in
local notation "OldResolved" => resolve current printing old locations oldRequests oldProvides original policy source
set_option hygiene false in
local notation "NextResolved" => resolve current printing next locations nextRequests nextProvides shifted policy
  (targetMaterializer current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides policy source observes coverage)
set_option hygiene false in
local notation "Previous" => SignatureOutputRepresentedMethodDriver.methodReader current old locations oldRequests
  oldProvides printing rfl original (OldResolved)

/-- Compare only the finite tapes queried by the actual fallback. -/
def NumberingQueries : Prop :=
  ∀ position : BetaSites (FirstSites),
    ((Previous).onlyWhen (fun pos => NoFiniteCall (generatedPair (FirstSites) pos).method)).read position = none →
    HasFiniteCall (generatedPair (FirstSites) position).method →
    FrameLookups printing (profileFrame current printing old locations oldRequests original position) catalogue oldNames nextNames

include observes coverage in
/-- The actual reader proof uses covered captures and the written
numbering tape at the finite calls reached by its fallback. -/
theorem queries_of_coverage
    (numbered : NumberingQueries current printing old locations oldRequests original oldProvides policy source catalogue oldNames nextNames) :
    Queries current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
      (OldResolved) (NextResolved) (reader Registry catalogue oldNames) (reader Registry catalogue nextNames) :=
  queries_of_transported_policy current printing old next locations oldRequests nextRequests original shifted oldProvides nextProvides
    policy source catalogue oldNames nextNames compared (Bindings) numbered

/-- The compiler's dependent callback uses the capture materializer
constructed at its actual inferred profiles. -/
def targetCaptures (inferred : inferAll current next locations nextRequests = some shifted)
    (profiles : Profiles current next locations nextRequests) (position : BetaSites (sites current next locations nextRequests profiles)) :
    Option (CapturesFor current next locations nextRequests nextProvides printing rfl profiles position) :=
  liftCaptures current next locations nextRequests inferred nextProvides printing rfl (NextResolved) profiles position

theorem targetCaptures_exact (inferred : inferAll current next locations nextRequests = some shifted) :
    targetCaptures current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
      policy source observes coverage inferred shifted = (NextResolved) :=
  liftCaptures_exact current next locations nextRequests inferred nextProvides printing rfl (NextResolved)

theorem queries_at_inferred
    (inferred : inferAll current next locations nextRequests = some shifted)
    (numbered : NumberingQueries current printing old locations oldRequests original oldProvides policy source catalogue oldNames nextNames) :
    Queries current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
      (OldResolved) (targetCaptures current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides policy source observes coverage inferred shifted)
      (reader Registry catalogue oldNames) (reader Registry catalogue nextNames) := by
  rw [targetCaptures_exact]
  exact queries_of_coverage current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides policy source observes coverage catalogue oldNames nextNames numbered

end
end NatCubical.Glue.Sections.SignatureCoveredMethodReplay
