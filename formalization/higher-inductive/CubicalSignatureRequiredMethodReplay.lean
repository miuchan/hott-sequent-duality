import CubicalSignatureRepresentedFiniteNumberingReplay
import CubicalSignatureRepresentedMethodCapturePolicy
import CubicalSignatureProfileMethodCaptureReplay

namespace NatCubical.Glue.Sections.SignatureRequiredMethodReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor closureMethodReader)
open SignatureOutputGeneratedGuardDriver (basedReaders)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputations (HasFiniteCall NoFiniteCall)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)
open SignatureSignedGuardReindex (betaAddress)
open SignatureLocatedFrameReindex (profileFrame)
open SignatureLocatedExecutionReindex (NumberingsAgree locatedReader_reply_of_entries)
open SignatureRepresentedClosureReindex (closureMethodReader_reply_of_entries)
open SignatureLocatedReaderReplay (RawReplay methodReader_replay_required)
open SignatureMethodCaptureReindex (CaptureAgreement entriesAt_exact)
open SignatureRepresentedFiniteNumberingReplay (Catalogue InputNames FrameLookups reader numberingsAgree_of_noFiniteCall
  numberingsAgree_of_catalogue)
open SignatureRepresentedMethodCapturePolicy (Entry Materializer CoversAt lookup resolve availability_at captureAgreement_of_hits_at)
open SignatureFormedValueReplay (ValueChart)
open SignatureProfileMethodCaptureReplay (BindingAt materializeTransported materializeTransported_matches
  capturesAgree_materializeTransported availability_of_policy_transport)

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
  {output : SignatureCompleteTerms.OutputReader environment Value} {agrees : ValueRelation.{u}}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Place" state:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations position

variable (oldRequests : ∀ position (found : Place old position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : Place next position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))
  (oldProvides : ∀ position (found : Place old position), (oldRequests position found).ProvidesInputs)
  (nextProvides : ∀ position (found : Place next position), (nextRequests position found).ProvidesInputs)
  (oldCaptures : ∀ position, Option (CapturesFor current old locations oldRequests oldProvides printing rfl original position))
  (nextCaptures : ∀ position, Option (CapturesFor current next locations nextRequests nextProvides printing rfl shifted position))
  (oldFinite nextFinite : FiniteNumberingReader Registry)

set_option hygiene false in
local notation "FirstSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "TargetSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Route" => betaAddress (FirstSites) (TargetSites) (fun position => (compared position).allocation)
set_option hygiene false in
local notation "FirstBased" => basedReaders current old locations oldRequests original printing rfl
set_option hygiene false in
local notation "TargetBased" => basedReaders current next locations nextRequests shifted printing rfl
set_option hygiene false in
local notation "FirstPrevious" => SignatureOutputRepresentedMethodDriver.methodReader current old locations
  oldRequests oldProvides printing rfl original oldCaptures
set_option hygiene false in
local notation "Gate" position:arg => NoFiniteCall (generatedPair (FirstSites) position).method
set_option hygiene false in
local notation "Fallback" position:arg => ((FirstPrevious).onlyWhen (fun pos => Gate pos)).read position = none

/-- The capture and numbering conditions follow the original reader's
gate and the branches selected by its actual option results. -/
structure Queries : Prop where
  availability : ∀ position : BetaSites (FirstSites), Gate position → (FirstBased).read position = none →
    (oldCaptures position).isSome = (nextCaptures ((Route) position)).isSome
  captures : ∀ position : BetaSites (FirstSites),
    (Gate position ∧ (FirstBased).read position = none) ∨ Fallback position →
      CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides position (oldCaptures position) (nextCaptures ((Route) position))
  numbering : ∀ position : BetaSites (FirstSites), Fallback position → HasFiniteCall (generatedPair (FirstSites) position).method →
    NumberingsAgree printing (profileFrame current printing old locations oldRequests original position) oldFinite nextFinite

set_option maxHeartbeats 1300000 in
/-- Re-run the public method reader without asking for any capture
or numbering at a native branch whose earlier reader already succeeds. -/
def methodReader_replay
    (queries : Queries current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite) :
    RawReplay
      (SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests oldProvides
        printing rfl original oldCaptures oldFinite)
      (SignatureOutputLocatedMethodDriver.methodReader current next locations nextRequests nextProvides
        printing rfl shifted nextCaptures nextFinite) (Route) := by
  let locals := SignatureRetainedMethodReindex.localMethodReader_reindex current printing old next locations
    oldRequests nextRequests original shifted compared
  let direct := SignatureInheritedDirectReindex.inheritedMethodReader_reindex current printing old next locations
    oldRequests nextRequests original shifted compared
  let nested := SignatureInheritedNestedReindex.nestedMethodReader_replay current printing old next locations
    oldRequests nextRequests original shifted compared
  let based := SignatureDirectBasedMethodReindex.basedMethodReader_reindex current printing old next locations
    oldRequests nextRequests original shifted compared
  let first : RawReplay (FirstBased) (TargetBased) (Route) := ((locals.orElse direct).orElse nested).orElse based
  refine methodReader_replay_required current old next locations oldRequests nextRequests original shifted oldProvides nextProvides
    printing rfl oldCaptures nextCaptures oldFinite nextFinite (fun position => (compared position).allocation) ?_ ?_
  · intro position clean
    exact RawReplay.replyOrElseOfMissing position (first position) fun missing =>
      closureMethodReader_reply_of_entries current printing old next locations oldRequests nextRequests original shifted
        oldProvides nextProvides oldCaptures nextCaptures compared position (queries.availability position clean missing)
        (entriesAt_exact current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
          position (oldCaptures position) (nextCaptures ((Route) position)) (queries.captures position (.inl ⟨clean, missing⟩)))
  · intro position fallback
    let frame := profileFrame current printing old locations oldRequests original position
    have numbers : NumberingsAgree printing frame oldFinite nextFinite := by
      by_cases finite : HasFiniteCall (generatedPair (FirstSites) position).method
      · exact queries.numbering position fallback finite
      · exact numberingsAgree_of_noFiniteCall printing frame oldFinite nextFinite finite
    exact locatedReader_reply_of_entries current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite position
      (entriesAt_exact current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
        position (oldCaptures position) (nextCaptures ((Route) position)) (queries.captures position (.inr fallback))) numbers

section WrittenPolicies

variable {Tag : Type m} [DecidableEq Index] (policy : List (Entry locations Tag))
  (oldMaterialize : Materializer current printing old locations oldRequests oldProvides original policy)
  (nextMaterialize : Materializer current printing next locations nextRequests nextProvides shifted policy)
  (catalogue : Catalogue VarLabel)
  (oldNames nextNames : InputNames (native := current.stage.compiled.headers.interleaved) (VarLabel := VarLabel))

set_option hygiene false in
local notation "OldResolved" => resolve current printing old locations oldRequests oldProvides original policy oldMaterialize
set_option hygiene false in
local notation "NextResolved" => resolve current printing next locations nextRequests nextProvides shifted policy nextMaterialize
set_option hygiene false in
local notation "ResolvedPrevious" => SignatureOutputRepresentedMethodDriver.methodReader current old locations
  oldRequests oldProvides printing rfl original (OldResolved)
set_option hygiene false in
local notation "ResolvedFallback" position:arg => ((ResolvedPrevious).onlyWhen (fun pos => Gate pos)).read position = none

/-- The written capture table and numbering tape resolve the public
method queries, with semantic capture evidence only at selected hits. -/
theorem queries_of_policies
    (covered : ∀ position : BetaSites (FirstSites), Gate position → (FirstBased).read position = none →
      CoversAt current printing old locations oldRequests oldProvides original policy oldMaterialize position ∧
      CoversAt current printing next locations nextRequests nextProvides shifted policy nextMaterialize ((Route) position))
    (captured : ∀ position : BetaSites (FirstSites),
      (Gate position ∧ (FirstBased).read position = none) ∨ ResolvedFallback position →
      ∀ (entry : Entry locations Tag) (first : lookup policy position.val = some entry)
        (target : lookup policy ((Route) position).val = some entry),
        CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
          oldProvides nextProvides position (oldMaterialize position entry first) (nextMaterialize ((Route) position) entry target))
    (numbered : ∀ position : BetaSites (FirstSites), ResolvedFallback position → HasFiniteCall (generatedPair (FirstSites) position).method →
      FrameLookups printing (profileFrame current printing old locations oldRequests original position) catalogue oldNames nextNames) :
    Queries current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
      (OldResolved) (NextResolved) (reader Registry catalogue oldNames) (reader Registry catalogue nextNames) where
  availability := by
    intro position clean missing
    obtain ⟨first, target⟩ := covered position clean missing
    exact availability_at current printing old locations oldRequests oldProvides original policy oldMaterialize
      next nextRequests nextProvides shifted nextMaterialize compared position first target
  captures := by
    intro position visited
    exact captureAgreement_of_hits_at current printing old locations oldRequests oldProvides original policy oldMaterialize
      next nextRequests nextProvides shifted nextMaterialize compared position (captured position visited)
  numbering := by
    intro position fallback finite
    exact numberingsAgree_of_catalogue printing _ catalogue oldNames nextNames (numbered position fallback finite)

variable (native : ∀ position, SiteReplay current environment external full supplier output ValueChart
    old next locations oldRequests nextRequests (original position) (shifted position))
  (bindings : ∀ (position : BetaSites (FirstSites)) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry)
    (captured : CapturesFor current old locations oldRequests oldProvides printing rfl original position),
    oldMaterialize position entry found = some captured →
      BindingAt current printing old next locations oldRequests nextRequests original shifted native oldProvides nextProvides position captured)

set_option hygiene false in
local notation "Transported" => materializeTransported current printing old next locations oldRequests nextRequests original shifted native
  oldProvides nextProvides policy oldMaterialize bindings
set_option hygiene false in
local notation "TransportedResolve" => resolve current printing next locations nextRequests nextProvides shifted policy (Transported)

/-- Construct the target capture reader from the original written
policy and semantic replay of the actual chosen captured bindings. -/
theorem queries_of_transported_policy
    (numbered : ∀ position : BetaSites (FirstSites), ResolvedFallback position → HasFiniteCall (generatedPair (FirstSites) position).method →
      FrameLookups printing (profileFrame current printing old locations oldRequests original position) catalogue oldNames nextNames) :
    Queries current printing old next locations oldRequests nextRequests original shifted native oldProvides nextProvides
      (OldResolved) (TransportedResolve) (reader Registry catalogue oldNames) (reader Registry catalogue nextNames) where
  availability := by
    intro position _ _
    exact availability_of_policy_transport current printing old next locations oldRequests nextRequests original shifted native
      oldProvides nextProvides policy oldMaterialize (Transported) bindings
      (materializeTransported_matches current printing old next locations oldRequests nextRequests original shifted native
        oldProvides nextProvides policy oldMaterialize bindings) position
  captures := by
    intro position _
    exact capturesAgree_materializeTransported current printing old next locations oldRequests nextRequests original shifted native
      oldProvides nextProvides policy oldMaterialize bindings position
  numbering := by
    intro position fallback finite
    exact numberingsAgree_of_catalogue printing _ catalogue oldNames nextNames (numbered position fallback finite)

end WrittenPolicies

end
end NatCubical.Glue.Sections.SignatureRequiredMethodReplay
