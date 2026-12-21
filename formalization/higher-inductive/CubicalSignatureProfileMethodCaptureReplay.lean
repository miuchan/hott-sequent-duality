import CubicalSignatureFormedMethodCaptureReplay
import CubicalSignatureRepresentedMethodCapturePolicy

namespace NatCubical.Glue.Sections.SignatureProfileMethodCaptureReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputInferredSites (Request)
open SignatureOutputClosureMethods (CapturesAt)
open SignatureMethodCaptureReindex (functionsAt CaptureAgreement CapturesAgree)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureGeneratedComputations
open SignatureNestedInheritedOperands (localTable lexicalTuple)
open SignatureSymbolicClosures (Closure)
open SignatureFormedMethodCaptureReplay (carryClosure carryFunctions_exact transportCaptures transportCaptures_functionsAt)

universe m u b

noncomputable section

section Selected

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {old next : State.{u} Value} {occurrence nextOccurrence : Occurrence (Registry)}

set_option hygiene false in
local notation "Reading" state:arg source:arg => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output (state).locals source

variable (first : Reading old occurrence) (shifted : Reading next nextOccurrence)
  {oldRequest : Request sorts X VarLabel old first} {nextRequest : Request sorts X VarLabel next shifted}
  (oldChecked : oldRequest.Checked) (nextChecked : nextRequest.Checked)
  (oldSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (oldPosition : BetaSites oldSites) (nextPosition : BetaSites nextSites)
  (oldSite : oldSites oldPosition.val = oldChecked.site) (nextSite : nextSites nextPosition.val = nextChecked.site)
  (oldSpelling : NamesAtBeta (Token := Token) (withCompanions oldSites) (generatedPair oldSites oldPosition))
  (nextSpelling : NamesAtBeta (Token := Token) (withCompanions nextSites) (generatedPair nextSites nextPosition))
  (oldProvides : oldRequest.ProvidesInputs) (nextProvides : nextRequest.ProvidesInputs)

set_option hygiene false in
local notation "Caller" family:arg position:arg =>
  (((Allocated.appendedHeader (Token := Token) (withCompanions family) (Before)).signature.head
    (Allocated.appendedOp (withCompanions family) (Before) (generatedPair family position).beta)).inputs.scope)
set_option hygiene false in
local notation "OldNames" => variables earlier (withCompanions oldSites) (generatedPair oldSites oldPosition) oldSpelling
set_option hygiene false in
local notation "NextNames" => variables earlier (withCompanions nextSites) (generatedPair nextSites nextPosition) nextSpelling
set_option hygiene false in
local notation "OldLocals" => localTable printing oldChecked oldSites oldPosition oldSite oldSpelling
set_option hygiene false in
local notation "NextLocals" => localTable printing nextChecked nextSites nextPosition nextSite nextSpelling
set_option hygiene false in
local notation "OldTuple" => lexicalTuple printing oldChecked oldSites oldPosition oldSite oldProvides
set_option hygiene false in
local notation "NextTuple" => lexicalTuple printing nextChecked nextSites nextPosition nextSite nextProvides
set_option hygiene false in
local notation "OldCaptures" =>
  CapturesAt printing oldSites oldPosition oldSpelling first oldChecked oldSite oldProvides
set_option hygiene false in
local notation "NextCaptures" =>
  CapturesAt printing nextSites nextPosition nextSpelling shifted nextChecked nextSite nextProvides
set_option hygiene false in
local notation "OldFunctions" captures:arg =>
  functionsAt printing first oldChecked oldSites oldPosition oldSite oldSpelling oldProvides captures
set_option hygiene false in
local notation "NewFunctions" captures:arg =>
  functionsAt printing shifted nextChecked nextSites nextPosition nextSite nextSpelling nextProvides captures

variable (scope : ScopeMap ValueChart old next)
  (scopes : Caller oldSites oldPosition = Caller nextSites nextPosition)
  (names : HEq (OldNames) (NextNames))
  (locals : HEq (OldLocals) (NextLocals))
  (original : OldCaptures)

/-- The semantic premise is needed only at a named capture that is
actually present at an omitted lexical slot. -/
def BindingReplay : Prop :=
  ∀ (index : Nat) (closure : Closure (Before) (OldNames)) {before : Value old.context} {after : Value next.context},
    (OldLocals)[index]? = some none →
    (OldFunctions (some original)) index = some closure →
    old.locals[index]? = some before → next.locals[index]? = some after →
    ValueChart scope.change before after →
    Closure.Interprets (Before) (OldNames) environment external old.context (OldTuple) closure before →
    Closure.Interprets (Before) (NextNames) environment external next.context (NextTuple)
      (carryClosure scopes names closure) after

variable (replay : BindingReplay printing first shifted oldChecked nextChecked oldSites nextSites oldPosition nextPosition
  oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names original)

include locals replay in
/-- Rebuild the checked target record and retain the exact selected
symbolic function at every address. -/
def transportSelected (sameSource : occurrence = nextOccurrence) :
    {target : NextCaptures // ∀ index, HEq ((OldFunctions (some original)) index)
      ((NewFunctions (some target)) index)} := by
  cases sameSource
  cases first with
  | elimination first =>
    cases shifted with
    | elimination next =>
      exact ⟨PUnit.unit, fun index => carryFunctions_exact scopes names
        (none : Option (Closure (Before) (OldNames)))⟩
  | computation oldBeta =>
    cases shifted with
    | computation nextBeta =>
      let target := transportCaptures printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites oldPosition
        nextPosition oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names locals original replay
      exact ⟨target, transportCaptures_functionsAt printing oldBeta nextBeta oldChecked nextChecked oldSites nextSites
        oldPosition nextPosition oldSite nextSite oldSpelling nextSpelling oldProvides nextProvides scope scopes names locals
        original replay⟩

end Selected

section Profiles

open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputGuardAssembly (spellings)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureMethodCaptureReindex (variables_exact betaArity_exact localTable_exact)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw (Registry)))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" state:arg pos:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations pos

variable (oldRequests : ∀ position (found : Reached old position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : Reached next position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output ValueChart old next locations
    oldRequests nextRequests (original position) (shifted position))
  (oldProvides : ∀ position (found : Reached old position), (oldRequests position found).ProvidesInputs)
  (nextProvides : ∀ position (found : Reached next position), (nextRequests position found).ProvidesInputs)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun i => (compared i).allocation
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Agreement)
set_option hygiene false in
local notation "OldSpelling" pos:arg => spellings (Token := Token)
  (fun i => (original i).1.val.1) (fun i => (original i).1.val.2)
  (fun i => oldRequests i (original i).1) (fun i => (original i).2) pos
set_option hygiene false in
local notation "NextSpelling" pos:arg => spellings (Token := Token)
  (fun i => (shifted i).1.val.1) (fun i => (shifted i).1.val.2)
  (fun i => nextRequests i (shifted i).1) (fun i => (shifted i).2) pos
set_option hygiene false in
local notation "OldCapture" pos:arg => CapturesFor current old locations oldRequests oldProvides printing rfl original pos
set_option hygiene false in
local notation "NextCapture" pos:arg => CapturesFor current next locations nextRequests nextProvides printing rfl shifted pos

variable (position : BetaSites (OldSites))

set_option hygiene false in
local notation "Moved" => (Route) position
set_option hygiene false in
local notation "OldRead" => (original position.val).1.val.2
set_option hygiene false in
local notation "NewRead" => (shifted (Moved).val).1.val.2
set_option hygiene false in
local notation "OldCheck" => (original position.val).2
set_option hygiene false in
local notation "NewCheck" => (shifted (Moved).val).2
set_option hygiene false in
local notation "OldInput" => oldProvides position.val (original position.val).1
set_option hygiene false in
local notation "NewInput" => nextProvides (Moved).val (shifted (Moved).val).1

/-- Compare exactly the lexical contexts reached at the two selected
beta sites, after identifying their original declaration address. -/
def scopeAt : ScopeMap ValueChart (original position.val).1.val.1 (shifted (Moved).val).1.val.1 :=
  cast (congrArg (fun index => ScopeMap ValueChart (original position.val).1.val.1 (shifted index).1.val.1)
    (betaAddress_val (OldSites) (NextSites) (Agreement) position).symm) (compared position.val).scope

set_option hygiene false in
local notation "ScopeAt" => scopeAt current printing old next locations oldRequests nextRequests original shifted compared position
set_option hygiene false in
local notation "ScopesAt" => congrArg Arity.scope
  (betaArity_exact current printing old next locations oldRequests nextRequests original shifted compared position)
set_option hygiene false in
local notation "NamesAt" => (variables_exact current printing old next locations oldRequests nextRequests
  original shifted compared position).1
set_option hygiene false in
local notation "LocalsAt" => localTable_exact current printing old next locations oldRequests nextRequests
  original shifted compared position

/-- Only semantic interpretations of the old selected functions at
actual capture holes need comparing. Slot numbering, native erasures,
and the written symbolic function all come from the checked profiles. -/
def BindingAt (captured : OldCapture position) : Prop :=
  BindingReplay printing (OldRead) (NewRead) (OldCheck) (NewCheck) (OldSites) (NextSites)
    position (Moved) rfl rfl (OldSpelling position) (NextSpelling (Moved)) (OldInput) (NewInput)
    (ScopeAt) (ScopesAt) (NamesAt) captured

variable (captured : OldCapture position)
  (binding : BindingAt current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position captured)

private def transported :=
  transportSelected printing (OldRead) (NewRead) (OldCheck) (NewCheck) (OldSites) (NextSites)
    position (Moved) rfl rfl (OldSpelling position) (NextSpelling (Moved)) (OldInput) (NewInput)
    (ScopeAt) (ScopesAt) (NamesAt) (LocalsAt) captured binding
    (congrArg (fun index => (locations index).source) (betaAddress_val (OldSites) (NextSites) (Agreement) position).symm)

/-- Rebuild the actual public capture packet at the target beta site. -/
def transportAt : NextCapture (Moved) :=
  (transported current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position captured binding).val

/-- The newly built target packet agrees on every function the
actual method stack can use. -/
theorem transportAt_agreement :
    CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position (some captured)
      (some (transportAt current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides position captured binding)) :=
  ⟨fun index _ => (transported current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position captured binding).property index⟩

section Optional

open SignatureMethodCaptureReindex (captureAgreement_none)

variable (packet : Option (OldCapture position))
  (selectedBindings : ∀ captured, packet = some captured →
    BindingAt current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position captured)

/-- Select the target packet only on a genuine original option hit.
A declined represented branch still declines. -/
def transportOption : Option (NextCapture (Moved)) :=
  packet.attach.map fun hit => transportAt current printing old next locations oldRequests nextRequests
    original shifted compared oldProvides nextProvides position hit.val (selectedBindings hit.val hit.property)

theorem transportOption_present :
    (transportOption current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position packet selectedBindings).isSome = packet.isSome := by
  unfold transportOption
  rw [Option.isSome_map, Option.isSome_attach]

theorem transportOption_agreement :
    CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position packet (transportOption current printing old next locations oldRequests
        nextRequests original shifted compared oldProvides nextProvides position packet selectedBindings) := by
  cases packet with
  | none =>
    exact captureAgreement_none current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position
  | some captured =>
    exact transportAt_agreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position captured (selectedBindings captured rfl)

end Optional

section Policy

open SignatureRepresentedMethodCapturePolicy (Entry lookup Materializer resolve resolve_hit resolve_declines)

variable {Tag : Type b} [DecidableEq Index] (policy : List (Entry locations Tag))
  (oldMaterialize : Materializer current printing old locations oldRequests oldProvides original policy)
  (newMaterialize : Materializer current printing next locations nextRequests nextProvides shifted policy)

variable (selectedBindings : ∀ (position : BetaSites (OldSites)) (entry : Entry locations Tag)
  (found : lookup policy position.val = some entry) (captured : OldCapture position),
  oldMaterialize position entry found = some captured →
  BindingAt current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position captured)

set_option hygiene false in
local notation "OldResolve" => resolve current printing old locations oldRequests oldProvides original policy oldMaterialize
set_option hygiene false in
local notation "NewResolve" => resolve current printing next locations nextRequests nextProvides shifted policy newMaterialize

/-- An actual target hit with the transported payload supplies the
precise capture comparison used by the located reader. -/
theorem captureAgreement_of_hits_at (position : BetaSites (OldSites)) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry) (nextFound : lookup policy ((Route) position).val = some entry)
    (captured : OldCapture position)
    (accepted : oldMaterialize position entry found = some captured)
    (replayed : newMaterialize ((Route) position) entry nextFound =
      some (transportAt current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides position captured (selectedBindings position entry found captured accepted))) :
    CaptureAgreement current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position (oldMaterialize position entry found) (newMaterialize ((Route) position) entry nextFound) := by
  rw [accepted, replayed]
  exact transportAt_agreement current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides position captured (selectedBindings position entry found captured accepted)

/-- This checks the options returned by the actual tag materializers.
Only a selected tag with an actual represented payload uses the
semantic binding replay. -/
def MaterializersMatch : Prop :=
  ∀ (position : BetaSites (OldSites)) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry) (nextFound : lookup policy ((Route) position).val = some entry),
    newMaterialize ((Route) position) entry nextFound =
      transportOption current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides position (oldMaterialize position entry found) (selectedBindings position entry found)

variable (materializersMatch : MaterializersMatch current printing old next locations oldRequests nextRequests original shifted compared
  oldProvides nextProvides policy oldMaterialize newMaterialize selectedBindings)

include materializersMatch in
theorem capturesAgree_of_policy_transport :
    CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides (OldResolve) (NewResolve) := by
  apply SignatureRepresentedMethodCapturePolicy.capturesAgree_of_hits
  intro pos entry found nextFound
  rw [materializersMatch pos entry found nextFound]
  exact transportOption_agreement current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides pos (oldMaterialize pos entry found) (selectedBindings pos entry found)

include materializersMatch in
theorem availability_of_policy_transport (position : BetaSites (OldSites)) :
    ((OldResolve) position).isSome = ((NewResolve) ((Route) position)).isSome := by
  have hitsAgree := SignatureRepresentedMethodCapturePolicy.lookup_moved current printing old locations oldRequests original policy
    next nextRequests shifted compared position
  cases found : lookup policy position.val with
  | none =>
    have moved : lookup policy ((Route) position).val = none := hitsAgree.trans found
    rw [resolve_declines current printing old locations oldRequests oldProvides original policy oldMaterialize position found,
      resolve_declines current printing next locations nextRequests nextProvides shifted policy newMaterialize ((Route) position) moved]
    rfl
  | some entry =>
    have moved : lookup policy ((Route) position).val = some entry := hitsAgree.trans found
    rw [resolve_hit current printing old locations oldRequests oldProvides original policy oldMaterialize position found,
      resolve_hit current printing next locations nextRequests nextProvides shifted policy newMaterialize ((Route) position) moved,
      materializersMatch position entry found moved]
    exact (transportOption_present current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position (oldMaterialize position entry found) (selectedBindings position entry found)).symm

private def previous (target : BetaSites (NextSites)) : BetaSites (OldSites) :=
  ⟨target.val, (congrArg Occurrence.IsBeta ((Agreement) target.val).source).mpr target.property⟩

omit [DecidableEq Index] in
private theorem route_previous (target : BetaSites (NextSites)) :
    (Route) (previous current printing old next locations oldRequests nextRequests original shifted compared target) = target :=
  Subtype.ext (betaAddress_val (OldSites) (NextSites) (Agreement)
    (previous current printing old next locations oldRequests nextRequests original shifted compared target))

omit [DecidableEq Index] in
private theorem previous_route (position : BetaSites (OldSites)) :
    previous current printing old next locations oldRequests nextRequests original shifted compared ((Route) position) = position :=
  Subtype.ext (betaAddress_val (OldSites) (NextSites) (Agreement) position)

private def materializeFrom (position : BetaSites (OldSites)) (target : BetaSites (NextSites))
    (address : (Route) position = target) (entry : Entry locations Tag)
    (found : lookup policy position.val = some entry) : Option (NextCapture target) :=
  cast (congrArg (fun site => Option (NextCapture site)) address)
    (transportOption current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides position (oldMaterialize position entry found) (selectedBindings position entry found))

/-- Construct the target tag materializer directly from the accepted
source options and semantic replay of their actual bindings. -/
def materializeTransported : Materializer current printing next locations nextRequests nextProvides shifted policy :=
  fun target entry found =>
    materializeFrom current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides policy oldMaterialize selectedBindings
      (previous current printing old next locations oldRequests nextRequests original shifted compared target) target
      (route_previous current printing old next locations oldRequests nextRequests original shifted compared target) entry found

theorem materializeTransported_matches :
    MaterializersMatch current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides policy oldMaterialize
      (materializeTransported current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides policy oldMaterialize selectedBindings) selectedBindings := by
  intro position entry found nextFound
  let target := (Route) position
  have compare (prior : BetaSites (OldSites)) (same : prior = position) (h : (Route) prior = target)
      (looked : lookup policy prior.val = some entry) :
      materializeFrom current printing old next locations oldRequests nextRequests original shifted compared
        oldProvides nextProvides policy oldMaterialize selectedBindings prior target h entry looked =
        transportOption current printing old next locations oldRequests nextRequests original shifted compared
          oldProvides nextProvides position (oldMaterialize position entry found) (selectedBindings position entry found) := by
    cases same
    rfl
  exact compare (previous current printing old next locations oldRequests nextRequests original shifted compared target)
    (previous_route current printing old next locations oldRequests nextRequests original shifted compared position)
    (route_previous current printing old next locations oldRequests nextRequests original shifted compared target) nextFound


/-- The constructed target materializer preserves the public capture
stack at every tag query. -/
theorem capturesAgree_materializeTransported :
    CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared oldProvides nextProvides
      (OldResolve)
      (resolve current printing next locations nextRequests nextProvides shifted policy
        (materializeTransported current printing old next locations oldRequests nextRequests original shifted compared
          oldProvides nextProvides policy oldMaterialize selectedBindings)) :=
  capturesAgree_of_policy_transport current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides policy oldMaterialize _ selectedBindings
    (materializeTransported_matches current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides policy oldMaterialize selectedBindings)


end Policy

end Profiles

end

end NatCubical.Glue.Sections.SignatureProfileMethodCaptureReplay
