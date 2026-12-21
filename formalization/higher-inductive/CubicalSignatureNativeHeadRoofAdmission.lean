import CubicalSignatureNativeLoweredRoofCompilation
import CubicalSignatureNativeGuardedEndpointRoofLifting
import CubicalSignatureNativeGuardedCompatibleRoofInitiality
import CubicalSignatureNativeGuardedCompletedRoofContraction
import CubicalSignatureNativeGuardedStationaryJointKan
import CubicalSignatureNativeGuardedMarkedCentreChange
import CubicalSignatureNativeCodeVertexEmptiness

namespace NatCubical.Glue.Sections.SignatureNativeHeadRoofAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRawTapeCompiler (Head Tape Resolver Result RepresentedLine compile)
open SignatureNativeRawRoofInitiality (Model sortStep)
open SignatureNativeCheckedMixedTelescope (lineEnds lineNext)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open SignatureNativeGuardedEndpointRoofLifting (CoveredAt ThinAt RoofLifts install installCovered)
open SignatureNativeGuardedCompatibleRoofInitiality (Normalization)
open SignatureNativeLoweredRoofCompilation (LineAdmission installLine installLine_retains)
open SignatureNativeCodeVertexEmptiness (Certificate noCube)
open SignatureNativePrefixGuardedRoofComma (ReachMonic)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- A direct guarded endpoint uses the boundary on the reached arity, or
    a chosen section and universal lifts over the actual roof right legs.
    A completion with cubical fillers can also provide the compatible roofs. -/
inductive EndpointAdmission {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    (rule : Rule entry motion) (start : P.models.Obj) : Type (u+1) where
  | covered : CoveredAt rule start → EndpointAdmission rule start
  | lifted (sectionModel : SignatureNativePrefixGuardedEndpoints.Model rule)
      (retains : sectionModel.old = start) (thin : ThinAt rule sectionModel.old)
      (lifts : ∀ target, RoofLifts rule sectionModel target) : EndpointAdmission rule start
  | normalized (sectionModel : SignatureNativePrefixGuardedEndpoints.Model rule)
      (retains : sectionModel.old = start) (lifts : ∀ target, RoofLifts rule sectionModel target)
      (normalize : ∀ target, Normalization sectionModel target (lifts target)) : EndpointAdmission rule start
  | completed (sectionModel : SignatureNativePrefixGuardedEndpoints.Model rule)
      (retains : sectionModel.old = start)
      (geometry : ∀ target, SignatureNativeGuardedCompletedRoofContraction.Filling sectionModel target) :
      EndpointAdmission rule start
  | specialized (sectionModel : SignatureNativePrefixGuardedEndpoints.Model rule)
      (retains : sectionModel.old = start) (centre : SignatureNativePrefixGuardedEndpoints.Model rule)
      (known : SignatureNativeGuardedMarkedCentreChange.Initial centre)
      (move : P.models.Hom sectionModel.old centre.old) (marked : P.Marked move)
      (thin : ThinAt rule centre.old) : EndpointAdmission rule start

/-- The fixed target path supplies the completion and its joint Kan
    operation from the original support and naming. The demanded
    uniqueness concerns only the completed roofs. -/
def EndpointAdmission.stationary {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    {rule : Rule entry motion} {start : P.models.Obj} (sectionModel : SignatureNativePrefixGuardedEndpoints.Model rule)
    (retains : sectionModel.old = start) (base : P.Supported D) (support : EndpointSupport P entry)
    (names : Naming entry motion) (relative : SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) entry)
    (result : ∀ target : SignatureNativePrefixGuardedEndpoints.Model rule,
      ContractedFibres (entry.family target.old).family.projection)
    (unique : ∀ target roof, ReachMonic sectionModel target
      ((SignatureNativeGuardedFixedTargetCompletion.stationary sectionModel target).obj roof)) :
    EndpointAdmission rule start :=
  .completed sectionModel retains (fun target =>
    SignatureNativeGuardedStationaryJointKan.filling base support sectionModel target names
      (fun move marked => Classical.choice (relative move marked)) (result target) (unique target))

section Endpoint

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (supported : P.Supported D) (matching : EndpointSupport P entry) (prior : Model P)

private def installEndpoint (ready : EndpointAdmission rule prior.object) :
    Model (adjoin rule names terminal supported matching) :=
  match ready with
  | .covered covered => installCovered rule names terminal supported matching prior covered
  | .lifted sectionModel retains thin lifts =>
    install rule names terminal supported matching prior sectionModel retains thin lifts
  | .normalized sectionModel retains lifts normalize =>
    SignatureNativeGuardedCompatibleRoofInitiality.install names terminal supported matching prior
      sectionModel retains lifts normalize
  | .completed sectionModel retains geometry =>
    SignatureNativeGuardedCompletedRoofContraction.install names terminal supported matching prior
      sectionModel retains geometry
  | .specialized sectionModel _ centre known move marked thin =>
    SignatureNativeGuardedMarkedCentreChange.specialize supported matching names terminal
      sectionModel centre known move marked thin

private theorem installEndpoint_retains (ready : EndpointAdmission rule prior.object) :
    (installEndpoint rule names terminal supported matching prior ready).object.old = prior.object := by
  cases ready with
  | covered _ => rfl
  | lifted _ retains _ _ => exact retains
  | normalized _ retains _ _ => exact retains
  | completed _ retains _ => exact retains
  | specialized _ retains _ _ _ _ _ => exact retains

end Endpoint

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

/-- The head certificate states geometric conditions on the actual
    earlier model. None of its constructors assumes initiality of the
    new prefix. -/
def Admission (start : P.models.Obj) : Head host site written → Type (u+1)
  | .universe => PUnit
  | .lowered checked => SignatureNativeLoweredRoofCompilation.Admission start checked.result.leaf
  | .represented found => EndpointAdmission found.boundary.rule start
  | .resolvedEndpoint found => EndpointAdmission found.rule start
  | .codeLine found => LineAdmission (lineEnds found.lower.evaluate found.upper.evaluate) start
  | .namedCodeLine found => LineAdmission found.ends start
  | .resolvedCodeLine lower upper => LineAdmission (SignatureNativeResolvedCodeIdentityInstallation.ends lower upper) start

/-- The structural checks on the two actual code trees suffice for the
    reached empty line, including when those trees contain checked cuts. -/
def representedLineOfVertices {first last : RawTerm}
    (head : RepresentedLine host site first last) (start : P.models.Obj)
    (lower : Certificate head.lower start) (upper : Certificate head.upper start) :
    Admission start (Head.codeLine head) :=
  .empty (fun side d value => by
    cases side
    · exact noCube head.lower start lower value
    · exact noCube head.upper start upper value)

def namedLineOfVertices {first last : RawTerm}
    (head : SignatureNativeRawNamedCodeIdentity.Checked host site first last) (start : P.models.Obj)
    (lower : Certificate head.lower.tree start) (upper : Certificate head.upper.tree start) :
    Admission start (Head.namedCodeLine head) :=
  .empty (fun side d value => by
    cases side
    · exact noCube head.lower.tree start lower value
    · exact noCube head.upper.tree start upper value)

/-- Contractible endpoint projections can be used with original relative
    marked comparisons checked recursively on the two actual code reads. -/
def namedLineOfUniform {first last : RawTerm}
    (head : SignatureNativeRawNamedCodeIdentity.Checked host site first last) (start : P.models.Obj)
    (fills : ∀ X : P.models.Obj, ∀ side,
      UniformFillers (over := (head.ends side |>.family X).family.projection) Cofibrations.original)
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower.tree)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper.tree) :
    Admission start (Head.namedCodeLine head) :=
  .uniform fills (SignatureNativeCheckedEndpointMatchingUniform.namedEnds head lower upper)

def representedLineOfUniform {first last : RawTerm}
    (head : RepresentedLine host site first last) (start : P.models.Obj)
    (fills : ∀ X : P.models.Obj, ∀ side,
      UniformFillers (over := ((lineEnds head.lower.evaluate head.upper.evaluate side).family X).family.projection)
        Cofibrations.original)
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper) : Admission start (Head.codeLine head) :=
  .uniform fills (SignatureNativeCheckedEndpointMatchingUniform.representedEnds head lower upper)

def installHead (head : Head host site written) (prior : Model P) (ready : Admission prior.object head) :
    Model head.next := by
  cases head with
  | «universe» => exact (sortStep site.input).apply prior
  | lowered checked => exact SignatureNativeLoweredRoofCompilation.installHead checked prior ready
  | represented found =>
    exact installEndpoint found.boundary.rule found.declaration.naming found.declaration.fibres
      (P.generated_supported site.generated) found.declaration.support prior ready
  | resolvedEndpoint found => exact installEndpoint found.rule found.names found.fibres found.supported found.matching prior ready
  | codeLine found =>
    let built := installLine prior (lineNext found.conditions).hypercovers ready
    exact ⟨built.1, built.2⟩
  | namedCodeLine found =>
    let built := installLine prior found.next.hypercovers ready
    exact ⟨built.1, built.2⟩
  | resolvedCodeLine lower upper =>
    let built := installLine prior (SignatureNativeResolvedCodeIdentityInstallation.next lower upper).hypercovers ready
    exact ⟨built.1, built.2⟩

/-- The lexical model restriction of the original compiler reads the
    entire chosen earlier model, including the earlier constructor data. -/
theorem installHead_retains (head : Head host site written) (prior : Model P) (ready : Admission prior.object head) :
    head.installation.restriction.functor.obj (installHead head prior ready).object = prior.object := by
  cases head with
  | «universe» => rfl
  | lowered checked => exact SignatureNativeLoweredRoofCompilation.installLeaf_retains checked.result.leaf prior ready
  | represented found =>
    exact installEndpoint_retains found.boundary.rule found.declaration.naming found.declaration.fibres
      (P.generated_supported site.generated) found.declaration.support prior ready
  | resolvedEndpoint found => exact installEndpoint_retains found.rule found.names found.fibres found.supported found.matching prior ready
  | codeLine found => exact installLine_retains prior (lineNext found.conditions).hypercovers ready
  | namedCodeLine found => exact installLine_retains prior found.next.hypercovers ready
  | resolvedCodeLine lower upper =>
    exact installLine_retains prior (SignatureNativeResolvedCodeIdentityInstallation.next lower upper).hypercovers ready

/-- Each certificate concerns the head already present in the original
    installed tape. Next certificates use the model built by that head. -/
inductive Admitted (host : Host.{u}) :
    {P Q : Prefix B} → {first last : Scope.{u}} → {site : Site P.paths first} → {finish : Site Q.paths last} →
      {written : RawSignature} → Tape host site written finish → Model P → Type (u+3) where
  | nil {P : Prefix B} {first : Scope.{u}} {site : Site P.paths first} (prior : Model P) :
      Admitted host (.nil site) prior
  | cons {P Q : Prefix B} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}
      {written : RawType} {later : RawSignature} {head : Head host site written}
      {tail : Tape host head.bound later finish} {prior : Model P} (ready : Admission prior.object head)
      (rest : Admitted host tail (installHead head prior ready)) : Admitted host (.cons head tail) prior

namespace Admitted

variable {Q R : Prefix B} {last before : Scope.{u}} {finish : Site Q.paths last} {origin : Site R.paths before}
  {written : RawSignature} {tape : Tape host site written finish} {prior : Model P}

/-- Construct the actual final model and its outgoing nerve contractions. -/
def model (ready : Admitted host tape prior) : Model Q := by
  induction ready with
  | nil prior => exact prior
  | cons _ _ result => exact result

theorem replay_retains (ready : Admitted host tape prior) (earlier : Replay origin site) :
    (tape.replayFrom earlier).restriction.functor.obj ready.model.object =
      earlier.restriction.functor.obj prior.object := by
  induction ready with
  | nil _ => rfl
  | @cons _ _ _ _ _ _ _ _ head _ prior checked _ after =>
    exact (after (earlier.extend head.installation)).trans
      (congrArg earlier.restriction.functor.obj (installHead_retains head prior checked))

theorem retains (ready : Admitted host tape prior) :
    tape.replay.restriction.functor.obj ready.model.object = prior.object :=
  ready.replay_retains (Replay.identity site)

end Admitted

variable {Q : Prefix B} {last : Scope.{u}} {finish : Site Q.paths last} {source : RawSignature}
  (resolver : Resolver B host) {prior : Model P}

/-- Successful checking and the head certificates give a verified model
    of the same compiled prefix with exact ancestor readback. -/
theorem compile_admitted (tape : Tape host site source finish) (state : resolver.State site)
    (selected : tape.Fits resolver state) (ready : Admitted host tape prior) :
    ∃ result : Result resolver site source,
      compile resolver site state source = some result ∧ result.finalScope = last ∧
      checkSignature host scope source = some result.finalScope ∧
      ∃ initial : Model result.finalPrefix, result.tape.replay.restriction.functor.obj initial.object = prior.object :=
  ⟨⟨Q, last, finish, tape, tape.finalState resolver state⟩, tape.compile_replays resolver state selected, rfl,
    tape.checks, ready.model, ready.retains⟩

end
end NatCubical.Glue.Sections.SignatureNativeHeadRoofAdmission
