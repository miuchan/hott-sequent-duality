import CubicalSignatureNativeCoveredRealizedInitiality
import CubicalSignatureNativeHeadRoofAdmission

namespace NatCubical.Glue.Sections.SignatureNativeEndpointRealizedAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres roofFunctor)
open SignatureNativeRawTapeCompiler (Head Represented ResolvedEndpoint)
open SignatureNativeHeadRoofAdmission (EndpointAdmission)
open SignatureNativeGuardedEndpointRoofLifting (boundaryModel)
open SignatureNativeCoveredRealizedInitiality (endpointCovered endpointOutgoing)
open SignatureNativeGuardedCompatibleRoofInitiality (includeEarlier project restore originalToRestore)
open SignatureNativeGuardedCompletedRoofContraction (normalize comparison)
open SignatureNativeRealizedInitiality (Outgoing HeadAdmission)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open OperationalHypercovers (Cocycle)
open RoofNerves

universe u v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)
  {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {start : P.models.Obj}

private abbrev Roofs (source target : Model rule) :=
  Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule)
    (fun {_ _} move => P.Marked move.old) source target

/-- The existing endpoint test selects a guarded field over the exact
    earlier model and propagates realized outgoing initiality. -/
structure Choice (rule : Rule entry motion) (start : P.models.Obj) where
  field : Model rule
  retains : field.old = start
  propagate : Outgoing eval P start → ∀ target : Model rule, Inverse (eval.roofPoint (Roofs field target))

/-- Realize each supported endpoint certificate using its original
    marked roofs and its supplied geometry. -/
def choose (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
    (supported : P.Supported D) (matching : EndpointSupport P entry) (ready : EndpointAdmission rule start) :
    Choice eval rule start := by
  cases ready with
  | covered covered =>
    exact ⟨boundaryModel rule start covered, rfl, endpointCovered eval rule covered⟩
  | lifted field retains thin lifts =>
    exact ⟨field, retains, fun prior => endpointOutgoing eval rule field (retains.symm ▸ prior) thin lifts⟩
  | normalized field retains lifts normalization =>
    refine ⟨field, retains, fun prior target => ?_⟩
    have earlier : Outgoing eval P field.old := retains.symm ▸ prior
    let normalized := normalization target
    let compatible := eval.retractPoint (earlier target.old)
      (includeEarlier field target (lifts target)) normalized.choose normalized.comparison
    exact eval.retractPoint compatible (project field target (lifts target)) (restore field target (lifts target))
      (.reverse (.step (Nerve.transformationHomotopy (originalToRestore field target (lifts target)))))
  | completed field retains geometry =>
    refine ⟨field, retains, fun prior target => ?_⟩
    have earlier : Outgoing eval P field.old := retains.symm ▸ prior
    let filled := geometry target
    let uniform := filled.result.toUniformFillers (entry.family target.old).kan
    exact eval.retractPoint (earlier target.old) (roofFunctor field target)
      (normalize field target filled.older filled.cap uniform filled.joint filled.determines)
      (.reverse (.step (Nerve.transformationHomotopy
        (comparison field target filled.older filled.cap uniform filled.joint filled.determines))))
  | specialized field retains centre known move marked thin =>
    let installed := SignatureNativeGuardedMarkedCentreChange.specialize supported matching
      names terminal field centre known move marked thin
    exact ⟨field, retains, fun _ target => eval.nervePoint (installed.outgoing target)⟩

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}

def represented (head : Represented host site code) (ready : EndpointAdmission head.boundary.rule start) :
    HeadAdmission eval (Head.represented head) start :=
  let chosen := choose eval head.declaration.naming head.declaration.fibres
    (P.generated_supported site.generated) head.declaration.support ready
  ⟨chosen.field, chosen.retains, chosen.propagate⟩

def resolved (head : ResolvedEndpoint host site code) (ready : EndpointAdmission head.rule start) :
    HeadAdmission eval (Head.resolvedEndpoint head) start :=
  let chosen := choose eval head.names head.fibres head.supported head.matching ready
  ⟨chosen.field, chosen.retains, chosen.propagate⟩

theorem represented_field (head : Represented host site code) (prior : SignatureNativeRawRoofInitiality.Model P)
    (ready : EndpointAdmission head.boundary.rule prior.object) :
    (represented eval head ready).field =
      (SignatureNativeHeadRoofAdmission.installHead (Head.represented head) prior ready).object := by
  cases ready <;> rfl

theorem resolved_field (head : ResolvedEndpoint host site code) (prior : SignatureNativeRawRoofInitiality.Model P)
    (ready : EndpointAdmission head.rule prior.object) :
    (resolved eval head ready).field =
      (SignatureNativeHeadRoofAdmission.installHead (Head.resolvedEndpoint head) prior ready).object := by
  cases ready <;> rfl

end
end NatCubical.Glue.Sections.SignatureNativeEndpointRealizedAdmission
