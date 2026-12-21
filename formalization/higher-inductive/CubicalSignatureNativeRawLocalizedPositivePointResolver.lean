import CubicalSignatureNativeRawLocalizedPositiveInstallation
import CubicalSignatureNativeRawAutomaticDomains

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedPositivePointResolver

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRawTapeCompiler (Resolver ResolvedEndpoint Head Result compile)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawAutomaticDomains (automaticDomains)
open SignatureNativeRawDependentMemberJWrittenGuard (CheckedCall selectCall selectCallWith)
open SignatureNativeRawLocalizedPositiveMemberJ (readAt)
open SignatureNativeRawLocalizedPositiveInstallation (Boundary point resultCertificate resolutionSupported compile_cons)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeCodeSlotResolver (Choices)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

abbrev Certificates (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    (read : Read host site written),
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves))

abbrev Matching (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm},
    (read : Read host site written) → Option (EndpointSupport P read.tree.evaluate.endpoint)

def matchingOfCertificates (certificates : Certificates B host) : Matching B host :=
  fun read => (certificates read).map FibreCertificate.support

variable (codes : CodeSlots host site) (members : Slots host site) (matching : Matching B host) (certificates : Certificates B host)

private def atDomain {domain first motive method last proof : RawTerm}
    (call : CheckedCall host site domain first motive method last proof) (function : RawTerm)
    (support : EndpointSupport P call.checked.motive.1.endpoint) (found : (written : RawTerm) × CodeRead host site written) :
    Option (ResolvedEndpoint host site (.positiveApply function (.memberJ domain first motive method last proof))) :=
  match readAt call found.2 codes function with
  | none => none
  | some application => (certificates application.genericBody.read).map (point application support)

/-- Recover supported domains from the reached code and member slots.
Each candidate asks for certificates at the actual opened motive and
producer body before presenting a resolved point to the ordinary tape. -/
def pointAt {domain first motive method last proof : RawTerm}
    (call : CheckedCall host site domain first motive method last proof) (function : RawTerm) :
    Option (ResolvedEndpoint host site (.positiveApply function (.memberJ domain first motive method last proof))) :=
  match matching (Read.known call.checked.motive.1 call.checked.motive.2) with
  | none => none
  | some motive => (automaticDomains codes members).findSome? (atDomain codes certificates call function motive)

theorem pointAt_complete {domain first motive method last proof annotation function : RawTerm}
    (call : CheckedCall host site domain first motive method last proof)
    {target : CodeRead host site annotation}
    (present : ⟨annotation, target⟩ ∈ automaticDomains codes members)
    {motiveSupport : EndpointSupport P call.checked.motive.1.endpoint}
    (motiveRead : matching (Read.known call.checked.motive.1 call.checked.motive.2) =
      some (fun {_ _ _} => motiveSupport))
    {application : SignatureNativeRawLocalizedPositiveMemberJ.Application call target function}
    (applied : readAt call target codes function = some application)
    {bodyCertificate : FibreCertificate (P := P) application.body.endpoint
      (application.genericBody.read.tree.motions application.genericBody.read.leaves)}
    (bodyRead : certificates application.genericBody.read = some bodyCertificate) :
    (pointAt codes members matching certificates call function).isSome := by
  simp only [pointAt, motiveRead, List.findSome?_isSome_iff]
  exact ⟨_, present, by simp only [atDomain, applied, bodyRead, Option.map_some, Option.isSome_some]⟩

variable (choices : Choices B host)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))

/-- The original written member elimination and positive cut drive the
point query. There is no face resolver for its empty original guard. -/
def query (children : Option (MemberReader host site)) : (source : RawTerm) → Option (ResolvedEndpoint host site source)
  | .positiveApply function (.memberJ domain first motive method last proof) =>
    let accept := fun call => pointAt codes members matching certificates call function
    (children.bind fun reached => selectCallWith choices codes members converts external applications admitted reached
      domain first motive method last proof accept).orElse fun _ =>
        selectCall choices codes members converts external applications admitted domain first motive method last proof accept
  | _ => none

section Resolver

variable (native : Resolver B host)

abbrev Queries := ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}, native.State site →
  (source : RawTerm) → Option (ResolvedEndpoint host site source)

/-- Extend the ordinary resolver with unconstrained localized points.
Previously available declarations keep their existing precedence. -/
def resolver (query : Queries native) : Resolver B host :=
  { native with resolvedEndpoint := fun state source =>
      (native.resolvedEndpoint state source).orElse fun _ => query state source }

variable (points : Queries native) (state : native.State site)
  {domain first motive method last proof annotation function : RawTerm}
  {call : CheckedCall host site domain first motive method last proof}
  {target : CodeRead host site annotation}
  (application : SignatureNativeRawLocalizedPositiveMemberJ.Application call target function)
  (motiveSupport : EndpointSupport P call.checked.motive.1.endpoint)
  (bodyCertificate : FibreCertificate (P := P) application.body.endpoint
    (application.genericBody.read.tree.motions application.genericBody.read.leaves))

private abbrev written := RawTerm.positiveApply function (.memberJ domain first motive method last proof)

private abbrev installed := point application motiveSupport bodyCertificate

private abbrev continuation : Result (resolver native points) site
    [.decode (written (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) (function := function)), .typeUniverse] :=
  let firstHead := Head.resolvedEndpoint (installed application motiveSupport bodyCertificate)
  let secondHead : Head host firstHead.bound .typeUniverse := .universe
  let nextState := native.advance (native.advance state firstHead) secondHead
  ⟨secondHead.next, _, secondHead.bound, .cons firstHead (.cons secondHead (.nil secondHead.bound)), nextState⟩

/-- The resolved point extends the actual native prefix and the ordinary
compiler can immediately bind the next original written universe. -/
theorem compiler_runs
    (ordinary : native.represented state (written (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) (function := function)) = none)
    (earlier : native.resolvedEndpoint state (written (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) (function := function)) = none)
    (selected : points state (written (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) (function := function)) =
      some (installed application motiveSupport bodyCertificate)) :
    compile (resolver native points) site state
      [.decode (written (domain := domain) (first := first) (motive := motive) (method := method)
        (last := last) (proof := proof) (function := function)), .typeUniverse] =
      some (continuation native points state application motiveSupport bodyCertificate) := by
  let firstHead := Head.resolvedEndpoint (installed application motiveSupport bodyCertificate)
  let secondHead : Head host firstHead.bound .typeUniverse := .universe
  let tail : Result (resolver native points) firstHead.bound [.typeUniverse] :=
    ⟨secondHead.next, _, secondHead.bound, .cons secondHead (.nil secondHead.bound),
      native.advance (native.advance state firstHead) secondHead⟩
  exact compile_cons application (Boundary.unconstrained application) (resolutionSupported motiveSupport)
    (resultCertificate application motiveSupport bodyCertificate) (resolver native points) state ordinary
    (by simp only [resolver, earlier, Option.orElse_none, selected, installed, point]) (tail := tail) rfl

end Resolver

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedPositivePointResolver
