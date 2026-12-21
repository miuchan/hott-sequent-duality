import CubicalSignatureNativeRawMemberSlotIdentityCompiler
import CubicalSignatureNativeOpenedMotiveSupport
import CubicalSignatureNativeRawLocalizedPositivePointResolver
import CubicalSignatureNativePositiveSlotSupport

namespace NatCubical.Glue.Sections.SignatureNativeRawAutomaticLocalizedPointQuery

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixBasedMotiveSite (opened prior)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixPositiveCodeProducers (opened)
open SignatureNativePrefixNativePullbackDisplays (endpoint)
open SignatureNativePrefixMemberIdentityPullbacks (lexicalMeaningEndpointSupport)
open SignatureNativePrefixMemberIdentitySemantics (meaning)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativePrefixDecodedDeclarationCertificates (synthesize)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeScopedGuardCertificates (storedCode)
open SignatureNativeRawMemberSlotIdentityCompiler (readCode readMember atNativeCode guardCertificate)
open SignatureNativeOpenedMotiveSupport (openedSupport carrierSupport findCarrier)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawMotiveSlots (openedCodes openedMembers openedDomain)
open SignatureNativeRawDependentMemberJWrittenGuard (CheckedCall selectCall selectCallWith)
open SignatureNativeRawLocalizedPositiveMemberJ (Application readAt)
open SignatureNativeRawLocalizedPositiveInstallation (point)
open SignatureNativeRawAutomaticDomains (automaticDomains indexCandidates)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

section Body

variable (choices : Choices B host) (codes : CodeSlots host site) (supported : Option (SupportedSlots codes))
  {annotation : RawTerm} (target : CodeRead host site annotation)

private abbrev positiveSupport (known : SupportedSlots codes) :
    SupportedSlots (codes.positive target.code target.index target.agrees) :=
  SignatureNativePositiveSlotSupport.supported (.fibre target) codes known

/-- A generic producer body is certified in the actual positive opening,
using intrinsic evidence or the retained original code slot. -/
def positiveBody {source : RawTerm} (read : Read host (SignatureNativePrefixPositiveCodeProducers.opened target) source) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :=
  (guardCertificate choices read).orElse fun _ =>
    storedCode (codes.positive target.code target.index target.agrees) (supported.map (positiveSupport codes target)) read

theorem positiveBody_available {address : Nat}
    {read : Read host (SignatureNativePrefixPositiveCodeProducers.opened target) (.variable address)}
    (found : (codes.positive target.code target.index target.agrees).variableAt address = some read)
    {known : SupportedSlots codes} (haveSupport : supported = some known) :
    (positiveBody choices codes supported target read).isSome := by
  unfold positiveBody
  rw [haveSupport, Option.map_some, SignatureNativeScopedGuardCertificates.storedCode_replays _ _ found rfl]
  cases guardCertificate choices read <;> rfl

end Body

section Geometry

variable (choices : Choices B host) (codes : CodeSlots host site) (supported : Option (SupportedSlots codes))
  (members : Slots host site)

private def castSupport {found requested : Endpoint site.input} (evidence : EndpointSupport P found) :
    Option (EndpointSupport P requested) := by
  classical
  exact if eq : found = requested then some (show EndpointSupport P requested from eq ▸ evidence) else none

private def matchingSlot (known : SupportedSlots codes) (requested : Endpoint site.input) (address : Nat) :
    Option (EndpointSupport P requested) :=
  match (codes.variableAt address).attach with
  | none => none
  | some ⟨read, found⟩ => castSupport (synthesize read.tree read.leaves (known.evidence found).inputs).support

private def matchingRead {source : RawTerm} (read : Read host site source) (requested : Endpoint site.input) :
    Option (EndpointSupport P requested) :=
  match guardCertificate choices read with
  | none => none
  | some certified => castSupport certified.support

private def directMatching (source : RawTerm) (requested : Endpoint site.input) : Option (EndpointSupport P requested) :=
  (findCarrier (site := site) requested).orElse fun _ =>
    ((match supported with
      | none => none
      | some known => (List.range scope.locals.length).findSome? (matchingSlot codes known requested))).orElse fun _ =>
        match readCode choices codes members source with
        | none => none
        | some read => matchingRead choices read requested

private def selected {domain : RawTerm} (read : Read host site domain) (source : RawTerm) :=
  ((readMember choices codes members source).bind (atNativeCode read)).bind fun sectionRead => sectionRead.select

/-- Recover matching for the checked geometry itself. A dependent
identity derives its matching from the actual interpreted domain and
both reached endpoints, including a motive's new bound locals. -/
def matchingAt : (source : RawTerm) → (requested : Endpoint site.input) → Option (EndpointSupport P requested)
  | .memberIdentity domain first last, requested =>
    (directMatching choices codes supported members (.memberIdentity domain first last) requested).orElse fun _ =>
      match readCode choices codes members domain with
      | none => none
      | some read =>
        match selected choices codes members read first, selected choices codes members read last,
            matchingAt domain read.tree.evaluate.endpoint with
        | some left, some right, some base => castSupport
            (lexicalMeaningEndpointSupport read.tree.evaluate (read.tree.motions read.leaves) left right
              (P.generated_supported site.generated) base)
        | _, _, _ => none
  | source, requested => directMatching choices codes supported members source requested
termination_by structural source => source

end Geometry

section Scoped

variable (choices : Choices B host) (codes : CodeSlots host site) (supported : Option (SupportedSlots codes))
  (members : Slots host site)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))
  (children : Option (MemberReader host site))

def matchingMotive {domain first motive method last proof : RawTerm}
    (call : CheckedCall host site domain first motive method last proof) :
    Option (EndpointSupport P call.checked.motive.1.endpoint) :=
  let start := call.checked.start
  let proofRead := (children.bind fun reached => SignatureNativeRawMotiveProofName.resolveWith call.type start converts external
    applications admitted choices codes members reached).orElse fun _ =>
      SignatureNativeRawMotiveProofName.resolve call.type start converts external applications admitted choices codes members
  let moved := openedCodes call.type start codes
  let checks := supported.map (openedSupport call.type start codes)
  let values := openedMembers call.type start converts external applications admitted members proofRead
  (castSupport (carrierSupport (site := SignatureNativePrefixBasedMotiveSite.opened call.type start)
    ((prior call.type start).thenMap call.type.index))).orElse fun _ =>
      matchingAt choices moved checks values motive call.checked.motive.1.endpoint

theorem matchingMotive_ambient {domain first motive method last proof : RawTerm}
    (call : CheckedCall host site domain first motive method last proof)
    (same : endpoint ((prior call.type call.checked.start).thenMap call.type.index) = call.checked.motive.1.endpoint) :
    (matchingMotive choices codes supported members converts external applications admitted children call).isSome := by
  classical
  simp only [matchingMotive, castSupport]
  split
  · rfl
  · rename_i different
    exact (different same).elim

def pointAt {domain first motive method last proof : RawTerm}
    (call : CheckedCall host site domain first motive method last proof) (function : RawTerm) :
    Option (ResolvedEndpoint host site (.positiveApply function (.memberJ domain first motive method last proof))) :=
  match matchingMotive choices codes supported members converts external applications admitted children call with
  | none => none
  | some motiveSupport => (automaticDomains codes members).findSome? fun found =>
    match readAt call found.2 codes function with
    | none => none
    | some application => (positiveBody choices codes supported found.2 application.genericBody.read).map
        (point application motiveSupport)

theorem pointAt_complete {domain first motive method last proof annotation function : RawTerm}
    (call : CheckedCall host site domain first motive method last proof) {target : CodeRead host site annotation}
    {motiveSupport : EndpointSupport P call.checked.motive.1.endpoint}
    (matched : matchingMotive choices codes supported members converts external applications admitted children call =
      some (fun {_ _ _} => motiveSupport))
    (present : ⟨annotation, target⟩ ∈ automaticDomains codes members)
    {application : Application call target function} (applied : readAt call target codes function = some application)
    (certified : (positiveBody choices codes supported target application.genericBody.read).isSome) :
    (pointAt choices codes supported members converts external applications admitted children call function).isSome := by
  unfold pointAt
  rw [matched]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨_, present, ?_⟩
  simpa only [applied, Option.isSome_map] using certified

/-- The point query reads the actual current tables and their inherited
certificates. It uses the original checked J domain, method and proof. -/
def query : (source : RawTerm) → Option (ResolvedEndpoint host site source)
  | .positiveApply function (.memberJ domain first motive method last proof) =>
    let accept := fun call => pointAt choices codes supported members converts external applications admitted children call function
    (children.bind fun reads => selectCallWith choices codes members converts external applications admitted reads
      domain first motive method last proof accept).orElse fun _ =>
        selectCall choices codes members converts external applications admitted domain first motive method last proof accept
  | _ => none

theorem query_automatic {domain first motive method last proof function : RawTerm}
    {call : CheckedCall host site domain first motive method last proof}
    (present : call.type.index ∈ indexCandidates site.generated)
    (found : SignatureNativeRawMotiveProofName.elaborate call.type converts external applications admitted choices codes members =
      some call.checked)
    (accepted : (pointAt choices codes supported members converts external applications admitted children call function).isSome) :
    (query choices codes supported members converts external applications admitted children
      (.positiveApply function (.memberJ domain first motive method last proof))).isSome := by
  let accept := fun old : CheckedCall host site domain first motive method last proof =>
    pointAt choices codes supported members converts external applications admitted children old function
  let reached := children.bind fun reads => selectCallWith choices codes members converts external applications admitted reads
    domain first motive method last proof accept
  change (reached.orElse (fun _ => selectCall choices codes members converts external applications admitted
    domain first motive method last proof accept)).isSome
  cases reached with
  | none =>
    exact SignatureNativeRawDependentMemberJWrittenGuard.selectCall_automatic choices codes members converts external
      applications admitted accept present found accepted
  | some _ => rfl

end Scoped

end
end NatCubical.Glue.Sections.SignatureNativeRawAutomaticLocalizedPointQuery
