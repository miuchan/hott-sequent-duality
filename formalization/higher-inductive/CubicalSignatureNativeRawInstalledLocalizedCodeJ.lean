import CubicalSignatureNativeInstalledCodePathSpineJ
import CubicalSignatureNativeRawLocalizedCodeJPreparation
import CubicalSignatureNativeRawLocalizedCodeJPoint
import CubicalSignatureNativeRawLocalizedCodeJInstalledProducer
import CubicalSignatureNativeRawLocalizedCodeJReflexivity
import CubicalSignatureNativeFixedCodeMotive
import CubicalSignatureNativeRawGroundCodePaths
import CubicalSignatureNativeCodeJArgumentSpine
import CubicalSignatureNativeBatchedCodeJApplication
import CubicalSignatureNativeResolvedCodeJMember
import CubicalSignatureNativeRawSequentialCodeJApplication
import CubicalSignatureNativeCodeEndpointTransport
import CubicalSignatureNativeMotiveMatching

namespace NatCubical.Glue.Sections.SignatureNativeRawInstalledLocalizedCodeJ

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixBasedCodeMotiveSite (opened line chart_reached)
open SignatureNativePrefixArityLimits (endpointMorphism)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeScopedGuardCertificates (storedCode)
open SignatureNativeRawMemberSlotIdentityCompiler (guardCertificate)
open SignatureNativeInstalledUniverseSpines (Operands)
open SignatureNativeInstalledCodePathSpines (Functions Packet)
open SignatureNativeInstalledCodePathSpineJ (center callPath)
open SignatureNativeRawLocalizedCodeJPositive (Backend ownCode)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeMotiveMatching (MatchingRead)
open SignatureNativeCodeJArgumentSpine (Occurrence occurrences)
open SignatureNativeResolvedCodeJMember (MotiveSearch)
open SignatureNativeRawLocalizedCodeJPreparation (OpenedMotiveReader readOpened)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (choices : Choices B host) (slots : CodeSlots host site) (supported : Option (SupportedSlots slots))
  (paths : Functions host site) (operands : Operands host site) (members : MemberReader host site)

section Endpoint

variable {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof)
  (packet : Packet host site proof)

private abbrev upper := (line (center packet found)).thenMap (endpointMorphism (SignatureNativeInstalledCodePathSpineJ.codes packet).arity true)

private abbrev pulled := reindex (SignatureNativeInstalledCodePathSpineJ.display packet) (upper found packet)

private theorem endpoint_names (X : P.models.Obj) :
    ((pulled found packet).family X).classify = ((opened (center packet found)).chart X).thenMap
      (SignatureNativeCodeEndpointTransport.endpointCode found) :=
  (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
    ((congrArg ((upper found packet).map X).thenMap (SignatureNativeInstalledCodePathSpineJ.display_names packet X)).trans
      (Map.equal_of_apply_eq fun point => (chart_reached (center packet found) X point).symm))

private def endpointMeaning : Meaning host (opened (center packet found)) (.variable 1) :=
  ⟨Term.named (SignatureNativeCodeEndpointTransport.endpointCode found), SignatureNativeCodeEndpointTransport.opened_endpoint found,
    Action.ofEndpoint (opened (center packet found)) (pulled found packet) (endpoint_names found packet)⟩

private theorem endpoint_exact : (endpointMeaning found packet).endpoint = pulled found packet :=
  Action.ofEndpoint_exact _ _ (endpoint_names found packet)

/-- The moving code at the new motive slot reads the actual upper end
of the whole native based path and inherits the installed family action. -/
def endpointRead : Read host (opened (center packet found)) (.variable 1) :=
  Read.known (endpointMeaning found packet) ((endpoint_exact found packet).symm ▸
    reindexMotions (SignatureNativeInstalledCodePathSpineJ.display packet) (upper found packet)
      (SignatureNativeInstalledCodePathSpineJ.motion packet))

/-- Matching of the installed moving family transports to the new code
slot along its actual evaluated endpoint. -/
def endpointSupport (matching : EndpointSupport P (SignatureNativeInstalledCodePathSpineJ.display packet)) :
    EndpointSupport P (endpointRead found packet).tree.evaluate.endpoint :=
  (endpoint_exact found packet).symm ▸ reindexSupport (upper found packet) (SignatureNativeInstalledCodePathSpineJ.display packet)
    (P.generated_supported (opened (center packet found)).generated)
    (P.generated_supported (SignatureNativeInstalledCodePathSpineJ.codes packet).generated) matching

private def supportedEndpoint (same : motive = .variable 1)
    (supported : EndpointSupport P (endpointRead found packet).tree.evaluate.endpoint) :
    SignatureNativeRawLocalizedCodeJPreparation.SupportedMotive found (center packet found) := by
  subst motive
  exact ⟨endpointRead found packet, supported⟩

def prepareEndpoint (same : motive = .variable 1)
    (supported : EndpointSupport P (SignatureNativeInstalledCodePathSpineJ.display packet)) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  SignatureNativeRawLocalizedCodeJPreparation.readWith found (center packet found) (callPath packet found) members
    (supportedEndpoint found packet same (endpointSupport found packet supported))

end Endpoint

def matchingSlots {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (packet : Packet host site proof) :
    SignatureNativeMotiveMatching.Slots host (opened (center packet found)) :=
  SignatureNativeRawLocalizedCodeJPreparation.matchingSlots found (center packet found) choices slots supported
    ⟨endpointRead found packet, endpointSupport found packet (SignatureNativeInstalledCodePathSpineJ.displaySupport packet)⟩

variable (motives : OpenedMotiveReader host site)

def movingMotive {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (packet : Packet host site proof) :
    Option (MatchingRead host (opened (center packet found)) motive) :=
  readOpened found (center packet found) motives (matchingSlots choices slots supported found packet)

theorem movingMotive_endpoint {start method reached proof : RawTerm}
    (found : Elimination host scope start (.variable 1) method reached proof) (packet : Packet host site proof) :
    movingMotive choices slots supported motives found packet =
      some ⟨endpointRead found packet, endpointSupport found packet (SignatureNativeInstalledCodePathSpineJ.displaySupport packet)⟩ :=
  rfl

/-- An external product over the moving endpoint inherits matching
    from the transported installed path at every actual argument. -/
theorem movingMotive_external_endpoint {start method reached proof : RawTerm}
    {token : Nat} (found : Elimination host scope start (.infinitaryProduct token (.variable 1)) method reached proof)
    (packet : Packet host site proof) {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain) :
    let endpoint : MatchingRead host (opened (center packet found)) (.variable 1) :=
      ⟨endpointRead found packet, endpointSupport found packet (SignatureNativeInstalledCodePathSpineJ.displaySupport packet)⟩
    movingMotive choices slots supported motives found packet =
      some (MatchingRead.product (site := opened (center packet found)) selected (endpoint.external domain)) := by
  let endpoint : MatchingRead host (opened (center packet found)) (.variable 1) :=
    ⟨endpointRead found packet, endpointSupport found packet (SignatureNativeInstalledCodePathSpineJ.displaySupport packet)⟩
  have accepted := SignatureNativeMotiveMatching.read_product_replays (matchingSlots choices slots supported found packet)
    (body := .variable 1) (site := opened (center packet found)) selected (inner := endpoint.external domain) rfl
  simp only [movingMotive, readOpened, accepted, Option.orElse_some]
  rfl

private def prepareMotive {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (packet : Packet host site proof) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (movingMotive choices slots supported motives found packet).bind fun motive =>
    SignatureNativeRawLocalizedCodeJPreparation.readWith found (center packet found) (callPath packet found)
      members ⟨motive.code, motive.matching⟩

theorem prepareMotive_endpoint {start method reached proof : RawTerm}
    (found : Elimination host scope start (.variable 1) method reached proof) (packet : Packet host site proof) :
    prepareMotive choices slots supported members motives found packet =
      prepareEndpoint members found packet rfl (SignatureNativeInstalledCodePathSpineJ.displaySupport packet) := rfl

/-- The original proof expression supplies its complete installed path.
Read the motive at the resulting genuine opening and the reached method
at reflexivity before resolving the original elimination. -/
def preparePacket {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) (packet : Packet host site proof) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (prepareMotive choices slots supported members motives found packet).orElse fun _ =>
    SignatureNativeRawLocalizedCodeJPreparation.read found (center packet found) (callPath packet found) members choices slots supported

def prepare {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (SignatureNativeRawGroundCodePaths.readShared paths operands proof).bind
    (preparePacket choices slots supported members motives found)

def bodyCertificate {slot : Nat} (read : Read host site (.variable slot)) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) :=
  (guardCertificate choices read).orElse fun _ => storedCode slots supported read

variable (producers : SignatureNativeInstalledUniverseSpines.Functions host site)
  (codesAt : (source : RawTerm) → Option (Read host site source))

def prepareProof {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  (prepare choices slots supported paths operands members motives found).orElse fun _ =>
    (SignatureNativeRawLocalizedCodeJReflexivity.prepare choices slots supported codesAt members motives found).orElse fun _ =>
      SignatureNativeFixedCodeMotive.prepare found

private def withReflexiveMotive : MotiveSearch host site
  | _, _, _, _, .codeRefl annotation, _, found, use =>
    (codesAt annotation).bind fun read =>
      let atCenter := SignatureNativeRawLocalizedCodeJReflexivity.center read found
      let path := SignatureNativeRawLocalizedCodeJReflexivity.callPath read found
      let finish := fun motive => use ⟨_, atCenter, motive, path⟩
      ((SignatureNativeRawLocalizedCodeJReflexivity.endpointMotive choices slots supported motives read found).bind finish).orElse
        fun _ => (SignatureNativeRawLocalizedCodeJPreparation.readMotive found atCenter choices slots supported).bind finish
  | _, _, _, _, _, _, _, _ => none

/-- Read the installed proof and both opened motive binders before
    requiring a section at the outer reflexive argument. -/
def searchMotive : MotiveSearch host site := fun {_ _ _ _ proof _} found use =>
  ((SignatureNativeRawGroundCodePaths.readShared paths operands proof).bind fun packet =>
    let atCenter := center packet found
    let path := callPath packet found
    let finish := fun motive => use ⟨_, atCenter, motive, path⟩
    (((movingMotive choices slots supported motives found packet).map fun motive => ⟨motive.code, motive.matching⟩).bind
      finish).orElse fun _ =>
        (SignatureNativeRawLocalizedCodeJPreparation.readMotive found atCenter choices slots supported).bind finish).orElse
    fun _ => withReflexiveMotive choices slots supported motives codesAt found use

/-- Finish the whole written application using the full resolution of the
    particular code eliminator selected on the application spine. -/
abbrev ReadApplication (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) :=
  (located : Occurrence source) →
  (found : Elimination host scope located.start located.motive located.method located.endpoint located.proof) →
  (backend : Backend (site := site) found) → EndpointSupport P backend.motiveRead.endpoint →
  Option (ResolvedEndpoint host site source)

def queryApplications {source : RawTerm} (readApplication : ReadApplication host site source) :
    Option (ResolvedEndpoint host site source) :=
  (occurrences source).findSome? fun located =>
    (readCodeJ host scope located.start located.motive located.method located.endpoint located.proof).bind fun found =>
      (prepareProof choices slots supported paths operands members motives codesAt found).bind fun prepared =>
        readApplication located found prepared.1 prepared.2

theorem queryApplications_available {source : RawTerm} (readApplication : ReadApplication host site source)
    {located : Occurrence source} (present : located ∈ occurrences source)
    (found : Elimination host scope located.start located.motive located.method located.endpoint located.proof)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (ready : prepareProof choices slots supported paths operands members motives codesAt found = some prepared)
    {result : ResolvedEndpoint host site source}
    (accepted : readApplication located found prepared.1 prepared.2 = some result) :
    (queryApplications choices slots supported paths operands members motives codesAt readApplication).isSome := by
  unfold queryApplications
  apply List.findSome?_isSome_iff.mpr
  exact ⟨located, present, by simp only [found.replays, Option.bind_some, ready, accepted, Option.isSome_some]⟩

/-- An ordinary decoded head can recover a genuinely localized code J
    operand from the installed proof and code tables at the reached site.
    A dependent result can come from the original installed producer. -/
def query : (source : RawTerm) → Option (ResolvedEndpoint host site source) :=
  SignatureNativeRawLocalizedCodeJPoint.queryWith
    (fun {_ _ _ _ _} found => prepareProof choices slots supported paths operands members motives codesAt found)
    (fun {_ _ _ _ _} found backend matching function =>
      (SignatureNativeRawLocalizedCodeJPoint.readCaptured found backend slots (bodyCertificate choices slots supported)
        matching function).orElse fun _ =>
        SignatureNativeRawLocalizedCodeJInstalledProducer.read found backend producers operands matching function)

/-- Search the written spine for a J followed by any further cuts.
    The specialized producer rechecks the whole source at the caller. -/
def querySpine (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  queryApplications choices slots supported paths operands members motives codesAt
    (fun located found backend matching =>
      SignatureNativeRawLocalizedCodeJInstalledProducer.readLocated located found backend producers operands matching)

def queryBatched (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  SignatureNativeBatchedCodeJApplication.query
    (fun {_ _ _ _ _} found => prepareProof choices slots supported paths operands members motives codesAt found)
    producers operands source

variable (decoded : SignatureNativeInstalledDecodedSpines.Functions host site)

def querySequential (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  let oldCodes : SignatureNativeMotiveMatching.Slots host site := fun address =>
    (slots.variableAt address).bind fun old =>
      (SignatureNativeRawLocalizedCodeJPreparation.slotMatching choices slots supported old).map fun matching =>
        ⟨old, matching⟩
  SignatureNativeRawSequentialCodeJApplication.query
    (fun {_ _ _ _ _} found => prepareProof choices slots supported paths operands members motives codesAt found)
    (searchMotive choices slots supported paths operands motives codesAt) paths producers decoded operands oldCodes source

def queryAll (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  (query choices slots supported paths operands members motives producers codesAt source).orElse fun _ =>
    (querySpine choices slots supported paths operands members motives producers codesAt source).orElse fun _ =>
      (querySequential choices slots supported paths operands members motives producers codesAt decoded source).orElse fun _ =>
        queryBatched choices slots supported paths operands members motives producers codesAt source

theorem querySpine_available {source : RawTerm} {located : Occurrence source}
    (found : Elimination host scope located.start located.motive located.method located.endpoint located.proof)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (ready : prepareProof choices slots supported paths operands members motives codesAt found = some prepared)
    {result : ResolvedEndpoint host site source}
    (accepted : SignatureNativeRawLocalizedCodeJInstalledProducer.readLocated located found prepared.1 producers operands
      prepared.2 = some result) :
    (querySpine choices slots supported paths operands members motives producers codesAt source).isSome :=
  queryApplications_available choices slots supported paths operands members motives codesAt _
    (SignatureNativeCodeJArgumentSpine.mem_occurrences located) found ready accepted

theorem queryAll_spine_available {source : RawTerm}
    (spine : (querySpine choices slots supported paths operands members motives producers codesAt source).isSome) :
    (queryAll choices slots supported paths operands members motives producers codesAt decoded source).isSome := by
  unfold queryAll
  cases query choices slots supported paths operands members motives producers codesAt source with
  | none =>
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp spine
    rw [read]
    rfl
  | some _ => rfl

theorem queryAll_batched_available {source : RawTerm}
    (batched : (queryBatched choices slots supported paths operands members motives producers codesAt source).isSome) :
    (queryAll choices slots supported paths operands members motives producers codesAt decoded source).isSome := by
  unfold queryAll
  cases query choices slots supported paths operands members motives producers codesAt source with
  | none =>
    cases querySpine choices slots supported paths operands members motives producers codesAt source with
    | none =>
      cases querySequential choices slots supported paths operands members motives producers codesAt decoded source with
      | none => exact batched
      | some _ => rfl
    | some _ => rfl
  | some _ => rfl

theorem queryAll_sequential_available {source : RawTerm}
    (sequential : (querySequential choices slots supported paths operands members motives producers codesAt decoded source).isSome) :
    (queryAll choices slots supported paths operands members motives producers codesAt decoded source).isSome := by
  obtain ⟨_, ready⟩ := Option.isSome_iff_exists.mp sequential
  unfold queryAll
  cases query choices slots supported paths operands members motives producers codesAt source with
  | some _ => rfl
  | none =>
    cases querySpine choices slots supported paths operands members motives producers codesAt source with
    | some _ => rfl
    | none =>
      rw [ready]
      rfl

theorem query_replays {start motive method reached proof function : RawTerm}
    (found : Elimination host scope start motive method reached proof) {packet : Packet host site proof}
    (proofRead : SignatureNativeRawGroundCodePaths.readShared paths operands proof = some packet)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (backendRead : preparePacket choices slots supported members motives found packet = some prepared)
    {result : ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))}
    (output : SignatureNativeRawLocalizedCodeJPoint.readCaptured found prepared.1 slots
      (bodyCertificate choices slots supported) prepared.2 function = some result) :
    query choices slots supported paths operands members motives producers codesAt
        (.positiveApply function (.codeJ start motive method reached proof)) =
      some result := by
  simp only [query, SignatureNativeRawLocalizedCodeJPoint.queryWith, found.replays, prepareProof, prepare,
    proofRead, Option.bind_some, backendRead, output, Option.orElse_some]

theorem query_installed_available {start motive method reached proof function : RawTerm}
    (found : Elimination host scope start motive method reached proof) {packet : Packet host site proof}
    (proofRead : SignatureNativeRawGroundCodePaths.readShared paths operands proof = some packet)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (backendRead : preparePacket choices slots supported members motives found packet = some prepared)
    {result : ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))}
    (output : SignatureNativeRawLocalizedCodeJInstalledProducer.read found prepared.1 producers operands prepared.2 function =
      some result) :
    (query choices slots supported paths operands members motives producers codesAt
      (.positiveApply function (.codeJ start motive method reached proof))).isSome := by
  simp only [query, SignatureNativeRawLocalizedCodeJPoint.queryWith, found.replays, prepareProof, prepare,
    proofRead, Option.bind_some, backendRead, output, Option.orElse_some]
  cases SignatureNativeRawLocalizedCodeJPoint.readCaptured found prepared.1 slots
    (bodyCertificate choices slots supported) prepared.2 function <;> rfl

theorem query_complete {start motive method reached proof function : RawTerm}
    (found : Elimination host scope start motive method reached proof) {packet : Packet host site proof}
    (proofRead : SignatureNativeRawGroundCodePaths.readShared paths operands proof = some packet)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (backendRead : preparePacket choices slots supported members motives found packet = some prepared)
    (producer : Producer host scope function) (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
    {chosen : SignatureSurface.MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen)
    {address : Nat} {old : Read host site (.variable address)} (present : address < scope.locals.length)
    (stored : slots.variableAt address = some old)
    (named : (Russell.decodeFibrant (ownCode found).name).family.projection.thenMap old.tree.evaluate.code.name =
      (producer.genericCode (ownCode found) fits).name)
    {cert : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)}
    (certified : bodyCertificate choices slots supported old = some cert) :
    (query choices slots supported paths operands members motives producers codesAt
      (.positiveApply function (.codeJ start motive method reached proof))).isSome := by
  obtain ⟨result, output⟩ := Option.isSome_iff_exists.mp
    (SignatureNativeRawLocalizedCodeJPoint.readCaptured_complete found prepared.1 producer fits old named slots
      (bodyCertificate choices slots supported) prepared.2 converted present stored certified)
  rw [query_replays choices slots supported paths operands members motives producers codesAt found proofRead backendRead output]
  rfl

theorem prepareProof_reflexivity {annotation start motive method reached : RawTerm}
    (found : Elimination host scope start motive method reached (.codeRefl annotation))
    {read : Read host site annotation} (source : codesAt annotation = some read)
    {prepared : (backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint}
    (accepted : SignatureNativeRawLocalizedCodeJReflexivity.prepareAt choices slots supported members motives read found = some prepared) :
    prepareProof choices slots supported paths operands members motives codesAt found = some prepared := by
  change ((SignatureNativeRawLocalizedCodeJReflexivity.prepare choices slots supported codesAt members motives found).orElse
    fun _ => SignatureNativeFixedCodeMotive.prepare found) = some prepared
  rw [SignatureNativeRawLocalizedCodeJReflexivity.prepare_replays choices slots supported codesAt members motives read found source,
    accepted]
  rfl

/-- At a fixed caller chart every original checked J has a prepared
    native interpretation. Earlier moving interpretations retain priority. -/
theorem prepareProof_fixed_available {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof)
    (fixed : SignatureNativePrefixRawCodeElimination.FixedChart site) :
    (prepareProof choices slots supported paths operands members motives codesAt found).isSome := by
  rw [prepareProof, SignatureNativeFixedCodeMotive.prepare_replays found fixed]
  cases prepare choices slots supported paths operands members motives found <;>
    cases SignatureNativeRawLocalizedCodeJReflexivity.prepare choices slots supported codesAt members motives found <;> rfl

end
end NatCubical.Glue.Sections.SignatureNativeRawInstalledLocalizedCodeJ
