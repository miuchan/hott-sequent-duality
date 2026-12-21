import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativeLocalizedDecodedPoint
import CubicalSignatureNativeRawComputedJRetained

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPoint

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawCodeFrontend (Read CodeSlots readProducer readProducer_replays)
open SignatureNativeRawLocalizedCodeJPositive
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {start motive method reached proof function : RawTerm} {found : Elimination host scope start motive method reached proof}
  {backend : Backend (site := site) found} (application : Application found backend function)
  (matching : EndpointSupport P backend.motiveRead.endpoint)
  (certificate : FibreCertificate (P := P) application.body.endpoint application.body.motion)

/-- The ordinary decoded declaration uses the actual all-filler arity.
Its lexical formation is the original checked positive cut. -/
def point : SignatureNativeLocalizedDecodedPoint.Checked host site (.positiveApply function (.codeJ start motive method reached proof)) where
  resolution := (roof found backend).resolution
  endpoint := application.endpoint
  motion := application.motion
  support := occurrenceSupported found backend matching
  certificate := application.certificate matching certificate
  code := application.result
  checked := application.checked
  select := selection found backend
  selects := selection_base found backend
  decodes := application.selected

abbrev resolved : ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof)) :=
  SignatureNativeLocalizedDecodedPoint.resolved (point application matching certificate)

theorem matches_retained_kernel :
    ∃ original : SignatureNativeRawComputedJRetained.Cut host scope function start motive method reached proof,
      SignatureNativeRawComputedJRetained.readCut host scope function start motive method reached proof = some original ∧
        original.code = application.result :=
  SignatureNativeRawComputedJRetained.Cut.complete application.checked

section Captured

variable (found) (backend)

private abbrev prior := (roof found backend).resolution.toArgument
private abbrev decoder := Russell.decodeFibrant (ownCode found).name

/-- Reading the whole computed result into its lexical binder retains
the original parameter, even on the unresolved filler arity. -/
theorem decoded_read_base (X : P.models.Obj) :
    (decodedRead found backend X).thenMap (decoder found).family.projection = ((prior found backend).map X).thenMap (site.chart X) :=
  SignatureNativePrefixResolvedCodeJOperand.read_base found backend.center backend.motiveRead backend.motion backend.methodRead backend.path X

variable (producer : Producer host scope function)
  (fits : producer.change.thenMap producer.domain.name = (ownCode found).name)
  {slot : Nat} (old : Read host site (.variable slot))
  (named : (decoder found).family.projection.thenMap old.tree.evaluate.code.name = (producer.genericCode (ownCode found) fits).name)

/-- Recover a captured generic result from its actual old lexical slot.
The body is still pulled along the whole localized J argument. -/
def capturedBody : Body found backend producer fits where
  endpoint := reindex old.tree.evaluate.endpoint (resultProjection found backend)
  motion := reindexMotions old.tree.evaluate.endpoint (resultProjection found backend) (old.tree.motions old.leaves)
  reads X := by
    let take := (operandMap found backend).map X
    have projects := congrArg (fun map => map.map X)
      (SignatureNativePrefixResolvedCodeJOperand.operand_over found backend.center backend.motiveRead backend.motion
        backend.methodRead backend.path)
    exact (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
      ((congrArg take.thenMap ((SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
        (congrArg ((resultProjection found backend).map X).thenMap (Russell.classify_decodeFibrant _)))).trans
        ((congrArg (fun map => map.thenMap ((site.chart X).thenMap old.tree.evaluate.code.name)) projects).trans
          ((congrArg (fun map => map.thenMap old.tree.evaluate.code.name) (decoded_read_base found backend X).symm).trans
            (congrArg (decodedRead found backend X).thenMap named))))

def capturedCertificate (matching : EndpointSupport P backend.motiveRead.endpoint)
    (original : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)) :
    FibreCertificate (P := P) (capturedBody found backend producer fits old named).endpoint
      (capturedBody found backend producer fits old named).motion :=
  original.reindex (resultProjection found backend) (resultSupported found backend matching) (P.generated_supported site.generated)

variable (codes : CodeSlots host site)
  (certificates : ∀ {slot : Nat} (old : Read host site (.variable slot)),
    Option (FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)))

private def fromSlot (matching : EndpointSupport P backend.motiveRead.endpoint) (address : Nat)
    {chosen : SignatureSurface.MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen) :
    Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact match codes.variableAt address with
  | none => none
  | some old =>
    if named : (decoder found).family.projection.thenMap old.tree.evaluate.code.name = (producer.genericCode (ownCode found) fits).name then
      (certificates old).map fun certified =>
        let application : Application found backend function := ⟨producer, fits, chosen, converted, capturedBody found backend producer fits old named⟩
        resolved application matching (capturedCertificate found backend producer fits old named matching certified)
    else none

/-- Search the current code slots for a certified captured generic
body, and install its genuinely localized application as the ordinary
decoded point. This works even when no selected J map is strict. -/
def readCaptured (matching : EndpointSupport P backend.motiveRead.endpoint) (function : RawTerm) :
    Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof))) := by
  classical
  exact match readProducer host scope function with
  | none => none
  | some producer =>
    if fits : producer.change.thenMap producer.domain.name = (ownCode found).name then
      match (host.identity.member (jMember found)).attach with
      | none => none
      | some selected => (List.range scope.locals.length).findSome? fun address =>
        fromSlot found backend producer fits codes certificates matching address selected.property
    else none

include producer fits named in
theorem readCaptured_complete (matching : EndpointSupport P backend.motiveRead.endpoint)
    {chosen : SignatureSurface.MemberAt (ownCode found).name} (converted : host.identity.member (jMember found) = some chosen)
    (present : slot < scope.locals.length) (stored : codes.variableAt slot = some old)
    {certified : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)}
    (supported : certificates old = some certified) : (readCaptured found backend codes certificates matching function).isSome := by
  classical
  simp only [readCaptured, readProducer_replays producer, dite_eq_left fits, Option.attach_eq_some _ ⟨chosen, converted⟩]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨slot, List.mem_range.mpr present, ?_⟩
  simp only [fromSlot, stored, dite_eq_left named, supported, Option.map_some, Option.isSome_some]

end Captured

/-- Select the original written J from its kernel syntax before asking
for an evaluated start, whole path, prepared motive and matching. -/
def queryWith
    (prepare : ∀ {start motive method reached proof}, (found : Elimination host scope start motive method reached proof) →
      Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint)) :
    (∀ {start motive method reached proof}, (found : Elimination host scope start motive method reached proof) →
      (backend : Backend (site := site) found) → EndpointSupport P backend.motiveRead.endpoint → (function : RawTerm) →
      Option (ResolvedEndpoint host site (.positiveApply function (.codeJ start motive method reached proof)))) →
    (source : RawTerm) → Option (ResolvedEndpoint host site source)
  | readPoint, .positiveApply function (.codeJ start motive method reached proof) =>
    match readCodeJ host scope start motive method reached proof with
    | none => none
    | some found =>
      match prepare found with
      | none => none
      | some prepared => readPoint found prepared.1 prepared.2 function
  | _, _ => none

def query (codes : CodeSlots host site)
    (certificates : ∀ {slot : Nat} (old : Read host site (.variable slot)),
      Option (FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)))
    (prepare : ∀ {start motive method reached proof}, (found : Elimination host scope start motive method reached proof) →
      Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint)) :
    (source : RawTerm) → Option (ResolvedEndpoint host site source) :=
  queryWith prepare (fun {_ _ _ _ _} found backend matching function =>
    readCaptured found backend codes certificates matching function)

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPoint
