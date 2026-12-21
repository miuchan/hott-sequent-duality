import CubicalSignatureNativeRawMemberProof
import CubicalSignatureNativeLocalizedMemberJ

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedElaboration

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism totals)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixResolvedMemberJCall (center accepted RepresentedProof)
open SignatureNativePrefixNativeResolvedCall (chosen)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead readJ)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawMemberElimination (AtMotive readStart readMotive)
open SignatureNativeRawMemberProof (CompactReader proofMotion representedProof)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeResolutionLocalization (Roof)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} (type : CodeRead host site domain)

/-- The original accepted invocation and its semantic inputs. The output
is evaluated by a strict roof over the original site. -/
structure Checked where
  start : Endpoint type first
  call : JRead host scope (center type start).start motive method last proof
  prepared : AtMotive (motive := motive) (method := method) type start
  represented : RepresentedProof type start call

namespace Checked

variable {type} (checked : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)

abbrev original := accepted type checked.start checked.call

def evaluate : Roof site.input (totals P.paths) :=
  SignatureNativeLocalizedMemberJ.roof type checked.start checked.call checked.prepared.code.index
    (checked.prepared.names (chosen type checked.start checked.call)) checked.prepared.method checked.prepared.typed
    checked.represented

end Checked

variable (body : ∀ start : Endpoint type first, Option (CodeRead host (opened type start) motive))
  (lower : Member host site first) (source : Member host site last) (base : Member host site method)
  (typed : source.index = type.index)
  (proofs : CompactReader (first := first) (motive := motive) (method := method) (proof := proof) type source typed)

/-- The written entry runs the original checker and interprets its selected
compact proof over the original site. It can return a localized evaluation
as soon as the checked compact argument has the required base. -/
def elaborate : Option (Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type) := by
  classical
  exact (readStart type lower).bind fun start =>
    (readJ host scope (center type start).start motive method last proof).bind fun call =>
      (body start).bind fun code =>
        (readMotive type start code base).bind fun prepared =>
          (proofs start call).bind fun read =>
            if sectionAt : read.index = Morphism.id site.input then
              some ⟨start, call, prepared, representedProof type start call source typed read sectionAt⟩
            else none

theorem elaborate_replays {start : Endpoint type first} (startRead : readStart type lower = some start)
    (call : JRead host scope (center type start).start motive method last proof)
    (prepared : AtMotive (motive := motive) (method := method) type start)
    (bodyRead : body start = some prepared.code) (baseRead : base = prepared.method)
    (proofRead : ValueRead (proofMotion type start call source typed) host site proof)
    (found : proofs start call = some proofRead) (sectionAt : proofRead.index = Morphism.id site.input) :
    elaborate type body lower source base typed proofs =
      some ⟨start, call, prepared, representedProof type start call source typed proofRead sectionAt⟩ := by
  classical
  simp only [elaborate, startRead, Option.bind_some, call.replay, bodyRead, baseRead,
    SignatureNativeRawMemberElimination.readMotive_replays, found, dite_eq_left sectionAt]

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedElaboration
