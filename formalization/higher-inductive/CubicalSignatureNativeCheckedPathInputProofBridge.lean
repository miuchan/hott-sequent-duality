import CubicalSignatureNativeCheckedPathInputApplication

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputProofBridge

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host)
open SignatureKaposiKovacsDecodedFields (Decoded Field FibreLine)
open SignatureNativeMemberPathTraceMaps
  (Realization beforePath pathDomain pathCode meaning)
open SignatureNativeCheckedPathInputApplication (proofLine)

universe u

noncomputable section

/-- Move a member to a name of the same code, then read through its actual pullback projection. -/
theorem realized_cast_apply {A P : Context.{u}} (code : Map A russellUniverse.{u}) (sample : Map P A)
    {named : Map P russellUniverse.{u}} (same : sample.thenMap code = named)
    (familyEq : (Russell.decodeFibrant code).family.reindex sample = (Russell.decodeFibrant named).family)
    (member : MemberAt (sample.thenMap code)) {d : Nat} (point : P.At d) :
    ((Russell.decodeFibrant code).family.realizedMap sample familyEq).value.apply
      ((cast (congrArg MemberAt same) member).term.name.apply point) =
      (SignatureLexical.decodedMap sample code).value.apply (member.term.name.apply point) := by
  cases same
  rfl

private def substitutedProof {A P : Context.{u}} (identity : MemberIdentity A) (sample : Map P A)
    (field : Field (.named identity.code) sample) : MemberAt (identity.substitute sample).code :=
  cast (congrArg MemberAt (identity.substitute_code sample).symm) field.member

/-- Decoding a field, or decoding it after substitution and taking the pullback projection,
    gives the same entire path in the original displayed family. -/
theorem field_line_projection {A P : Context.{u}} (identity : MemberIdentity A) (sample : Map P A)
    (field : Field (.named identity.code) sample) {d : Nat} (point : P.At d) :
    (identity.proofDecode.apply (field.value.apply point)).2.value =
      (SignatureLexical.decodedMap sample identity.type).value.apply
        ((FibreLine.ofProof (identity.substitute sample) (substitutedProof identity sample field)).line.value point) := by
  have selected := realized_cast_apply identity.code sample (identity.substitute_code sample).symm
    (congrArg Fibrant.family (identity.decoded_proof_substitute sample)) field.member point
  have reads := congrArg (fun map => map.apply point) (Field.member_reads (code := .named identity.code) (parameter := sample) field)
  exact (congrArg (fun value : (Russell.decodeFibrant identity.code).family.total.At d =>
    (identity.proofDecode.apply value).2.value) (selected.trans reads).symm).trans
      (identity.proof_projection_cube sample ((substitutedProof identity sample field).term.name.apply point))

variable {B : Context.{u}} (host : Host.{u})
  (reflexive : host.identity.converts (pathDomain B).name (pathDomain B).name) (source : Realization B)

private abbrev sample := source.binders.upper.lift

set_option maxHeartbeats 800000 in
/-- The proof read by the native lexical cut and the selected relative proof have the same full cube. -/
theorem line_reads {d : Nat} (point : B.At d) :
    proofLine (source.path.value.apply point) =
      (SignatureLexical.decodedMap (sample source) (pathDomain B).name).value.apply
        ((source.model host reflexive).path.line point) :=
  field_line_projection (meaning B) (sample source) source.path point

theorem sample_parameter : (sample source).thenMap (beforePath B).parameters = Map.identityMap B :=
  (congrArg (fun map => map.thenMap ((SignatureNativeMemberPathTraceMaps.afterLow B).parameters))
    source.binders.upper.lift_over).trans
    ((congrArg (fun map => map.thenMap ((SignatureNativeMemberPathTraceMaps.afterUniverse B).parameters))
      source.binders.lower.lift_over).trans source.binders.codeGraph.lift_over)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputProofBridge
