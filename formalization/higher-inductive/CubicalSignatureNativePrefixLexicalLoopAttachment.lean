import CubicalSignatureNativePrefixLoopAttachment
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixLexicalLoopAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term SectionAt MemberAt)
open SignatureNativePrefixLoopAttachment (Loop projection)

universe u

noncomputable section

variable {A : Context.{u}} {code : Map A russellUniverse.{u}} (point : MemberAt code)

abbrev meaning := SignatureSurface.Binding.memberMeaning point point

abbrev family := (Russell.decodeFibrant code).family

variable {point} (proof : MemberAt (meaning point).code)

private abbrev seen := proof.term.name.thenMap (meaning point).proofDecode

private theorem seen_parameter {d : Nat} (parameter : A.At d) : (seen proof |>.apply parameter).1 = parameter :=
  ((meaning point).proof_decode_parameter (proof.term.name.apply parameter)).trans (proof.atParameter parameter)

/-- Observe the actual small identity proof as a full relative loop in
    the original decoded family. -/
def path : RelativeMapHomotopy (Map.identityMap A) (family (code := code)).projection where
  line parameter := ((seen proof).apply parameter).2.value
  lineAt parameter := (((seen proof).apply parameter).2.atLine).trans
    (congrArg (fun probe => A.restrict probe CubeSub.weaken) (seen_parameter proof parameter))
  natural parameter sub := congrArg
    (fun value : (meaning point).line.displayed.total.At _ => value.2.value) ((seen proof).natural parameter sub)

theorem path_face (side : Bool) : ((path proof).atEnd side).value = point.term.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  have chosen := ((seen proof).apply parameter).2.endpoint side
  cases side
  · exact chosen.trans (congrArg point.term.name.apply (seen_parameter proof parameter))
  · exact chosen.trans (congrArg point.term.name.apply (seen_parameter proof parameter))

/-- The original point and checked small identity have exactly the
    universal map of the raw cubical attachment over this parameter. -/
def toAttachment : FamilyMap (projection A) (family (code := code)).projection (Map.identityMap A) :=
  (Loop.ofRelative (path proof) point.term.name (Map.equal_of_apply_eq point.atParameter) (path_face proof)).name

theorem toAttachment_relative : (Loop.read (toAttachment proof)).asRelative = path proof := by
  unfold toAttachment
  rw [Loop.read_name]
  exact Loop.asRelative_ofRelative (path proof) point.term.name (Map.equal_of_apply_eq point.atParameter) (path_face proof)

variable (point)

section Decode

variable (relative : RelativeMapHomotopy (Map.identityMap A) (family (code := code)).projection)
  (ends : ∀ side, (relative.atEnd side).value = point.term.name)

private def whole : Map A (meaning point).line.displayed.total where
  apply parameter := ⟨parameter, ⟨relative.line parameter, relative.lineAt parameter, fun side => by
    have read := congrArg (fun map => map.apply parameter) (ends side)
    cases side <;> exact read⟩⟩
  natural parameter sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (relative.natural parameter sub))

private def compact : SectionAt (meaning point).family :=
  ⟨Term.named ((whole point relative ends).thenMap
    (SmallDisplayedPaths.decodeMap (meaning point).ambient (meaning point).line)), fun _ => rfl⟩

/-- Name the exact small identity of the original point at both ends. -/
def fromRelative : MemberAt (meaning point).code :=
  cast (congrArg SectionAt (meaning point).code_decodes.symm) (compact point relative ends)

private theorem seen_fromRelative : seen (fromRelative point relative ends) = whole point relative ends := by
  have checked : cast (congrArg SectionAt (meaning point).code_decodes) (fromRelative point relative ends) =
      compact point relative ends := by
    unfold fromRelative
    rw [cast_cast]
    rfl
  change (fromRelative point relative ends).term.name.thenMap (meaning point).proofDecode = _
  rw [(meaning point).proof_decode_eq_member, checked]
  exact Map.equal_of_apply_eq fun point => Sigma.ext rfl (heq_of_eq
    (SmallDisplayedPaths.Member.encode_decode (family := (meaning _).ambient) ((whole _ relative ends).apply point).2))

private theorem relative_ext {first next : RelativeMapHomotopy (Map.identityMap A) (family (code := code)).projection}
    (line : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases line
  rfl

theorem path_fromRelative : path (fromRelative point relative ends) = relative := by
  apply relative_ext
  funext degree parameter
  exact congrArg (fun map => (map.apply parameter).2.value) (seen_fromRelative point relative ends)

end Decode

/-- Recovery is exact on the entire proof name in the source universe. -/
theorem proof_name_roundtrip : (fromRelative point (path proof) (path_face proof)).term.name = proof.term.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  apply (meaning point).proof_decode_injective
  · exact ((fromRelative point (path proof) (path_face proof)).atParameter parameter).trans (proof.atParameter parameter).symm
  · exact congrArg (fun relative : RelativeMapHomotopy (Map.identityMap A) (family (code := code)).projection =>
      relative.line parameter) (path_fromRelative point (path proof) (path_face proof))

end
end NatCubical.Glue.Sections.SignatureNativePrefixLexicalLoopAttachment
