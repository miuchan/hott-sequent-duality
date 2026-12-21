import CubicalSignatureKaposiKovacsDisplayedConstantMotiveBetaChart
import CubicalSignatureKaposiKovacsDisplayedMemberJNativeSpecialization
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJNativeSpecialization

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr MemberIdentity)
open SignatureSurface (MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedBetaReading (nativeBeta nativeWhole)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (universeRead)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambientMap ambient_value_at classify_decoded reindex_fibrant encoded_reindex_coordinates)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {X : Context.{u}} {binder : Binder X} (motive : MotiveJudgement binder)

private abbrev identity := nativeBetaIdentity motive
private abbrev originalLine := motive.decoded.motive.betaLine
private abbrev originalCompact := SmallDisplayedPaths.fibrant motive.family (originalLine motive)
private abbrev identityCompact := SmallDisplayedPaths.fibrant (identity motive).ambient (identity motive).line

private theorem beta_ambient : motive.family.reindex binder.refl = (identity motive).ambient :=
  motive.decoded.decode_substitute binder.refl

/-- Read the ordinary beta identity's value using the actual native
motive's chosen ambient family along reflexivity. -/
abbrev betaAmbientProjection :=
  ambientMap motive.family (identity motive).ambient binder.refl (beta_ambient motive)

private theorem beta_line {d : Nat} (entry : X.At d) :
    binder.refl.apply ((identity motive).line.line entry) = (originalLine motive).line entry :=
  (binder.refl.natural entry CubeSub.weaken).symm

private theorem beta_ends {d : Nat} (entry : X.At d) (side : Bool) :
    (betaAmbientProjection motive).value.apply (((identity motive).line.endpoint side).apply entry) =
      ((originalLine motive).endpoint side).apply entry := by
  let first := ((identity motive).line.endpoint side).apply entry
  let next := ((originalLine motive).endpoint side).apply entry
  apply ambient_value_at motive.family (identity motive).ambient binder.refl (beta_ambient motive) first next
  · have firstAt : first.1 = entry :=
      ((identity motive).line.endpoint_at side entry).trans (restrict_weaken_close X entry side)
    have nextAt : next.1 = binder.refl.apply entry :=
      ((originalLine motive).endpoint_at side entry).trans (restrict_weaken_close binder.scope (binder.refl.apply entry) side)
    exact (congrArg binder.refl.apply firstAt).trans nextAt.symm
  · exact (congrArg (fun map => map.apply first) (classify_decoded (identity motive).type)).trans
      ((congrArg (fun map => map.apply entry) (native_beta_endpoints motive side)).trans
        (congrArg (fun map => map.apply next) (classify_decoded motive.code)).symm)

private theorem same_compact :
    (originalCompact motive).reindex (Map.identityMap X) = identityCompact motive :=
  reindex_fibrant motive.family (identity motive).ambient (originalLine motive) (identity motive).line
    (Map.identityMap X) binder.refl (beta_ambient motive) (beta_line motive) (beta_ends motive)

private abbrev compactProjection :=
  (originalCompact motive).family.realizedMap (Map.identityMap X) (congrArg Fibrant.family (same_compact motive))

private theorem section_cast_payload {X : Context.{u}} {before next : Fibrant.{u+1,u} X}
    (same : before = next) (value : SectionAt before) {d : Nat} (entry : X.At d) :
    HEq ((cast (congrArg SectionAt same) value).term.name.apply entry).2 (value.term.name.apply entry).2 := by
  cases same
  rfl

private def castTotal {X : Context.{u}} {before next : Fibrant.{u+1,u} X} (same : before = next) :
    Map before.family.total next.family.total :=
  same ▸ Map.identityMap _

private theorem section_cast_name {X : Context.{u}} {before next : Fibrant.{u+1,u} X}
    (same : before = next) (value : SectionAt before) :
    (cast (congrArg SectionAt same) value).term.name = value.term.name.thenMap (castTotal same) := by
  cases same
  rfl

/-- The chosen native proof in the original beta code can be read in
the ordinary native identity code by literal transport. -/
def readBetaIdentity (proof : MemberAt motive.betaCode) : MemberAt (identity motive).code :=
  native_beta_code motive ▸ proof

private theorem member_cast_eq {X : Context.{u}} {old next : Map X russellUniverse.{u}}
    (same : old = next) (proof : MemberAt old) :
    (show MemberAt next from same ▸ proof) =
      cast (congrArg SectionAt (congrArg Russell.decodeFibrant same)) proof := by
  cases same
  rfl

private theorem betaIdentity_as_section (proof : MemberAt motive.betaCode) :
    readBetaIdentity motive proof =
      cast (congrArg SectionAt (congrArg Russell.decodeFibrant (native_beta_code motive))) proof :=
  member_cast_eq (native_beta_code motive) proof

private theorem projected_compact_member (proof : MemberAt motive.betaCode) {d : Nat} (entry : X.At d) :
    (compactProjection motive).value.apply
        ((cast (congrArg SectionAt (identity motive).code_decodes) (readBetaIdentity motive proof)).term.name.apply entry) =
      (cast (congrArg SectionAt motive.betaCode_decodes) proof).term.name.apply entry := by
  let converted := readBetaIdentity motive proof
  let before := cast (congrArg SectionAt motive.betaCode_decodes) proof
  let next := cast (congrArg SectionAt (identity motive).code_decodes) converted
  let projection := compactProjection motive
  have fits : (projection.value.apply (next.term.name.apply entry)).1 = (before.term.name.apply entry).1 :=
    (projection.over _).trans ((next.atParameter entry).trans (before.atParameter entry).symm)
  have value := (originalCompact motive).family.realizedMap_value (Map.identityMap X)
    (congrArg Fibrant.family (same_compact motive)) (next.term.name.apply entry)
  have sameRead : HEq (converted.term.name.apply entry).2 (proof.term.name.apply entry).2 := by
    change HEq ((readBetaIdentity motive proof).term.name.apply entry).2 (proof.term.name.apply entry).2
    rw [betaIdentity_as_section]
    exact section_cast_payload (congrArg Russell.decodeFibrant (native_beta_code motive)) proof entry
  exact Sigma.ext fits (value.trans
    ((section_cast_payload (identity motive).code_decodes converted entry).trans
      (sameRead.trans (section_cast_payload motive.betaCode_decodes proof entry).symm)))

/-- Both readings of the actual proof return the same whole ordinary
cube after the original ambient projection, including all coordinates. -/
theorem beta_identity_cube_of_member (proof : MemberAt motive.betaCode) {d : Nat} (entry : X.At d) :
    (betaAmbientProjection motive).value.apply
      (((identity motive).proofDecode.apply ((readBetaIdentity motive proof).term.name.apply entry)).2.value) =
    ((SmallDisplayedPaths.encodeMap motive.family (originalLine motive)).apply
      ((cast (congrArg SectionAt motive.betaCode_decodes) proof).term.name.apply entry)).2.value := by
  let converted := readBetaIdentity motive proof
  let chosen := (cast (congrArg SectionAt (identity motive).code_decodes) converted).term.name.apply entry
  let encode := SmallDisplayedPaths.encodeMap motive.family (originalLine motive)
  have retains := encoded_reindex_coordinates motive.family (identity motive).ambient
    (originalLine motive) (identity motive).line (Map.identityMap X) binder.refl (beta_ambient motive)
    (beta_line motive) (beta_ends motive) chosen
  have decoded (member : MemberAt (identity motive).code) :
      (identity motive).proofDecode.apply (member.term.name.apply entry) =
        (SmallDisplayedPaths.encodeMap (identity motive).ambient (identity motive).line).apply
          ((cast (congrArg SectionAt (identity motive).code_decodes) member).term.name.apply entry) :=
    congrArg (fun map => map.apply entry) ((identity motive).proof_decode_eq_member member)
  exact (congrArg (fun value => (betaAmbientProjection motive).value.apply value.2.value) (decoded converted)).trans
    (retains.symm.trans (congrArg (fun value => (encode.apply value).2.value) (projected_compact_member motive proof entry)))

/-- Compose the native β comparison with an exact identification
    of its ordinary identity by the two specialized endpoints. -/
def readBetaAtIdentity (named : MemberIdentity X) (same : identity motive = named)
    (proof : MemberAt motive.betaCode) : MemberAt named.code :=
  ((native_beta_code motive).trans (congrArg MemberIdentity.code same)) ▸ proof

section Actual

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total} {source : RawTerm}
  (motive : MotiveJudgement binder) (body : Expr motive.code) (method : Expr motive.method)
  (checked : RawTerm.elaborate host scope source = some (.core (SignatureSurface.Binding.beta motive body method)))

/-- At the kernel's chosen computation proof, the native identity's
selected cube is the ordinary beta cube read by the displayed frame. -/
theorem native_beta_identity_cube {d : Nat} (entry : scope.total.At d) :
    (betaAmbientProjection motive).value.apply ((nativeBetaIdentity motive).proofDecode.apply
      ((readBetaIdentity motive (nativeBeta motive body method checked).member).term.name.apply entry)).2.value =
    ((nativeWhole motive body method checked).apply entry).2.value := by
  let proof := (nativeBeta motive body method checked).member
  let encode := SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine
  exact (beta_identity_cube_of_member motive proof entry).trans
    (congrArg (fun map => (encode.apply (map.apply entry)).2.value)
      (section_cast_name motive.betaCode_decodes proof))

theorem native_beta_identity_universal_cube {d : Nat} (entry : scope.total.At d) :
    (universeRead (nativeBetaIdentity motive).type).apply ((nativeBetaIdentity motive).proofDecode.apply
      ((readBetaIdentity motive (nativeBeta motive body method checked).member).term.name.apply entry)).2.value =
    (universeRead motive.code).apply ((nativeWhole motive body method checked).apply entry).2.value := by
  let selected := ((nativeBetaIdentity motive).proofDecode.apply
    ((readBetaIdentity motive (nativeBeta motive body method checked).member).term.name.apply entry)).2.value
  exact (congrArg (fun map => map.apply selected) (realizedMember_universal binder.refl motive.code)).symm.trans
    (congrArg (universeRead motive.code).apply (native_beta_identity_cube motive body method checked entry))

/-- The full universe read is unchanged when the identity is written
    using other exact representatives of its two endpoints. -/
theorem native_beta_named_identity_universal_cube (named : MemberIdentity scope.total)
    (same : nativeBetaIdentity motive = named) {d : Nat} (entry : scope.total.At d) :
    (universeRead named.type).apply (named.proofDecode.apply
      ((readBetaAtIdentity motive named same (nativeBeta motive body method checked).member).term.name.apply entry)).2.value =
    (universeRead motive.code).apply ((nativeWhole motive body method checked).apply entry).2.value := by
  subst named
  exact native_beta_identity_universal_cube motive body method checked entry

end Actual
end

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain source call betaSource betaNative betaFrame)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDerivedJ (native)
open SignatureKaposiKovacsDisplayedTermIdentity (memberBeta_replay)

noncomputable section

private abbrev oldNative := native domain chosenPoint domain chosenPoint
private abbrev oldMotive := oldNative.reading.data

theorem actual_beta_identity
    (lower : LiftedMember erase domain.code domain.witness host source) :
    nativeBetaIdentity oldMotive = SignatureKaposiKovacsDisplayedSmallIdentity.identity domain lower chosenPoint := by
  let reading := (call chosenPoint).reading
  have selected : memberRead lower.member = memberRead reading.ordinaryMember :=
    (member_lift_reads domain reading lower).trans
      ((congrArg (fun map => map.thenMap (universeRead reading.code.name)) reading.ordinary_reads.symm).trans
        (congrArg reading.ordinaryMember.term.name.thenMap (realizedMember_universal reading.change reading.code.name)))
  apply MemberIdentity.eq_of_endpoints beta_type_at_reflexivity
  · exact old_beta_lower.trans selected.symm
  · exact old_beta_upper

theorem actual_beta_identity_universal_cube
    (lower : LiftedMember erase domain.code domain.witness host source) {d : Nat} (entry : previous.total.At d) :
    let named := SignatureKaposiKovacsDisplayedSmallIdentity.identity domain lower chosenPoint
    let chosen := readBetaAtIdentity oldMotive named (actual_beta_identity lower) (betaNative chosenPoint).member
    (universeRead named.type).apply (named.proofDecode.apply (chosen.term.name.apply entry)).2.value =
      (universeRead oldMotive.code).apply
        ((nativeWhole oldMotive oldNative.reading.body oldNative.reading.converted
          (memberBeta_replay domain.checked chosenPoint.reads oldNative.reading)).apply entry).2.value :=
  native_beta_named_identity_universal_cube oldMotive oldNative.reading.body oldNative.reading.converted
    (memberBeta_replay domain.checked chosenPoint.reads oldNative.reading) (SignatureKaposiKovacsDisplayedSmallIdentity.identity domain lower chosenPoint)
    (actual_beta_identity lower) entry

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJNativeSpecialization
