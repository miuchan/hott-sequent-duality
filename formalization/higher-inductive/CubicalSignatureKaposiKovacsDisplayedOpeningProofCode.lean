import CubicalSignatureKaposiKovacsDisplayedNativeOpeningChange
import CubicalSignatureMemberIdentitySubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember ambient)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope nextScope : Scope.{u}} {P Q : Context.{u}}
  {before : Map P scope.total} {after : Map Q nextScope.total}
  {oldType nextType oldPoint nextPoint : RawTerm}
  (old : CheckedCode host before oldType) (next : CheckedCode host after nextType)
  (first : LiftedMember before old.code old.witness host oldPoint)
  (later : LiftedMember after next.code next.witness host nextPoint)

private def originalEndpoint (side : Bool) : Map (nativeOpening old first) (ambient old.code).family.total :=
  if side then (binder old first).endpoint else (binder old first).forget.thenMap first.member.term.name

private theorem moved_endpoint_read {A B : Context.{u}} (map : Map B A) (code : Map A russellUniverse.{u})
    (member : Map B (Russell.decodeFibrant code).family.total)
    (over : ∀ {d} (entry : B.At d), (member.apply entry).1 = map.apply entry) :
    (SignatureLexical.member map code member over).term.name.thenMap (originalRead (map.thenMap code)) =
      member.thenMap (originalRead code) := by
  let picked := (SignatureLexical.member map code member over).term.name
  have read : picked.thenMap (SignatureLexical.decodedMap map code).value = member :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads map code member over entry
  exact (congrArg picked.thenMap (realizedMember_universal map code)).symm.trans
    (congrArg (fun map => map.thenMap (originalRead code)) read)

private theorem proof_endpoint_read (side : Bool) :
    ((proofIdentity old first).line.endpoint side).thenMap (originalRead (proofIdentity old first).type) =
      (originalEndpoint old first side).thenMap (originalRead old.code.name) := by
  let forget := (binder old first).forget
  cases side
  · exact moved_endpoint_read forget old.code.name (forget.thenMap first.member.term.name)
      (fun entry => first.member.atParameter (forget.apply entry))
  · exact moved_endpoint_read forget old.code.name (binder old first).endpoint (binder old first).endpoint_over

variable (native : Map nextScope.total scope.total)
  (kind : native.thenMap old.code.name = next.code.name)
  (nativePoint : later.member.term.name.thenMap (originalRead next.code.name) =
    (native.thenMap first.member.term.name).thenMap (originalRead old.code.name))

abbrev nativeMotiveProjection := (nativePointedChange old next first later native kind nativePoint).basedMap

private theorem opened_endpoint_change (side : Bool) :
    (originalEndpoint next later side).thenMap (nativeValues old next native kind).value =
      (nativeMotiveProjection old next first later native kind nativePoint).thenMap (originalEndpoint old first side) := by
  apply Map.equal_of_apply_eq
  intro d entry
  let map := nativePointedChange old next first later native kind nativePoint
  cases side
  · exact map.point entry.parameter
  · exact (map.values.value.natural entry.path (CubeSub.close true)).symm

private theorem opened_member_change (side : Bool) :
    ((nativeMotiveProjection old next first later native kind nativePoint).thenMap (originalEndpoint old first side)).thenMap
      (originalRead old.code.name) = (originalEndpoint next later side).thenMap (originalRead next.code.name) :=
  (congrArg (fun name => name.thenMap (originalRead old.code.name))
    (opened_endpoint_change old next first later native kind nativePoint side)).symm.trans
    (congrArg (originalEndpoint next later side).thenMap (native_values_read old next native kind))

/-- The actual proof type in the later motive is the strict
substitution of the old proof type. Both signed endpoints come from
the original function argument and its bound proof. -/
theorem opened_identity_change :
    (proofIdentity old first).substitute (nativeMotiveProjection old next first later native kind nativePoint) =
      proofIdentity next later := by
  let pull := nativeMotiveProjection old next first later native kind nativePoint
  let original := proofIdentity old first
  have code : (original.substitute pull).type = (proofIdentity next later).type :=
    congrArg (binder next later).forget.thenMap kind
  have ends (side : Bool) : ((original.substitute pull).line.endpoint side).thenMap
      (originalRead (original.substitute pull).type) = ((proofIdentity next later).line.endpoint side).thenMap
        (originalRead (proofIdentity next later).type) :=
    (original.substitute_endpoint pull side).trans
      ((congrArg pull.thenMap (proof_endpoint_read old first side)).trans
        ((opened_member_change old next first later native kind nativePoint side).trans
          (proof_endpoint_read next later side).symm))
  exact MemberIdentity.eq_of_endpoints code (ends false) (ends true)

theorem opened_proof_code_change :
    proofCode next later = (nativeMotiveProjection old next first later native kind nativePoint).thenMap (proofCode old first) :=
  (congrArg MemberIdentity.code (opened_identity_change old next first later native kind nativePoint)).symm.trans
    ((proofIdentity old first).substitute_code (nativeMotiveProjection old next first later native kind nativePoint))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
