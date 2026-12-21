import CubicalSignatureKaposiKovacsDisplayedOpeningProofCode
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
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

private theorem native_proof_decoded {d : Nat} (entry : (nativeOpening old first).At d) :
    (SignatureLexical.decodedMap (binder old first).forget old.code.name).value.apply
      (((proofIdentity old first).proofDecode.apply ((nativeProof old first).term.name.apply entry)).2.value) = entry.path := by
  have decode := (proofIdentity old first).proof_decode_eq_member (nativeProof old first)
  exact (congrArg (fun (map : Map (nativeOpening old first) (proofIdentity old first).line.displayed.total) =>
    (SignatureLexical.decodedMap (binder old first).forget old.code.name).value.apply (map.apply entry).2.value) decode).trans
      (native_proof_cube old first entry)

variable (native : Map nextScope.total scope.total)
  (kind : native.thenMap old.code.name = next.code.name)
  (nativePoint : later.member.term.name.thenMap (originalRead next.code.name) =
    (native.thenMap first.member.term.name).thenMap (originalRead old.code.name))

private abbrev pull := nativeMotiveProjection old next first later native kind nativePoint
private abbrev CodeChange := opened_identity_change old next first later native kind nativePoint
private abbrev beforeIdentity := proofIdentity old first
private abbrev afterIdentity := proofIdentity next later

private theorem ambient_triangle :
    ((beforeIdentity old first).namedAmbientProjection (pull old next first later native kind nativePoint)
      (afterIdentity next later) (CodeChange old next first later native kind nativePoint)).value.thenMap
      (SignatureLexical.decodedMap (binder old first).forget old.code.name).value =
    (SignatureLexical.decodedMap (binder next later).forget next.code.name).value.thenMap
      (nativeValues old next native kind).value := by
  let pull := pull old next first later native kind nativePoint
  let change := CodeChange old next first later native kind nativePoint
  let wide := (beforeIdentity old first).namedAmbientProjection pull (afterIdentity next later) change
  let source := SignatureLexical.decodedMap (binder old first).forget old.code.name
  let target := SignatureLexical.decodedMap (binder next later).forget next.code.name
  let narrow := nativeValues old next native kind
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift old.code.name).ext
  · have fromOld := (source.over (wide.value.apply entry)).trans (congrArg (binder old first).forget.apply (wide.over entry))
    have fromNew := (narrow.over (target.value.apply entry)).trans (congrArg native.apply (target.over entry))
    exact fromOld.trans fromNew.symm
  · have left := (congrArg wide.value.thenMap (realizedMember_universal (binder old first).forget old.code.name)).trans
      ((beforeIdentity old first).named_ambient_projection_read pull (afterIdentity next later) change)
    have right := (congrArg target.value.thenMap (native_values_read old next native kind)).trans
      (realizedMember_universal (binder next later).forget next.code.name)
    exact congrArg (fun read => read.apply entry) (left.trans right.symm)

theorem opened_proof_term_change :
    (nativeProof next later).term.name.thenMap ((beforeIdentity old first).namedProofProjection
      (pull old next first later native kind nativePoint) (afterIdentity next later)
      (CodeChange old next first later native kind nativePoint)).value =
    (pull old next first later native kind nativePoint).thenMap (nativeProof old first).term.name := by
  let pull := pull old next first later native kind nativePoint
  let change := CodeChange old next first later native kind nativePoint
  let before := beforeIdentity old first
  let after := afterIdentity next later
  let projection := before.namedProofProjection pull after change
  let wide := before.namedAmbientProjection pull after change
  let narrow := nativeValues old next native kind
  let erase := SignatureLexical.decodedMap (binder old first).forget old.code.name
  apply Map.equal_of_apply_eq
  intro d entry
  let generic := (nativeProof next later).term.name.apply entry
  let previous := pull.apply entry
  let left := projection.value.apply generic
  let right := (nativeProof old first).term.name.apply previous
  have site : left.1 = right.1 := (projection.over generic).trans
    ((congrArg pull.apply ((nativeProof next later).atParameter entry)).trans ((nativeProof old first).atParameter previous).symm)
  apply before.proof_decode_injective site
  apply (SignatureLexical.decodedLift (binder old first).forget old.code.name).ext
  · let firstRead := before.proofDecode.apply left
    let nextRead := before.proofDecode.apply right
    have same := (before.proof_decode_parameter left).trans (site.trans (before.proof_decode_parameter right).symm)
    exact firstRead.2.atLine.trans ((congrArg before.line.line same).trans nextRead.2.atLine.symm)
  · have cube := before.named_proof_projection_cube pull after change generic
    have projections := congrArg (fun name => name.apply (after.proofDecode.apply generic).2.value)
      (ambient_triangle old next first later native kind nativePoint)
    exact (congrArg erase.value.apply cube).trans (projections.trans
      ((congrArg narrow.value.apply (native_proof_decoded next later entry)).trans (native_proof_decoded old first previous).symm))

/-- At the later motive, the original proof member is preserved as
the same complete cube in the universe, with its strict retyped code. -/
theorem opened_proof_member_change :
    (nativeProof next later).term.name.thenMap (originalRead (proofCode next later)) =
      (pull old next first later native kind nativePoint).thenMap
        ((nativeProof old first).term.name.thenMap (originalRead (proofCode old first))) :=
  (congrArg (nativeProof next later).term.name.thenMap
    ((beforeIdentity old first).named_proof_projection_read (pull old next first later native kind nativePoint)
      (afterIdentity next later) (CodeChange old next first later native kind nativePoint))).symm.trans
    (congrArg (fun name => name.thenMap (originalRead (proofCode old first)))
      (opened_proof_term_change old next first later native kind nativePoint))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
