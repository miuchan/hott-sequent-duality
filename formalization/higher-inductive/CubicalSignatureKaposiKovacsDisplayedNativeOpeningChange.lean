import CubicalSignatureKaposiKovacsDisplayedPointedChange
import CubicalSignatureKaposiKovacsDisplayedProofMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed pointPredicate)
open BasedIdentity (PointedFamily PointedMap)

universe u

noncomputable section

variable {host : Host.{u}} {scope nextScope : Scope.{u}} {P Q : Context.{u}}
  {before : Map P scope.total} {after : Map Q nextScope.total}
  {oldType nextType oldPoint nextPoint : RawTerm}
  (old : CheckedCode host before oldType) (next : CheckedCode host after nextType)
  (first : LiftedMember before old.code old.witness host oldPoint)
  (later : LiftedMember after next.code next.witness host nextPoint)
  (native : Map nextScope.total scope.total)
  (kind : native.thenMap old.code.name = next.code.name)

include kind in
private theorem native_ambient : (ambient old.code).reindex native = ambient next.code :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose old.code.name native).trans
    (congrArg Russell.decodeFibrant kind)

abbrev nativeValues := (ambient old.code).family.realizedMap native
  (congrArg Fibrant.family (native_ambient old next native kind))

abbrev originalRead {A : Context.{u}} (code : Map A russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap code).value

theorem native_values_read : (nativeValues old next native kind).value.thenMap (originalRead old.code.name) =
    originalRead next.code.name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let map := nativeValues old next native kind
  have value := (ambient old.code).family.realizedMap_value native
    (congrArg Fibrant.family (native_ambient old next native kind)) entry
  have name := congrArg (fun code => code.apply entry.1) kind
  exact Sigma.ext ((congrArg old.code.name.apply (map.over entry)).trans name) value

variable (nativePoint : later.member.term.name.thenMap (originalRead next.code.name) =
  (native.thenMap first.member.term.name).thenMap (originalRead old.code.name))

def nativePointedChange : PointedMap (binder next later).pointed (binder old first).pointed native where
  values := nativeValues old next native kind
  point entry := by
    apply (Russell.decoded.reindexLift old.code.name).ext
    · exact ((nativeValues old next native kind).over (later.member.term.name.apply entry)).trans
        ((congrArg native.apply (later.member.atParameter entry)).trans (first.member.atParameter (native.apply entry)).symm)
    · exact (congrArg (fun name => name.apply (later.member.term.name.apply entry))
        (native_values_read old next native kind)).trans (congrArg (fun name => name.apply entry) nativePoint)

theorem original_member_in_prefix {domain : SignatureSurface.Term scope.total russellUniverse.{u}}
    (parameter : Map P scope.total) (member : SignatureSurface.MemberAt domain.name) :
    (memberInPrefix parameter domain member).thenMap (readRelativeMember parameter domain) =
      (parameter.thenMap member.term.name).thenMap (originalRead domain.name) :=
  Map.equal_of_apply_eq fun entry => congrArg (originalRead domain.name).apply
    (memberInPrefix_original parameter domain member entry)

variable (parameter : Map Q P) (square : parameter.thenMap before = after.thenMap native)

include nativePoint square in
theorem pulled_point_read : (memberInPrefix after next.code later.member).thenMap (readRelativeMember after next.code) =
    (parameter.thenMap (memberInPrefix before old.code first.member)).thenMap (readRelativeMember before old.code) :=
  (original_member_in_prefix after later.member).trans
    ((congrArg after.thenMap nativePoint).trans
      ((congrArg (fun name => name.thenMap (first.member.term.name.thenMap (originalRead old.code.name))) square.symm).trans
        (congrArg parameter.thenMap (original_member_in_prefix before first.member).symm)))

variable (names : parameter.thenMap (before.thenMap old.code.name) = after.thenMap next.code.name)
  (predicates : PredicateAt.ofWitness old.witness parameter = PredicateAt.ofWitness next.witness (Map.identityMap Q))
  (displayedPoint : ∀ {d : Nat} (entry : Q.At d), HEq (later.lift.apply entry).2 (first.lift.apply (parameter.apply entry)).2)

/-- Opening a proof after a declaration commutes with both projections.
The comparison is equality of based contexts and uses the whole path
coordinate at every dimension. -/
theorem opened_change_commutes :
    (displayedOpeningChange old next first later parameter names predicates
      (pulled_point_read old next first later native nativePoint parameter square) displayedPoint).thenMap
        (eraseOpening old first) =
    (eraseOpening next later).thenMap (nativePointedChange old next first later native kind nativePoint).basedMap := by
  let display := displayedAmbientChange old next parameter names predicates
  let ordinary := ordinaryChange old next parameter names
  let chosen := nativeValues old next native kind
  let projection := (ambient old.code).family.reindexFamilyMap before
  let nextProjection := (ambient next.code).family.reindexFamilyMap after
  let relative := (pointPredicate next).family.projection
  have values : ordinary.value.thenMap projection.value = nextProjection.value.thenMap chosen.value := by
    apply Map.equal_of_apply_eq
    intro d entry
    apply (Russell.decoded.reindexLift old.code.name).ext
    · have first := (projection.over (ordinary.value.apply entry)).trans (congrArg before.apply (ordinary.over entry))
      have second := (chosen.over (nextProjection.value.apply entry)).trans (congrArg native.apply (nextProjection.over entry))
      exact first.trans ((congrArg (fun name => name.apply entry.1) square).trans second.symm)
    · have first := congrArg (fun name => name.apply entry)
        (ambient_member_exact before after old.code next.code parameter names)
      have second := congrArg (fun name => name.apply (nextProjection.value.apply entry))
        (native_values_read old next native kind)
      exact first.trans second.symm
  have entire : display.value.thenMap (eraseValue old first) = (eraseValue next later).thenMap chosen.value := by
    apply Map.equal_of_apply_eq
    intro d entry
    exact (congrArg projection.value.apply (display.over entry)).trans
      (congrArg (fun read => read.apply (relative.apply entry)) values)
  apply Map.equal_of_apply_eq
  intro d entry
  exact PointedFamily.Based.equal (congrArg (fun name => name.apply entry.parameter) square)
    (congrArg (fun name => name.apply entry.path) entire)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
