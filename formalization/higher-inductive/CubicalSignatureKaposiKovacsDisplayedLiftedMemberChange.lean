import CubicalSignatureKaposiKovacsDisplayedIdentityCompatibility
import CubicalSignatureKaposiKovacsDisplayedNativeOpeningChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source liftAtByCode identityDomain)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix)
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed realizedMember_universal)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (transported_member_read)
open SignatureKaposiKovacsDisplayedProofMotive
  (nativePointedChange displayedPointedChange pulled_point_read opened_change_commutes originalRead eraseOpening)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureLexicalTypeClosure (Value)
open BasedIdentity (PointedMap)

universe u v w

noncomputable section

private theorem sigma_fibre {T : Type v} {F : T → Type w} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem decoded_map_fibre {X Y : Context.{u}} (change : Map Y X) (code : Map X russellUniverse.{u})
    {d : Nat} (entry : (Russell.decodeFibrant (change.thenMap code)).family.total.At d) :
    HEq (((SignatureLexical.decodedMap change code).value.apply entry).2) entry.2 :=
  let agrees := congrArg Fibrant.family
    ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  (Russell.decodeFibrant code).family.realizedMap_value change agrees entry

private theorem cast_member_fibre {X : Context.{u}} {code next : Map X russellUniverse.{u}}
    (same : code = next) (member : MemberAt code) {d : Nat} (entry : X.At d) :
    HEq ((cast (congrArg MemberAt same) member).term.name.apply entry).2 (member.term.name.apply entry).2 := by
  cases same
  rfl

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} {type source : RawTerm}
  {domain : CheckedCode host over type} {member : Reading host over source}
  (accepted : CompatibleMember domain member)

private theorem displayed_member_fibre {d : Nat} (entry : P.At d) :
    HEq (member.displayedMember.term.name.apply entry).2 (member.displayed.apply entry).2 :=
  (decoded_map_fibre member.parameter member.domain.codeAt (member.displayedMember.term.name.apply entry)).symm.trans
    (sigma_fibre (SignatureLexical.member_reads member.parameter member.domain.codeAt member.displayed (fun _ => rfl) entry))

set_option maxHeartbeats 1200000 in
/-- Conversion and Cartesian relocation of a checked displayed member
    preserve the actual fibre coordinate of its selected reading. -/
theorem lifted_fibre {d : Nat} (entry : P.At d) :
    HEq (accepted.lifted.lift.apply entry).2 (member.displayed.apply entry).2 := by
  dsimp only [lifted, liftAtByCode]
  let site := memberInPrefix over domain.code accepted.converted.member
  let moved := cast (congrArg MemberAt accepted.display) member.displayedMember
  have cartesian := decoded_map_fibre site (identityDomain domain).codeAt (moved.term.name.apply entry)
  have transported := cast_member_fibre accepted.display member.displayedMember entry
  exact cartesian.trans (transported.trans (displayed_member_fibre (member := member) entry))

/-- The converted ordinary value in the universe's original chart is
    the actual native value of the selected reading. -/
theorem native_point_read :
    accepted.lifted.member.term.name.thenMap (originalRead domain.code.name) =
      member.term.name.thenMap (originalRead member.code.name) := by
  have converted := transported_member_read (host.identity.sound accepted.converted.conversion) member.ordinaryMember
  have charts := congrArg member.ordinaryMember.term.name.thenMap (realizedMember_universal member.change member.code.name)
  have actual := congrArg (fun map => map.thenMap (originalRead member.code.name)) member.ordinary_reads
  exact converted.trans (charts.symm.trans actual)

section Weakening

variable {next : Scope.{u}} {Q : Context.{u}} {nextOver : Map Q next.total}
  (native : Map next.total scope.total) (shown : Map Q P)
  (square : shown.thenMap over = nextOver.thenMap native)
  {nextType nextSource : RawTerm} {nextDomain : CheckedCode host nextOver nextType}
  (codeRead : recheck native shown square domain nextType = some nextDomain)
  (termRead : RawTerm.elaborate host next nextSource = some (Value.weaken native member.lexical))
  (converted : Source
    (member.weaken native shown square termRead) nextDomain.code (Map.identityMap next.total))

private abbrev moved := accepted.weaken native shown square codeRead termRead converted

/-- The whole ordinary point of the relocated decoration is the
    original converted native point precomposed by the scope map. -/
theorem weaken_native_point :
    (moved accepted native shown square codeRead termRead converted).lifted.member.term.name.thenMap
        (originalRead nextDomain.code.name) =
      (native.thenMap accepted.lifted.member.term.name).thenMap (originalRead domain.code.name) :=
  ((moved accepted native shown square codeRead termRead converted).native_point_read).trans
    (congrArg native.thenMap accepted.native_point_read.symm)

/-- The retained lifted decoration transports the chosen displayed
    fibre, pointwise in every cube dimension. -/
theorem weaken_lifted_fibre {d : Nat} (entry : Q.At d) :
    HEq ((moved accepted native shown square codeRead termRead converted).lifted.lift.apply entry).2
      (accepted.lifted.lift.apply (shown.apply entry)).2 :=
  (((moved accepted native shown square codeRead termRead converted).lifted_fibre entry).trans
    (accepted.lifted_fibre (shown.apply entry)).symm)

include codeRead in
private theorem weaken_kind :
    native.thenMap domain.code.name = nextDomain.code.name :=
  (recheck_name native shown square domain nextType codeRead).symm

include codeRead in
private theorem weaken_names :
    shown.thenMap (over.thenMap domain.code.name) = nextOver.thenMap nextDomain.code.name :=
  (congrArg (fun map => map.thenMap domain.code.name) square).trans
    (congrArg nextOver.thenMap (weaken_kind native shown square codeRead))

include codeRead in
private theorem weaken_predicates :
    PredicateAt.ofWitness domain.witness shown = PredicateAt.ofWitness nextDomain.witness (Map.identityMap Q) :=
  (rechecked_predicate native shown square codeRead).symm

/-- The actual native point induces a map of pointed contexts after
    the recheck of the two written subterms. -/
def weakenNativePointedChange :
    PointedMap (binder nextDomain (moved accepted native shown square codeRead termRead converted).lifted).pointed
      (binder domain accepted.lifted).pointed native :=
  nativePointedChange domain nextDomain accepted.lifted (moved accepted native shown square codeRead termRead converted).lifted
    native (weaken_kind native shown square codeRead) (weaken_native_point accepted native shown square codeRead termRead converted)

/-- The same transport acts on the actual displayed pointed objects,
    retaining both ordinary and displayed coordinates. -/
def weakenPointedChange :
    PointedMap (displayedPointed nextDomain (moved accepted native shown square codeRead termRead converted).lifted)
      (displayedPointed domain accepted.lifted) shown :=
  let later := (moved accepted native shown square codeRead termRead converted).lifted
  displayedPointedChange domain nextDomain accepted.lifted later shown (weaken_names native shown square codeRead)
    (weaken_predicates native shown square codeRead)
    (pulled_point_read domain nextDomain accepted.lifted later native
      (weaken_native_point accepted native shown square codeRead termRead converted) shown square)
    (weaken_lifted_fibre accepted native shown square codeRead termRead converted)

/-- This is equality of the complete natural displayed point maps. -/
theorem weaken_full_lift :
    ((moved accepted native shown square codeRead termRead converted).lifted.lift).thenMap
      (weakenPointedChange accepted native shown square codeRead termRead converted).values.value =
        shown.thenMap accepted.lifted.lift :=
  Map.equal_of_apply_eq (weakenPointedChange accepted native shown square codeRead termRead converted).point

/-- The induced based maps compare the complete opened proofs, and
    their erasures commute strictly. -/
theorem weaken_opened_commutes :
    (weakenPointedChange accepted native shown square codeRead termRead converted).basedMap.thenMap
        (eraseOpening domain accepted.lifted) =
      (eraseOpening nextDomain (moved accepted native shown square codeRead termRead converted).lifted).thenMap
        (weakenNativePointedChange accepted native shown square codeRead termRead converted).basedMap := by
  let later := (moved accepted native shown square codeRead termRead converted).lifted
  exact opened_change_commutes domain nextDomain accepted.lifted later native
    (weaken_kind native shown square codeRead) (weaken_native_point accepted native shown square codeRead termRead converted)
    shown square (weaken_names native shown square codeRead) (weaken_predicates native shown square codeRead)
    (weaken_lifted_fibre accepted native shown square codeRead termRead converted)

end Weakening
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember
