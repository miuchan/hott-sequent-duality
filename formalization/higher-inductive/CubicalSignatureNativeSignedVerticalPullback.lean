import CubicalSignatureNativeSignedCartesianRealignment
import CubicalSignatureNativeCodeLineFixedFibre
import CubicalSignatureNativePrefixSigmaEndpoints
import CubicalSignatureSmallDisplayedRequestPullback
import CubicalSignatureNativePrefixUniverseVerticalMaps

namespace NatCubical.Glue.Sections.SignatureNativeSignedVerticalPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeCodeLineFixedFibre (fixedEnds install installedInclude installMove)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativePrefixSigmaEndpoints (pack unpack pack_unpack)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixUniverseVerticalMaps (write read write_marked write_read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open OperationalHypercovers (Pullback)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {old : P.models.Obj} {L R : Line (fixedEnds ends old)} (v : Move (fixedEnds ends old) L R)
  {X : Model ends} (u : Arrow X (install ends old R))

private abbrev lower := install ends old L
private abbrev upper := install ends old R
private abbrev request := u.native.value.value
private abbrev compare := v.whole.value

private theorem vertical_over :
    (compare v).thenMap (upper (ends := ends) (R := R)).native.projection =
      (lower (ends := ends) (L := L)).native.projection :=
  Map.equal_of_apply_eq v.whole.over

private abbrev part :=
  SignatureSmallDisplayedRequestPullback.display (lower (ends := ends) (L := L)).native.family.family
    (compare v) (upper (ends := ends) (R := R)).native.projection (request u)

private abbrev partPullback :=
  SignatureSmallDisplayedRequestPullback.pullback (lower (ends := ends) (L := L)).native.family.family
    (compare v) (upper (ends := ends) (R := R)).native.projection (vertical_over v) (request u)

private abbrev partRight :=
  SignatureSmallDisplayedRequestPullback.toOriginal (lower (ends := ends) (L := L)).native.family.family
    (compare v) (upper (ends := ends) (R := R)).native.projection (request u)

variable (filled : UniformFillers (over := compare v) Cofibrations.original)

private def partUniform : UniformFillers (over := (part v u).projection) Cofibrations.original :=
  SignatureSmallDisplayedRequestPullback.uniform (lower (ends := ends) (L := L)).native.family.family
    (compare v) (upper (ends := ends) (R := R)).native.projection (vertical_over v) (request u) filled

private def relativePart : Fibrant.{u+1,u} X.native.total :=
  ⟨part v u, (partUniform v u filled).kan⟩

private abbrev basic := X.native.family.sigma (relativePart v u filled)
private abbrev packRaw := pack X.native.family (relativePart v u filled)
private abbrev unpackRaw := unpack X.native.family (relativePart v u filled)
private abbrev rawLeft := (unpackRaw v u filled).thenMap (part v u).projection
private abbrev rawRight := (unpackRaw v u filled).thenMap (partRight v u)

private theorem rawLeft_over :
    (rawLeft v u filled).thenMap X.native.projection = (basic v u filled).family.projection := rfl

private theorem raw_commutes : (rawLeft v u filled).thenMap (request u) = (rawRight v u filled).thenMap (compare v) :=
  congrArg (unpackRaw v u filled).thenMap (partPullback v u).square

private theorem rawRight_over {d : Nat} (x : (basic v u filled).family.total.At d) :
    (lower (ends := ends) (L := L)).native.projection.apply ((rawRight v u filled).apply x) =
      ((cylinder S).change u.native.old).apply x.1 :=
  (congrArg (fun m => m.apply ((rawRight v u filled).apply x)) (vertical_over v)).symm.trans
    ((congrArg (fun m => (upper (ends := ends) (R := R)).native.projection.apply (m.apply x)) (raw_commutes v u filled)).symm.trans
      (u.native.value.over ((rawLeft v u filled).apply x)))

private theorem compare_signed (side : Bool) :
    ((lower (ends := ends) (L := L)).includeEnd side).value.thenMap (compare v) =
      ((upper (ends := ends) (R := R)).includeEnd side).value :=
  (congrArg (fun m => m.thenMap (compare v)) (installedInclude ends old L side)).trans
    ((v.signed side).trans (installedInclude ends old R side).symm)

private abbrev chosenRight (side : Bool) :=
  ((ends side).change u.native.old).value.thenMap ((lower (ends := ends) (L := L)).includeEnd side).value

private theorem chosenSigns (side : Bool) :
    (X.includeEnd side).value.thenMap (request u) = (chosenRight u side).thenMap (compare v) :=
  (u.atEnd side).trans
    (congrArg ((ends side).change u.native.old).value.thenMap (compare_signed v side).symm)

private def insert (side : Bool) :
    FamilyMap ((ends side).family X.old).family.projection (basic v u filled).family.projection (endpointMap (S.space X.old) side) where
  value := ((partPullback v u).lift (X.includeEnd side).value (chosenRight u side) (chosenSigns v u side)).thenMap
    (packRaw v u filled)
  over x := by
    have reads := congrArg (fun (m : Map ((ends side).family X.old).family.total X.native.total) => m.apply x)
      ((partPullback v u).lift_left (X.includeEnd side).value (chosenRight u side) (chosenSigns v u side))
    exact (congrArg X.native.projection.apply reads).trans ((X.includeEnd side).over x)

private theorem insert_left (side : Bool) {d : Nat} (x : ((ends side).family X.old).family.total.At d) :
    (rawLeft v u filled).apply ((insert v u filled side).value.apply x) = (X.includeEnd side).value.apply x :=
  congrArg (fun m => m.apply x)
    ((partPullback v u).lift_left (X.includeEnd side).value (chosenRight u side) (chosenSigns v u side))

private theorem insert_right (side : Bool) {d : Nat} (x : ((ends side).family X.old).family.total.At d) :
    (rawRight v u filled).apply ((insert v u filled side).value.apply x) = (chosenRight u side).apply x :=
  congrArg (fun m => m.apply x)
    ((partPullback v u).lift_right (X.includeEnd side).value (chosenRight u side) (chosenSigns v u side))

private theorem raw_ext {d : Nat} {p q : (basic v u filled).family.total.At d}
    (left : (rawLeft v u filled).apply p = (rawLeft v u filled).apply q)
    (right : (rawRight v u filled).apply p = (rawRight v u filled).apply q) : p = q := by
  have equal := (partPullback v u).ext_at left right
  exact (pack_unpack X.native.family (relativePart v u filled) p).symm.trans
    ((congrArg (packRaw v u filled).apply equal).trans (pack_unpack X.native.family (relativePart v u filled) q))

private def held (side : Bool) {d : Nat} (p : (S.space X.old).At d) (x : (basic v u filled).family.total.At d)
    (over : x.1 = (endpointMap (S.space X.old) side).apply p) :=
  (X.includeEnd_lift side).lift p ((rawLeft v u filled).apply x) over

private theorem held_right (side : Bool) {d : Nat} (p : (S.space X.old).At d) (x : (basic v u filled).family.total.At d)
    (over : x.1 = (endpointMap (S.space X.old) side).apply p) :
    (chosenRight u side).apply (held v u filled side p x over) = (rawRight v u filled).apply x := by
  let a := held v u filled side p x over
  let b := (rawRight v u filled).apply x
  let source := lower (ends := ends) (L := L)
  let target := upper (ends := ends) (R := R)
  have earlier : source.native.projection.apply b = (endpointMap (S.space old) side).apply ((S.change u.native.old).apply p) :=
    (rawRight_over v u filled x).trans ((congrArg ((cylinder S).change u.native.old).apply over).trans
      (congrArg (fun m => m.apply p) ((signed S side).natural u.native.old)))
  let found := (source.includeEnd_lift side).lift ((S.change u.native.old).apply p) b earlier
  have foundReads : (source.includeEnd side).value.apply found = b :=
    (source.includeEnd_lift side).lift_value ((S.change u.native.old).apply p) b earlier
  have values : (target.includeEnd side).value.apply (((ends side).change u.native.old).value.apply a) =
      (target.includeEnd side).value.apply found :=
    (congrArg (fun m => m.apply a) (u.atEnd side)).symm.trans
      ((congrArg (request u).apply ((X.includeEnd_lift side).lift_value p ((rawLeft v u filled).apply x) over)).trans
        ((congrArg (fun m => m.apply x) (raw_commutes v u filled)).trans
          ((congrArg (compare v).apply foundReads.symm).trans (congrArg (fun m => m.apply found) (compare_signed v side)))))
  have names : ((ends side).change u.native.old).value.apply a = found :=
    (target.includeEnd_lift side).ext
      ((((ends side).change u.native.old).over a).trans
        ((congrArg (S.change u.native.old).apply ((X.includeEnd_lift side).lift_parameter p ((rawLeft v u filled).apply x) over)).trans
          ((source.includeEnd_lift side).lift_parameter _ _ earlier).symm)) values
  exact (congrArg (source.includeEnd side).value.apply names).trans foundReads

/-- Pulling a vertical map back along an arbitrary earlier arrow's
    line map keeps both original source displays, even when the
    earlier changes of the right leg are not Cartesian. -/
def insertLift (side : Bool) : (insert v u filled side).Lift where
  lift := held v u filled side
  lift_parameter p x over := (X.includeEnd_lift side).lift_parameter p ((rawLeft v u filled).apply x) over
  lift_value p x over := raw_ext v u filled
    ((insert_left v u filled side _).trans ((X.includeEnd_lift side).lift_value p ((rawLeft v u filled).apply x) over))
    ((insert_right v u filled side _).trans (held_right v u filled side p x over))
  ext {_d} {a b} same read := (X.includeEnd_lift side).ext same
    ((insert_left v u filled side a).symm.trans
      ((congrArg (rawLeft v u filled).apply read).trans (insert_left v u filled side b)))

private abbrev realigned := SignatureNativeSignedCartesianRealignment.line (basic v u filled)
  (insert v u filled) (insertLift v u filled)

def object : Model ends := install ends X.old (realigned v u filled)

private abbrev chart := SignatureNativeSignedCartesianRealignment.chart (basic v u filled)
  (insert v u filled) (insertLift v u filled)

private theorem chart_signed (side : Bool) {d : Nat} (x : ((ends side).family X.old).family.total.At d) :
    (chart v u filled).forward.apply (((object v u filled).includeEnd side).value.apply x) =
      (insert v u filled side).value.apply x :=
  (congrArg (fun m => (chart v u filled).forward.apply (m.apply x))
      (installedInclude ends X.old (realigned v u filled) side)).trans
    (SignatureNativeSignedCartesianRealignment.include_reads (basic v u filled)
      (insert v u filled) (insertLift v u filled) side x)

def left : Arrow (object v u filled) X where
  native := write X.old ⟨(chart v u filled).forward.thenMap (rawLeft v u filled), fun _ => rfl⟩
  atEnd side := Map.equal_of_apply_eq fun x =>
    (congrArg (rawLeft v u filled).apply (chart_signed v u filled side x)).trans
      ((insert_left v u filled side x).trans
        (congrArg (fun m => (X.includeEnd side).value.apply (m.apply x)) ((ends side).map_id X.old).symm))

def right : Arrow (object v u filled) (lower (ends := ends) (L := L)) where
  native := ⟨u.native.old, ⟨(chart v u filled).forward.thenMap (rawRight v u filled), fun p =>
    rawRight_over v u filled ((chart v u filled).forward.apply p)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun x =>
    (congrArg (rawRight v u filled).apply (chart_signed v u filled side x)).trans (insert_right v u filled side x)

theorem left_earlier : (left v u filled).native.old = P.models.id X.old := rfl

theorem right_earlier : (right v u filled).native.old = u.native.old := rfl

/-- The two original total maps form the literal strict pullback of
    the arbitrary incoming map and the vertically marked arrow. -/
def totalPullback : TotalPullback (request u) (compare v)
    (left v u filled).native.value.value (right v u filled).native.value.value where
  square := congrArg (chart v u filled).forward.thenMap (raw_commutes v u filled)
  unpack := (partPullback v u).unpack.thenMap ((packRaw v u filled).thenMap (chart v u filled).backward)
  unpack_left := Map.equal_of_apply_eq fun p =>
    (congrArg (rawLeft v u filled).apply ((chart v u filled).forward_backward _)).trans
      (congrArg (fun m => m.apply p) (partPullback v u).unpack_left)
  unpack_right := Map.equal_of_apply_eq fun p =>
    (congrArg (rawRight v u filled).apply ((chart v u filled).forward_backward _)).trans
      (congrArg (fun m => m.apply p) (partPullback v u).unpack_right)
  unpack_pair := fun p => (congrArg (fun x => (chart v u filled).backward.apply ((packRaw v u filled).apply x))
      ((partPullback v u).unpack_pair ((unpackRaw v u filled).apply ((chart v u filled).forward.apply p)))).trans
    ((chart v u filled).backward_forward p)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev vertical := (installMove v).val

theorem square : (left v u filled).thenMap u = (right v u filled).thenMap (vertical v) :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.id_then u.native.old).trans (P.models.then_id u.native.old).symm)
    (totalPullback v u filled).square)

/-- The projection to the source of the arbitrary arrow retains
    its original mark, by literal pullback of the vertical fills. -/
theorem left_marked : SignatureNativeMixedCodeLineExtension.Marked P ends (left v u filled) := by
  let p := totalPullback v u filled
  let a := (left v u filled).native.value.value
  let toPair := TotalPullback.pair a (right v u filled).native.value.value p.square
  have uniform : UniformFillers (over := a) Cofibrations.original :=
    UniformFillers.retract (larger := (compare v).pullbackProjection (request u)) {
      intoDomain := toPair
      backDomain := p.unpack
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare x := congrArg (fun m => m.apply x) p.unpack_left
      domainCancel := p.unpack_pair
      baseCancel _ := rfl } (filled.pullback (request u))
  let other := read X.old (left v u filled).native rfl
  change (P.adjoinUniverse (cylinder S)).Marked (left v u filled).native
  exact Eq.mp (congrArg (P.adjoinUniverse (cylinder S)).Marked (write_read X.old (left v u filled).native rfl))
    ((write_marked X.old other).mpr ⟨uniform⟩)

section Cone

variable {D : Model ends} (l : Arrow D X) (r : Arrow D (lower (ends := ends) (L := L)))
  (agrees : l.thenMap u = r.thenMap (vertical v))

private abbrev nativeAgrees := congrArg (fun a => a.native.value.value) agrees

private def liftTotal : Map D.native.total (object v u filled).native.total :=
  (totalPullback v u filled).lift l.native.value.value r.native.value.value (nativeAgrees v u l r agrees)

private theorem liftTotal_left :
    (liftTotal v u filled l r agrees).thenMap (left v u filled).native.value.value = l.native.value.value :=
  (totalPullback v u filled).lift_left _ _ _

private theorem liftTotal_right :
    (liftTotal v u filled l r agrees).thenMap (right v u filled).native.value.value = r.native.value.value :=
  (totalPullback v u filled).lift_right _ _ _

include agrees in
private theorem right_base :
    r.native.old = P.models.thenDo l.native.old u.native.old :=
  (P.models.then_id r.native.old).symm.trans (congrArg (fun a => a.native.old) agrees).symm

private theorem liftTotal_signed (side : Bool) :
    (D.includeEnd side).value.thenMap (liftTotal v u filled l r agrees) =
      ((ends side).change l.native.old).value.thenMap ((object v u filled).includeEnd side).value := by
  apply (totalPullback v u filled).hom_ext
  · have oldSign :
        ((object v u filled).includeEnd side).value.thenMap (left v u filled).native.value.value =
          (X.includeEnd side).value :=
      ((left v u filled).atEnd side).trans ((congrArg (fun m => m.thenMap (X.includeEnd side).value)
        ((ends side).map_id X.old)))
    exact (congrArg (D.includeEnd side).value.thenMap (liftTotal_left v u filled l r agrees)).trans
      ((l.atEnd side).trans (congrArg ((ends side).change l.native.old).value.thenMap oldSign.symm))
  · exact (congrArg (D.includeEnd side).value.thenMap (liftTotal_right v u filled l r agrees)).trans
      ((r.atEnd side).trans
        ((congrArg (fun old => ((ends side).change old).value.thenMap ((lower (ends := ends) (L := L)).includeEnd side).value)
          (right_base v u l r agrees)).trans
          ((congrArg (fun m => m.thenMap ((lower (ends := ends) (L := L)).includeEnd side).value)
            ((ends side).map_comp l.native.old u.native.old)).trans
            (congrArg ((ends side).change l.native.old).value.thenMap ((right v u filled).atEnd side).symm))))

private def lift : Arrow D (object v u filled) where
  native := ⟨l.native.old, ⟨liftTotal v u filled l r agrees, fun x => by
    have same : (left v u filled).native.value.value.apply ((liftTotal v u filled l r agrees).apply x) =
        l.native.value.value.apply x := congrArg (fun m => m.apply x) (liftTotal_left v u filled l r agrees)
    exact (congrArg X.native.projection.apply same).trans (l.native.value.over x)⟩⟩
  atEnd := liftTotal_signed v u filled l r agrees

/-- The actual signed line pullback along a vertical marked map.
    Its original total maps form the literal presheaf pullback,
    even though the other arrow may change the earlier model. -/
def pullback : Pullback (D := lines (ends := ends)) u (vertical v) where
  apex := object v u filled
  left := left v u filled
  right := right v u filled
  square := square v u filled
  lift := lift v u filled
  lift_left l r agrees :=
    Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.then_id l.native.old)
      (liftTotal_left v u filled l r agrees))
  lift_right l r agrees :=
    Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (right_base v u l r agrees).symm
      (liftTotal_right v u filled l r agrees))
  unique l r agrees candidate first next := Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext ((P.models.then_id candidate.native.old).symm.trans
      (congrArg (fun a => a.native.old) first))
      ((totalPullback v u filled).lift_unique _ _ (nativeAgrees v u l r agrees)
        candidate.native.value.value (congrArg (fun a => a.native.value.value) first) (congrArg (fun a => a.native.value.value) next)))

end Cone
end
end NatCubical.Glue.Sections.SignatureNativeSignedVerticalPullback
