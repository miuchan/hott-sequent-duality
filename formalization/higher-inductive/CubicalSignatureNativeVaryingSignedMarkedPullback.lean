import CubicalSignatureNativeSignedRestrictionRealization
import CubicalSignatureNativeCodeLineMatchingReindex
import CubicalSignatureNativeCodeLineFixedFibre

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSignedMarkedPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeCodeLineFixedFibre (fixedEnds install installedInclude installMove)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeSignedRestriction (Inclusions)
open SignatureNativeSignedRestrictionRealization (line signedChart projection projectionUniform)
open SignatureNativeSignedRestrictionMatching (Chart)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeUniverseRoofs (pullbackModel pullbackUniform chosenPullback)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private def uniform_fixed {K : Context.{u}} {L T : SignatureNativeUniverseRoofs.Model K}
    (m : SignatureNativeUniverseRoofs.Arrow L T)
    (uniform : UniformFillers (over := matching m) Cofibrations.original) :
    UniformFillers (over := m.value) Cofibrations.original :=
  let name : Map T.family.total ((Map.identityMap K).pullback T.family.projection) :=
    ⟨fun cube => ⟨(cube, cube.1), rfl⟩, fun _ _ => rfl⟩
  UniformFillers.retract {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := name
    backBase := (Map.identityMap K).pullbackProjection T.family.projection
    intoSquare p := Subtype.ext (Prod.ext rfl (m.over p).symm)
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel _ := rfl } uniform

variable {old : P.models.Obj} {V W : Model ends} (v : Arrow V W)
  (over : P.models.Hom old V.old) (fixed : Line (fixedEnds ends old))
  (request : Arrow (install ends old fixed) W)
  (request_old : request.native.old = P.models.thenDo over v.native.old)
  (fill : UniformFillers (over := matching v.native.value) Cofibrations.original)

private abbrev before := (cylinder S).change over
private abbrev after := (cylinder S).change request.native.old
private abbrev original := V.native.family.reindex (before (S := S) over)
private abbrev terminal := W.native.family.reindex (after fixed request)
private abbrev decodeBefore := V.native.family.family.reindexFamilyMap (before (S := S) over)
private abbrev decodeAfter := W.native.family.family.reindexFamilyMap (after fixed request)
private abbrev liftBefore := V.native.family.family.reindexLift (before (S := S) over)
private abbrev liftAfter := W.native.family.family.reindexLift (after fixed request)

include request_old in
private theorem reindex_square : (before (S := S) over).thenMap ((cylinder S).change v.native.old) =
    (Map.identityMap _).thenMap (after fixed request) :=
  ((cylinder S).change_comp over v.native.old).symm.trans
    (congrArg (cylinder S).change request_old.symm)

private abbrev across : SignatureNativeUniverseRoofs.Arrow (original (S := S) over) (terminal fixed request) :=
  SignatureNativeCodeLineMatchingReindex.reindexArrow v.native.value (before (S := S) over) (after fixed request) _
    (reindex_square v over fixed request request_old)

private def acrossUniform : UniformFillers (over := (across v over fixed request request_old).value) Cofibrations.original :=
  uniform_fixed _
    (SignatureNativeCodeLineMatchingReindex.uniform v.native.value (before (S := S) over) (after fixed request) _
      (reindex_square v over fixed request request_old) fill)

private theorem across_reads {d : Nat} (p : (original (S := S) over).family.total.At d) :
    (decodeAfter fixed request).value.apply ((across v over fixed request request_old).value.apply p) =
      v.native.value.value.apply ((decodeBefore (S := S) over).value.apply p) :=
  SignatureNativeCodeLineMatchingReindex.reads v.native.value (before (S := S) over) (after fixed request) _
    (reindex_square v over fixed request request_old) p

private def requested : SignatureNativeUniverseRoofs.Arrow fixed.whole (terminal fixed request) where
  value := liftMap (liftAfter fixed request) fixed.whole.family.projection request.native.value.value request.native.value.over
  over p := (liftAfter fixed request).lift_parameter _ _ (request.native.value.over p)

private theorem requested_reads {d : Nat} (p : fixed.whole.family.total.At d) :
    (decodeAfter fixed request).value.apply ((requested fixed request).value.apply p) = request.native.value.value.apply p :=
  (liftAfter fixed request).lift_value _ _ (request.native.value.over p)

private abbrev cone := chosenPullback (requested fixed request) (across v over fixed request request_old)
  (acrossUniform v over fixed request request_old fill)

private abbrev carrier := pullbackModel (requested fixed request) (across v over fixed request request_old)
  (acrossUniform v over fixed request request_old fill)

private abbrev left := (cone v over fixed request request_old fill).left
private abbrev right := (cone v over fixed request request_old fill).right

private def onY (side : Bool) : FamilyMap ((ends side).family old).family.projection V.native.projection
    (endpointMap (S.space old) side |>.thenMap (before (S := S) over)) where
  value := ((ends side).change over).value.thenMap (V.includeEnd side).value
  over p := ((V.includeEnd side).over _).trans
    (congrArg ((signed S side).map V.old).apply (((ends side).change over).over p))

private def oldSign (side : Bool) : FamilyMap ((ends side).family old).family.projection
    (original (S := S) over).family.projection (endpointMap (S.space old) side) where
  value := liftMap (liftBefore (S := S) over)
    (((ends side).family old).family.projection.thenMap (endpointMap (S.space old) side))
    (onY (ends := ends) over side).value (onY (ends := ends) over side).over
  over p := (liftBefore (S := S) over).lift_parameter _ _ ((onY (ends := ends) over side).over p)

private theorem oldSign_reads (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    (decodeBefore (S := S) over).value.apply ((oldSign (ends := ends) over side).value.apply p) =
      ((onY (ends := ends) over side).value.apply p) :=
  (liftBefore (S := S) over).lift_value _ _ ((onY (ends := ends) over side).over p)

include request_old in
private theorem request_reads_sign (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    request.native.value.value.apply ((fixed.include side).value.apply p) =
      v.native.value.value.apply ((onY (ends := ends) over side).value.apply p) := by
  have raw := congrArg (fun m => m.apply p) (installedInclude ends old fixed side)
  have law := congrArg (fun m => m.apply p) (request.atEnd side)
  have oldNames := congrArg (fun m => m.apply p) ((ends side).map_comp over v.native.old)
  have targetLaw := congrArg (fun m => m.apply (((ends side).change over).value.apply p)) (v.atEnd side)
  exact (congrArg request.native.value.value.apply raw.symm).trans (law.trans
    ((congrArg (fun earlier => (W.includeEnd side).value.apply (((ends side).change earlier).value.apply p)) request_old).trans
      ((congrArg (W.includeEnd side).value.apply oldNames).trans targetLaw.symm)))

private theorem sign_fit (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    (across v over fixed request request_old).value.apply ((oldSign (ends := ends) over side).value.apply p) =
      (requested fixed request).value.apply ((fixed.include side).value.apply p) := by
  apply (liftAfter fixed request).ext
  · exact ((across v over fixed request request_old).over _).trans (((oldSign (ends := ends) over side).over p).trans
      (((fixed.include side).over p).symm.trans ((requested fixed request).over _).symm))
  · exact (across_reads v over fixed request request_old _).trans
      ((congrArg v.native.value.value.apply (oldSign_reads over side p)).trans
        ((request_reads_sign v over fixed request request_old side p).symm.trans (requested_reads fixed request _).symm))

private def signPair (side : Bool) : Map ((ends side).family old).family.total
    (SignatureNativeUniverseRoofs.literal (requested fixed request) (across v over fixed request request_old)) where
  apply p := ⟨((fixed.include side).value.apply p, (oldSign (ends := ends) over side).value.apply p),
    sign_fit v over fixed request request_old side p⟩
  natural p sub := Subtype.ext (Prod.ext ((fixed.include side).value.natural p sub)
    ((oldSign (ends := ends) over side).value.natural p sub))

private def ambientSigns : Inclusions (carrier v over fixed request request_old fill) (fixedEnds ends old) :=
  fun side => ⟨(signPair v over fixed request request_old side).thenMap
    (SignatureNativeUniverseRoofs.unpack (requested fixed request) (across v over fixed request request_old)),
      fun p => (fixed.include side).over p⟩

private theorem signs_left (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    (left v over fixed request request_old fill).value.apply
      (((ambientSigns v over fixed request request_old fill) side).value.apply p) = (fixed.include side).value.apply p :=
  congrArg (fun q : (SignatureNativeUniverseRoofs.literal (requested fixed request)
    (across v over fixed request request_old)).At d => q.val.1)
    (SignatureNativeUniverseRoofs.pack_unpack (requested fixed request) _ ((signPair v over fixed request request_old side).apply p))

private theorem signs_right (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    (right v over fixed request request_old fill).value.apply
      (((ambientSigns v over fixed request request_old fill) side).value.apply p) =
      (oldSign (ends := ends) over side).value.apply p :=
  congrArg (fun q : (SignatureNativeUniverseRoofs.literal (requested fixed request)
    (across v over fixed request request_old)).At d => q.val.2)
    (SignatureNativeUniverseRoofs.pack_unpack (requested fixed request) _ ((signPair v over fixed request request_old side).apply p))

private abbrev firstUniform := pullbackUniform (requested fixed request) (across v over fixed request request_old)
  (acrossUniform v over fixed request request_old fill)

/-- The actual relative pullback along a varying target comparison,
with prescribed source prefix and both original signed endpoints. -/
def sourceLine : Line (fixedEnds ends old) :=
  line (ambientSigns v over fixed request request_old fill) (left v over fixed request request_old fill)
    (signs_left v over fixed request request_old fill) (firstUniform v over fixed request request_old fill)

private abbrev read := signedChart (ambientSigns v over fixed request request_old fill)
  (left v over fixed request request_old fill) (signs_left v over fixed request request_old fill)
  (firstUniform v over fixed request request_old fill)

def first : Move (fixedEnds ends old) (sourceLine v over fixed request request_old fill) fixed :=
  projection (ambientSigns v over fixed request request_old fill) (left v over fixed request request_old fill)
    (signs_left v over fixed request request_old fill) (firstUniform v over fixed request request_old fill)

def first_fill : UniformFillers (over := (first v over fixed request request_old fill).whole.value) Cofibrations.original :=
  projectionUniform (ambientSigns v over fixed request request_old fill) (left v over fixed request request_old fill)
    (signs_left v over fixed request request_old fill) (firstUniform v over fixed request request_old fill)

def second : Arrow (install ends old (sourceLine v over fixed request request_old fill)) V where
  native := ⟨over, ((read v over fixed request request_old fill).read.thenFamily
    (right v over fixed request request_old fill)).thenFamily (decodeBefore (S := S) over)⟩
  atEnd side := Map.equal_of_apply_eq fun p => by
    let data := read v over fixed request request_old fill
    have includes := congrArg (fun m => m.apply p) (installedInclude ends old (sourceLine v over fixed request request_old fill) side)
    exact (congrArg (fun point => (decodeBefore (S := S) over).value.apply
      ((right v over fixed request request_old fill).value.apply (data.read.value.apply point))) includes).trans
      ((congrArg (fun point => (decodeBefore (S := S) over).value.apply
        ((right v over fixed request request_old fill).value.apply point)) (data.read_signed side p)).trans
      ((congrArg (decodeBefore (S := S) over).value.apply (signs_right v over fixed request request_old fill side p)).trans
        (oldSign_reads over side p)))

theorem square : ((installMove (first v over fixed request request_old fill)).val).thenMap request =
    (second v over fixed request request_old fill).thenMap v := by
  apply Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.id_then _).trans request_old) (Map.equal_of_apply_eq ?_))
  intro d p
  let readP := (read v over fixed request request_old fill).read.value.apply p
  let c := cone v over fixed request request_old fill
  exact (requested_reads fixed request (c.left.value.apply readP)).symm.trans
    ((congrArg (fun m => (decodeAfter fixed request).value.apply (m.value.apply readP)) c.square).trans
      (across_reads v over fixed request request_old (c.right.value.apply readP)))

section Lift

variable {T : Line (fixedEnds ends old)} (firstLeg : Move (fixedEnds ends old) T fixed)
  (secondLeg : Arrow (install ends old T) V) (earlier : secondLeg.native.old = over)
  (commutes : (installMove firstLeg).val.thenMap request = secondLeg.thenMap v)

include earlier in
private theorem probe_over {d : Nat} (p : T.whole.family.total.At d) :
    V.native.projection.apply (secondLeg.native.value.value.apply p) = (before (S := S) over).apply p.1 :=
  (secondLeg.native.value.over p).trans (congrArg (fun old => ((cylinder S).change old).apply p.1) earlier)

private def probe : SignatureNativeUniverseRoofs.Arrow T.whole (original (S := S) over) where
  value := liftMap (liftBefore (S := S) over) T.whole.family.projection secondLeg.native.value.value
    (probe_over over secondLeg earlier)
  over p := (liftBefore (S := S) over).lift_parameter _ _ (probe_over over secondLeg earlier p)

private theorem probe_reads {d : Nat} (p : T.whole.family.total.At d) :
    (decodeBefore (S := S) over).value.apply ((probe over secondLeg earlier).value.apply p) =
      secondLeg.native.value.value.apply p :=
  (liftBefore (S := S) over).lift_value _ _ (probe_over over secondLeg earlier p)

include commutes in
private theorem probe_square : firstLeg.whole.thenFamily (requested fixed request) =
    (probe over secondLeg earlier).thenFamily (across v over fixed request request_old) := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  apply (liftAfter fixed request).ext
  · exact ((firstLeg.whole.thenFamily (requested fixed request)).over p).trans
      (((probe over secondLeg earlier).thenFamily (across v over fixed request request_old)).over p).symm
  · exact (requested_reads fixed request _).trans
      ((congrArg (fun m => m.native.value.value.apply p) commutes).trans
        (((across_reads v over fixed request request_old _).trans
          (congrArg v.native.value.value.apply (probe_reads over secondLeg earlier p))).symm))

private abbrev ambientLift :=
  (cone v over fixed request request_old fill).lift firstLeg.whole (probe over secondLeg earlier)
    (probe_square v over fixed request request_old firstLeg secondLeg earlier commutes)

private theorem ambient_left {d : Nat} (p : T.whole.family.total.At d) :
    (left v over fixed request request_old fill).value.apply
      ((ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes).value.apply p) =
      firstLeg.whole.value.apply p :=
  congrArg (fun m => m.value.apply p) ((cone v over fixed request request_old fill).lift_left _ _ _)

private theorem ambient_right {d : Nat} (p : T.whole.family.total.At d) :
    (right v over fixed request request_old fill).value.apply
      ((ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes).value.apply p) =
      (probe over secondLeg earlier).value.apply p :=
  congrArg (fun m => m.value.apply p) ((cone v over fixed request request_old fill).lift_right _ _ _)

private theorem ambientSigns_match (side : Bool) {d : Nat} (p : ((ends side).family old).family.total.At d) :
    (ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes).value.apply
      ((T.include side).value.apply p) = ((ambientSigns v over fixed request request_old fill) side).value.apply p := by
  let pack := SignatureNativeUniverseRoofs.pack (requested fixed request) (across v over fixed request request_old)
  apply Function.LeftInverse.injective (SignatureNativeUniverseRoofs.unpack_pack (requested fixed request) _)
  apply Subtype.ext
  apply Prod.ext
  · exact (ambient_left v over fixed request request_old fill firstLeg secondLeg earlier commutes _).trans
      ((congrArg (fun m => m.apply p) (firstLeg.signed side)).trans (signs_left v over fixed request request_old fill side p).symm)
  · refine (ambient_right v over fixed request request_old fill firstLeg secondLeg earlier commutes _).trans ?_
    refine Eq.trans ?_ (signs_right v over fixed request request_old fill side p).symm
    apply (liftBefore (S := S) over).ext
    · exact ((probe over secondLeg earlier).over _).trans (((T.include side).over p).trans
        ((oldSign (ends := ends) over side).over p).symm)
    · have raw := congrArg (fun m => m.apply p) (installedInclude ends old T side)
      have law := congrArg (fun m => m.apply p) (secondLeg.atEnd side)
      exact (probe_reads over secondLeg earlier _).trans
        ((congrArg secondLeg.native.value.value.apply raw.symm).trans (law.trans
          ((congrArg (fun e => (V.includeEnd side).value.apply (((ends side).change e).value.apply p)) earlier).trans
            (oldSign_reads over side p).symm)))

/-- A cone through the original two signed families names an actual
strict lifted line over the fixed prefix. -/
def lift : Move (fixedEnds ends old) T (sourceLine v over fixed request request_old fill) :=
  Chart.nameMove (read v over fixed request request_old fill)
    (ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes)
    (ambientSigns_match v over fixed request request_old fill firstLeg secondLeg earlier commutes)

theorem lift_first :
    SignatureNativeFixedCodeLineTransport.Move.whole
      ((SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)).thenDo
        (lift v over fixed request request_old fill firstLeg secondLeg earlier commutes)
        (first v over fixed request request_old fill)) = firstLeg.whole := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  have same := congrArg (fun a => a.value.apply p) (Chart.nameMove_reads (read v over fixed request request_old fill)
    (ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes)
    (ambientSigns_match v over fixed request request_old fill firstLeg secondLeg earlier commutes))
  exact (congrArg (left v over fixed request request_old fill).value.apply same).trans
    (ambient_left v over fixed request request_old fill firstLeg secondLeg earlier commutes p)

theorem lift_second : (installMove (lift v over fixed request request_old fill firstLeg secondLeg earlier commutes)).val.thenMap
    (second v over fixed request request_old fill) = secondLeg := by
  apply Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.id_then _).trans earlier.symm) (Map.equal_of_apply_eq ?_))
  intro d p
  have same := congrArg (fun a => a.value.apply p) (Chart.nameMove_reads (read v over fixed request request_old fill)
    (ambientLift v over fixed request request_old fill firstLeg secondLeg earlier commutes)
    (ambientSigns_match v over fixed request request_old fill firstLeg secondLeg earlier commutes))
  exact (congrArg (fun point => (decodeBefore (S := S) over).value.apply
    ((right v over fixed request request_old fill).value.apply point)) same).trans
    ((congrArg (decodeBefore (S := S) over).value.apply
      (ambient_right v over fixed request request_old fill firstLeg secondLeg earlier commutes p)).trans
      (probe_reads over secondLeg earlier p))

end Lift

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSignedMarkedPullback
