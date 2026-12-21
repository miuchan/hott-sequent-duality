import CubicalSignatureNativePrefixCodeLineCanonicalTables
import CubicalSignatureNativePrefixCodeLineContractedRoofs

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalCollapse

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativePrefixCodeLineCanonicalTables (model signed_ext)
open SignatureNativePrefixCodeLineContractedRoofs (wholeUniform)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}
  (X : Model ends)
  (fills : ∀ side, UniformFillers (over := ((ends side).family X.old).family.projection) Cofibrations.original)
  (move : Arrow X (model X.old fills)) (overIdentity : move.native.old = old.models.id X.old)

private abbrev Y := model X.old fills
private abbrev A := S.space X.old
private abbrev C := Cylinder (A X)
private abbrev over := move.native.value.value

include overIdentity in
private theorem over_base {d : Nat} (value : X.native.total.At d) :
    (Y X fills).native.projection.apply ((over X fills move).apply value) = X.native.projection.apply value := by
  refine (move.native.value.over value).trans ?_
  exact congrArg (fun change => change.apply (X.native.projection.apply value))
    ((congrArg (cylinder S).change overIdentity).trans ((cylinder S).change_id X.old))

include overIdentity in
private theorem end_maps (side : Bool) {d : Nat} (point : ((ends side).family X.old).family.total.At d) :
    (over X fills move).apply ((X.includeEnd side).value.apply point) = ((Y X fills).includeEnd side).value.apply point := by
  have reads := congrArg (fun map => map.apply point) (move.atEnd side)
  have same := (congrArg (fun f : old.models.Hom X.old X.old => ((ends side).change f).value) overIdentity).trans
    ((ends side).map_id X.old)
  exact reads.trans (congrArg ((Y X fills).includeEnd side).value.apply (congrArg (fun map => map.apply point) same))

private theorem include_injective (Z : Model ends) (side : Bool) {d : Nat} :
    Function.Injective (@(Z.includeEnd side).value.apply d) := by
  intro a b same
  apply (Z.includeEnd_lift side).ext _ same
  exact (congrArg Prod.fst ((Z.includeEnd side).over a)).symm.trans
    ((congrArg (fun point => (Z.native.projection.apply point).1) same).trans
      (congrArg Prod.fst ((Z.includeEnd side).over b)))

private abbrev region {d : Nat} (y : (Y X fills).native.total.At d) (side : Bool) :=
  (signFace (A X) side).extent y.1

private theorem sign_at {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    ((C X).restrict y.1 sub).2 = endPosition side :=
  (signFace_iff (A X) side _).mp (((signFace (A X) side).restriction_holds y.1 sub).mpr active)

private theorem sign_fits {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    (Y X fills).native.projection.apply ((Y X fills).native.total.restrict y sub) =
      (endpointMap (A X) side).apply ((C X).restrict y.1 sub).1 :=
  Prod.ext rfl (sign_at X fills y side sub active)

private def endName {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) : ((ends side).family X.old).family.total.At e :=
  ((Y X fills).includeEnd_lift side).lift ((C X).restrict y.1 sub).1 ((Y X fills).native.total.restrict y sub)
    (sign_fits X fills y side sub active)

private theorem endName_base {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    (endName X fills y side sub active).1 = ((C X).restrict y.1 sub).1 :=
  ((Y X fills).includeEnd_lift side).lift_parameter ((C X).restrict y.1 sub).1 ((Y X fills).native.total.restrict y sub)
    (sign_fits X fills y side sub active)

private theorem endName_reads {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    ((Y X fills).includeEnd side).value.apply (endName X fills y side sub active) = (Y X fills).native.total.restrict y sub :=
  ((Y X fills).includeEnd_lift side).lift_value ((C X).restrict y.1 sub).1 ((Y X fills).native.total.restrict y sub)
    (sign_fits X fills y side sub active)

private def signedWall {d : Nat} (y : (Y X fills).native.total.At d) (side : Bool) :
    Partial X.native.total (region X fills y side) where
  value sub active := (X.includeEnd side).value.apply (endName X fills y side sub active)
  natural sub next here there := by
    rw [(X.includeEnd side).value.natural]
    apply congrArg (X.includeEnd side).value.apply
    apply include_injective (Y X fills) side
    exact (((Y X fills).includeEnd side).value.natural (endName X fills y side sub here) next).symm.trans
      ((congrArg (fun point => (Y X fills).native.total.restrict point next) (endName_reads X fills y side sub here)).trans
        (((Y X fills).native.total.compose y sub next).trans (endName_reads X fills y side (sub.thenDo next) there).symm))
  congruent {_ sub next} same here there := by
    apply congrArg (X.includeEnd side).value.apply
    apply include_injective (Y X fills) side
    rw [endName_reads, endName_reads]
    exact (Y X fills).native.total.congruent y same

private theorem signedWall_over {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    X.native.projection.apply ((signedWall X fills y side).value sub active) = (C X).restrict y.1 sub :=
  ((X.includeEnd side).over (endName X fills y side sub active)).trans
    ((congrArg (endpointMap (A X) side).apply (endName_base X fills y side sub active)).trans
      (sign_fits X fills y side sub active).symm)

include overIdentity in
private theorem signedWall_reads {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) :
    (over X fills move).apply ((signedWall X fills y side).value sub active) = (Y X fills).native.total.restrict y sub :=
  (end_maps X fills move overIdentity side _).trans (endName_reads X fills y side sub active)

private theorem regions_disjoint {d e : Nat} (y : (Y X fills).native.total.At d) (sub : CubeSub d e)
    (lower : (region X fills y false).holds sub) (upper : (region X fills y true).holds sub) : False :=
  Bool.noConfusion ((readSign_end (d := e) false).symm.trans ((congrArg readSign
    ((sign_at X fills y false sub lower).symm.trans (sign_at X fills y true sub upper))).trans (readSign_end true)))

private abbrev signs {d : Nat} (y : (Y X fills).native.total.At d) :=
  (region X fills y false).union (region X fills y true)

private local instance {d e : Nat} (face : Extent d) (sub : CubeSub d e) : Decidable (face.holds sub) :=
  Classical.propDecidable _

private def signedWalls {d : Nat} (y : (Y X fills).native.total.At d) :
    Partial X.native.total (signs X fills y) :=
  (signedWall X fills y false).union (signedWall X fills y true)
    (fun sub activeLow activeHigh => (regions_disjoint X fills y sub activeLow activeHigh).elim)

private theorem signedWalls_over {d : Nat} (y : (Y X fills).native.total.At d) :
    CubeLifting.OnCube X.native.projection y.1 (signedWalls X fills y) := by
  intro e sub active
  rcases active with left | right
  · rw [signedWalls, Partial.union_left _ _ _ sub left]
    exact signedWall_over X fills y false sub left
  · rw [signedWalls, Partial.union_right _ _ _ sub right]
    exact signedWall_over X fills y true sub right

include overIdentity in
private theorem overlap {d e : Nat} (y : (Y X fills).native.total.At d) (side : Bool) (sub : CubeSub d e)
    (active : (region X fills y side).holds sub) (point : X.native.total.At e)
    (onTarget : (over X fills move).apply point = (Y X fills).native.total.restrict y sub) :
    point = (signedWall X fills y side).value sub active := by
  let p := X.native.projection.apply point
  have projects : p = (C X).restrict y.1 sub := (over_base X fills move overIdentity point).symm.trans
    (congrArg (Y X fills).native.projection.apply onTarget)
  have fit : p = (endpointMap (A X) side).apply ((C X).restrict y.1 sub).1 := projects.trans (sign_fits X fills y side sub active)
  let lift := X.includeEnd_lift side
  let name := lift.lift ((C X).restrict y.1 sub).1 point fit
  have reads : (X.includeEnd side).value.apply name = point := lift.lift_value _ _ fit
  have sameName : name = endName X fills y side sub active := by
    apply include_injective (Y X fills) side
    exact (((end_maps X fills move overIdentity side name).symm.trans (congrArg (over X fills move).apply reads)).trans onTarget).trans
      (endName_reads X fills y side sub active).symm
  exact reads.symm.trans (congrArg (X.includeEnd side).value.apply sameName)

variable {d : Nat} {face : Extent d} (y : (Y X fills).native.total.At d)
  (boundary : Partial X.native.total face) (fits : CubeLifting.OnCube (over X fills move) y boundary)

private abbrev enlarged := face.union (signs X fills y)

include overIdentity in
private def joined : Partial X.native.total (enlarged X fills y (face := face)) :=
  boundary.union (signedWalls X fills y) (fun sub fromFace signed => by
    rcases signed with low | high
    · rw [signedWalls, Partial.union_left _ _ _ sub low]
      exact overlap X fills move overIdentity y false sub low _ (fits sub fromFace)
    · rw [signedWalls, Partial.union_right _ _ _ sub high]
      exact overlap X fills move overIdentity y true sub high _ (fits sub fromFace))

include overIdentity in
private theorem joined_over :
    CubeLifting.OnCube X.native.projection y.1 (joined X fills move overIdentity y boundary fits) := by
  intro e sub active
  rcases active with wall | atSign
  · unfold joined
    rw [Partial.union_left _ _ _ sub wall]
    exact (over_base X fills move overIdentity (boundary.value sub wall)).symm.trans
      (congrArg (Y X fills).native.projection.apply (fits sub wall))
  · unfold joined
    rw [Partial.union_right _ _ _ sub atSign]
    exact signedWalls_over X fills y sub atSign

private theorem enlarged_allowed (allowed : Cofibrations.original.allows face) :
    Cofibrations.original.allows (enlarged X fills y (face := face)) :=
  Cofibrations.original.union allowed (Cofibrations.original.union ((signFace (A X) false).allows y.1)
    ((signFace (A X) true).allows y.1))

private abbrev filled (allowed : Cofibrations.original.allows face) :=
  (wholeUniform X (fills false)).lifts (enlarged X fills y (face := face)) (enlarged_allowed X fills y allowed)
    y.1 (joined X fills move overIdentity y boundary fits) (joined_over X fills move overIdentity y boundary fits)

include overIdentity in
private theorem filled_on_sign (allowed : Cofibrations.original.allows face) (side : Bool) {e : Nat}
    (sub : CubeSub d e) (active : (region X fills y side).holds sub) :
    X.native.total.restrict (filled X fills move overIdentity y boundary fits allowed).value sub =
      (signedWall X fills y side).value sub active := by
  cases side with
  | false =>
    have exact := (filled X fills move overIdentity y boundary fits allowed).agrees sub (.inr (.inl active))
    refine exact.trans ?_
    unfold joined
    have inSigns : (signs X fills y).holds sub := .inl active
    rw [Partial.union_right _ _ _ sub inSigns, signedWalls, Partial.union_left _ _ _ sub active]
  | true =>
    have exact := (filled X fills move overIdentity y boundary fits allowed).agrees sub (.inr (.inr active))
    refine exact.trans ?_
    unfold joined
    have inSigns : (signs X fills y).holds sub := .inr active
    rw [Partial.union_right _ _ _ sub inSigns, signedWalls, Partial.union_right _ _ _ sub active]

include overIdentity in
private theorem filled_reads (allowed : Cofibrations.original.allows face) :
    (over X fills move).apply (filled X fills move overIdentity y boundary fits allowed).value = y := by
  let result := filled X fills move overIdentity y boundary fits allowed
  have bases : ((over X fills move).apply result.value).1 = y.1 :=
    (over_base X fills move overIdentity result.value).trans result.over
  apply signed_ext X.old fills bases
  intro side e sub active
  have same : ((C X).restrict y.1 sub).2 = endPosition side :=
    (congrArg (fun point => ((C X).restrict point sub).2) bases).symm.trans active
  have onSign := ((signFace (A X) side).restriction_holds y.1 sub).mp ((signFace_iff (A X) side _).mpr same)
  exact ((over X fills move).natural result.value sub).trans
    ((congrArg (over X fills move).apply (filled_on_sign X fills move overIdentity y boundary fits allowed side sub onSign)).trans
      (signedWall_reads X fills move overIdentity y side sub onSign))

private theorem region_pull {e : Nat} (change : CubeSub d e) (side : Bool) :
    (region X fills y side).pull change = region X fills ((Y X fills).native.total.restrict y change) side :=
  (signFace (A X) side).pull y.1 change

private theorem enlarged_pull {e : Nat} (change : CubeSub d e) :
    (enlarged X fills y (face := face)).pull change =
      enlarged X fills ((Y X fills).native.total.restrict y change) (face := face.pull change) := by
  apply Extent.ext_holds
  intro f next
  change face.holds (change.thenDo next) ∨ ((region X fills y false).pull change).holds next ∨
    ((region X fills y true).pull change).holds next ↔ _
  rw [region_pull, region_pull]

private theorem signedWall_pull {e f : Nat} (change : CubeSub d e) (next : CubeSub e f) (side : Bool)
    (before : (region X fills y side).holds (change.thenDo next))
    (after : (region X fills ((Y X fills).native.total.restrict y change) side).holds next) :
    (signedWall X fills y side).value (change.thenDo next) before =
      (signedWall X fills ((Y X fills).native.total.restrict y change) side).value next after := by
  apply congrArg (X.includeEnd side).value.apply
  apply include_injective (Y X fills) side
  exact (endName_reads X fills y side _ before).trans
    (((Y X fills).native.total.compose y change next).symm.trans (endName_reads X fills _ side next after).symm)

include overIdentity in
private theorem joined_pull {e : Nat} (change : CubeSub d e)
    (afterFits : CubeLifting.OnCube (over X fills move) ((Y X fills).native.total.restrict y change) (boundary.pull change)) :
    HEq ((joined X fills move overIdentity y boundary fits).pull change)
      (joined X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits) := by
  apply Partial.values_heq (enlarged_pull X fills y change)
  intro g sub before after
  change (joined X fills move overIdentity y boundary fits).value (change.thenDo sub) before =
    (joined X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits).value sub after
  rcases before with wall | low | high
  · have new : (face.pull change).holds sub := wall
    have after : (enlarged X fills ((Y X fills).native.total.restrict y change) (face := face.pull change)).holds sub := .inl new
    change _ = (joined X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits).value sub after
    unfold joined
    rw [Partial.union_left _ _ _ (change.thenDo sub) wall, Partial.union_left _ _ _ sub new]
    rfl
  · have new : (region X fills ((Y X fills).native.total.restrict y change) false).holds sub :=
      (Iff.of_eq (congrArg (fun extent => extent.holds sub) (region_pull X fills y change false))).mp low
    have after : (enlarged X fills ((Y X fills).native.total.restrict y change) (face := face.pull change)).holds sub := .inr (.inl new)
    have fromSigns : (signs X fills y).holds (change.thenDo sub) := .inl low
    have toSigns : (signs X fills ((Y X fills).native.total.restrict y change)).holds sub := .inl new
    change _ = (joined X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits).value sub after
    unfold joined
    rw [Partial.union_right _ _ _ (change.thenDo sub) fromSigns, Partial.union_right _ _ _ sub toSigns]
    unfold signedWalls
    rw [Partial.union_left _ _ _ (change.thenDo sub) low, Partial.union_left _ _ _ sub new]
    exact signedWall_pull X fills y change sub false low new
  · have new : (region X fills ((Y X fills).native.total.restrict y change) true).holds sub :=
      (Iff.of_eq (congrArg (fun extent => extent.holds sub) (region_pull X fills y change true))).mp high
    have after : (enlarged X fills ((Y X fills).native.total.restrict y change) (face := face.pull change)).holds sub := .inr (.inr new)
    have fromSigns : (signs X fills y).holds (change.thenDo sub) := .inr high
    have toSigns : (signs X fills ((Y X fills).native.total.restrict y change)).holds sub := .inr new
    change _ = (joined X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits).value sub after
    unfold joined
    rw [Partial.union_right _ _ _ (change.thenDo sub) fromSigns, Partial.union_right _ _ _ sub toSigns]
    unfold signedWalls
    rw [Partial.union_right _ _ _ (change.thenDo sub) high, Partial.union_right _ _ _ sub new]
    exact signedWall_pull X fills y change sub true high new

private theorem same_fill {D E : Context.{u}} {p : Map D E} (chosen : UniformFillers (over := p) Cofibrations.original)
    {d : Nat} {base : E.At d} {left right : Extent d} (same : left = right)
    {before : Partial D left} {after : Partial D right} (boundary : HEq before after)
    (leftAllowed : Cofibrations.original.allows left) (rightAllowed : Cofibrations.original.allows right)
    (beforeFits : CubeLifting.OnCube p base before) (afterFits : CubeLifting.OnCube p base after) :
    (chosen.lifts left leftAllowed base before beforeFits).value = (chosen.lifts right rightAllowed base after afterFits).value := by
  cases same
  cases boundary
  rfl

include overIdentity in
private theorem filled_natural {e : Nat} (allowed : Cofibrations.original.allows face) (change : CubeSub d e)
    (afterFits : CubeLifting.OnCube (over X fills move) ((Y X fills).native.total.restrict y change) (boundary.pull change)) :
    X.native.total.restrict (filled X fills move overIdentity y boundary fits allowed).value change =
      (filled X fills move overIdentity ((Y X fills).native.total.restrict y change) (boundary.pull change) afterFits
        (Cofibrations.original.pull allowed change)).value := by
  let chosen := wholeUniform X (fills false)
  let prior := joined X fills move overIdentity y boundary fits
  let priorFits : CubeLifting.OnCube X.native.projection y.1 prior := joined_over X fills move overIdentity y boundary fits
  have restricted : CubeLifting.OnCube X.native.projection ((C X).restrict y.1 change) (prior.pull change) :=
    fun next active => (priorFits (change.thenDo next) active).trans ((C X).compose y.1 change next).symm
  exact (chosen.natural (enlarged_allowed X fills y allowed) y.1 prior priorFits change restricted).trans
    (same_fill chosen (enlarged_pull X fills y change) (joined_pull X fills move overIdentity y boundary fits change afterFits)
      (Cofibrations.original.pull (enlarged_allowed X fills y allowed) change)
      (enlarged_allowed X fills ((Y X fills).native.total.restrict y change) (Cofibrations.original.pull allowed change)) restricted
      (joined_over X fills move overIdentity ((Y X fills).native.total.restrict y change) _ afterFits))

/-- The original total arrow to the two signed tables fills uniformly
    by retaining both signed walls in each enlarged lifting problem. -/
def valueUniform : UniformFillers (over := over X fills move) Cofibrations.original where
  lifts _ allowed y boundary fits := by
    let result := filled X fills move overIdentity y boundary fits allowed
    refine ⟨result.value, filled_reads X fills move overIdentity y boundary fits allowed, ?_⟩
    intro e sub active
    refine (result.agrees sub (.inl active)).trans ?_
    unfold joined
    exact Partial.union_left _ _ _ sub active
  natural allowed y boundary fits change afterFits :=
    filled_natural X fills move overIdentity y boundary fits allowed change afterFits

section Matching

private theorem change_id (overIdentity : move.native.old = old.models.id X.old) :
    (cylinder S).change move.native.old = Map.identityMap (C X) :=
  (congrArg (cylinder S).change overIdentity).trans ((cylinder S).change_id X.old)

private def toMatching (overIdentity : move.native.old = old.models.id X.old) :
    Map (Y X fills).native.total (matchingTarget move.native) where
  apply point := ⟨(point, point.1), congrArg (fun map => map.apply point.1) (change_id X fills move overIdentity)⟩
  natural _ _ := Subtype.ext rfl

private def fromMatching : Map (matchingTarget move.native) (Y X fills).native.total :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

private theorem matching_cancel (overIdentity : move.native.old = old.models.id X.old) {d : Nat}
    (point : (matchingTarget move.native).At d) :
    (toMatching X fills move overIdentity).apply ((fromMatching X fills move).apply point) = point :=
  Subtype.ext (Prod.ext rfl (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (change_id X fills move overIdentity))))

/-- The collapse is marked using the actual relative matching map of
    the installed signed line, rather than a change of weak equivalences. -/
def matchingUniform (overIdentity : move.native.old = old.models.id X.old) :
    UniformFillers (over := matchingMap move.native) Cofibrations.original :=
  UniformFillers.retract (larger := over X fills move) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := fromMatching X fills move
    backBase := toMatching X fills move overIdentity
    intoSquare := fun _ => rfl
    backSquare := fun point => (matching_cancel X fills move overIdentity ((matchingMap move.native).apply point)).symm
    domainCancel := fun _ => rfl
    baseCancel := matching_cancel X fills move overIdentity }
    (valueUniform X fills move overIdentity)

theorem marked (overIdentity : move.native.old = old.models.id X.old) : Marked old ends move :=
  ⟨overIdentity.symm ▸ old.identityMarked X.old, ⟨matchingUniform X fills move overIdentity⟩⟩

end Matching

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalCollapse
