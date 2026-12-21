import CubicalSignatureNativeRoofAnchoredChange

namespace NatCubical.Glue.Sections.SignatureNativeRoofExteriorScopedTransfer

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentRoofConnector (pairChange)
open SignatureNativeRoofExteriorProfiles (category Profile index request move left right kan profile_ext)
open SignatureNativeRoofProfileBaseChange (anchored arityProjection toAnchor anchorLift chosen)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

section Coordinate

variable {E F H I A B C D : Presheaf.{u}}
  {p : Map E A} {q : Map F B} {r : Map H C} {s : Map I D}
  {a : Map A C} {b : Map B D} {c : Map A B} {d : Map C D}
  (before : FamilyMap p r a) (after : FamilyMap q s b)
  (across : FamilyMap p q c) (anchor : FamilyMap r s d)
  (baseSquare : c.thenMap b = a.thenMap d)
  (valueSquare : across.value.thenMap after.value = before.value.thenMap anchor.value)
  (firstKan : Kan Cofibrations.original p) (keptKan : Kan Cofibrations.original r)
  (targetKan : Kan Cofibrations.original q) (coordinateKan : Kan Cofibrations.original s)
  (firstKeeps : before.Preserves firstKan keptKan) (lastKeeps : after.Preserves targetKan coordinateKan)
  {rank : Nat} (box : Box p rank) (ok : Cofibrations.original.allows box.extent)

include baseSquare valueSquare firstKeeps lastKeeps in
/-- A single known original anchor filler suffices to compare the
    chosen full filler after a preserving coordinate projection. -/
theorem coordinate_filling
    (respects : anchor.value.apply (keptKan.cchmFilling.fill (before.mapBox box) ok) =
      coordinateKan.cchmFilling.fill (anchor.mapBox (before.mapBox box)) ok) :
    after.value.apply (across.value.apply (firstKan.cchmFilling.fill box ok)) =
      after.value.apply (targetKan.cchmFilling.fill (across.mapBox box) ok) := by
  have reads : after.mapBox (across.mapBox box) = anchor.mapBox (before.mapBox box) :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) baseSquare) rfl
      (congrArg (fun map => map.apply box.cap) valueSquare)
      (fun sub active _ => congrArg (fun map => map.apply (box.side.value sub active)) valueSquare)
  have first := FamilyMap.Preserves.filling before firstKeeps (fun n => Extent.newest_allowed n false) box ok
  have last := FamilyMap.Preserves.filling after lastKeeps (fun n => Extent.newest_allowed n false) (across.mapBox box) ok
  exact (congrArg (fun map => map.apply (firstKan.cchmFilling.fill box ok)) valueSquare).trans
    ((congrArg anchor.value.apply first).trans
      (respects.trans ((coordinateKan.cchmFilling.fill_equal reads.symm _ _).trans last.symm)))

end Coordinate

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R A T : (category arity cell X Y).Obj}
  (first : (category arity cell X Y).Hom R A) (edge : (category arity cell X Y).Hom R T)

private abbrev rawProfile := (request arity cell A).pullbackProjection (move arity cell first)
private abbrev anchorRead := toAnchor arity cell first

/-- An anchored source changes to an unanchored target by sending its
    exterior pair and forgetting its stored anchor cube. -/
def forgetAnchor : FamilyMap (arityProjection arity cell first) (index arity cell T)
    (arity.change edge.value.old) :=
  ⟨(rawProfile arity cell first).thenMap (move arity cell edge), fun point =>
    (pairChange arity cell R T edge).over ((rawProfile arity cell first).apply point)⟩

private theorem base_triangle {S : (category arity cell X Y).Obj} (route : (category arity cell X Y).Hom R S)
    {Z : Model (attachment arity cell)} {a : Arrow S.apex Z} {b : Arrow R.apex Z}
    (same : route.value.thenDo a = b) : (arity.change route.value.old).thenMap (arity.change a.old) = arity.change b.old :=
  (arity.change_comp route.value.old a.old).symm.trans (congrArg (fun f => arity.change f.old) same)

private theorem left_square : (forgetAnchor arity cell first edge).value.thenMap (left arity cell T).value =
    (anchorRead arity cell first).value.thenMap A.left.value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point.val.1) (SignatureNativeRoofExteriorProfiles.move_left arity cell edge)).trans
      ((congrArg (fun map => map.apply point.val.1) (SignatureNativeRoofExteriorProfiles.move_left arity cell first)).symm.trans
        (congrArg (left arity cell A).value.apply point.property).symm)

private theorem right_square : (forgetAnchor arity cell first edge).value.thenMap (right arity cell T).value =
    (anchorRead arity cell first).value.thenMap A.right.value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point.val.1) (SignatureNativeRoofExteriorProfiles.move_right arity cell edge)).trans
      ((congrArg (fun map => map.apply point.val.1) (SignatureNativeRoofExteriorProfiles.move_right arity cell first)).symm.trans
        (congrArg (right arity cell A).value.apply point.property).symm)

variable {rank : Nat} (box : Box (arityProjection arity cell first) rank)
  (ok : Cofibrations.original.allows box.extent)

/-- The actual dropped anchor collects the two original exterior arrow
    equations on this request. No global preservation is assumed for
    the original exterior boundary arrows. -/
theorem forgetAnchor_filling
    (preservesLeft : A.left.value.apply (A.apex.family.kan.cchmFilling.fill ((anchorRead arity cell first).mapBox box) ok) =
      X.family.kan.cchmFilling.fill (A.left.display.value.mapBox ((anchorRead arity cell first).mapBox box)) ok)
    (preservesRight : A.right.value.apply (A.apex.family.kan.cchmFilling.fill ((anchorRead arity cell first).mapBox box) ok) =
      Y.family.kan.cchmFilling.fill (A.right.display.value.mapBox ((anchorRead arity cell first).mapBox box)) ok) :
    (forgetAnchor arity cell first edge).value.apply ((chosen arity cell first).cchmFilling.fill box ok) =
      (kan arity cell T).cchmFilling.fill ((forgetAnchor arity cell first edge).mapBox box) ok := by
  let before := anchorRead arity cell first
  let across := forgetAnchor arity cell first edge
  let picked := chosen arity cell first
  let target := kan arity cell T
  apply profile_ext arity cell
  · exact (across.over _).trans
      ((congrArg (arity.change edge.value.old).apply (picked.cchmFilling.atParameter box ok)).trans
        (target.cchmFilling.atParameter (across.mapBox box) ok).symm)
  · exact coordinate_filling before (left arity cell T) across A.left.display.value
      ((base_triangle arity cell edge edge.left).trans (base_triangle arity cell first first.left).symm)
      (left_square arity cell first edge) picked A.apex.family.kan target X.family.kan
      (SignatureNativeRoofProfileBaseChange.preserves arity cell first)
      (SignatureNativeRoofExteriorProfiles.left_preserves arity cell T) box ok preservesLeft
  · exact coordinate_filling before (right arity cell T) across A.right.display.value
      ((base_triangle arity cell edge edge.right).trans (base_triangle arity cell first first.right).symm)
      (right_square arity cell first edge) picked A.apex.family.kan target Y.family.kan
      (SignatureNativeRoofProfileBaseChange.preserves arity cell first)
      (SignatureNativeRoofExteriorProfiles.right_preserves arity cell T) box ok preservesRight

section Kept

variable (boundary : (category arity cell X Y).Hom A T)
  (triangle : (category arity cell X Y).thenDo first boundary = edge)

include triangle in
private theorem kept_base : (arity.change first.value.old).thenMap (arity.change boundary.value.old) = arity.change edge.value.old :=
  (arity.change_comp first.value.old boundary.value.old).symm.trans
    (congrArg (fun arrow => arity.change arrow.value.old) triangle)

/-- Toward a retained scope, the selected source coordinate is read
    through the original kept boundary arrow. -/
def toKept : FamilyMap (arityProjection arity cell first) T.apex.project (arity.change edge.value.old) :=
  ⟨(anchorRead arity cell first).value.thenMap boundary.value.value, fun point =>
    (boundary.value.display.value.over _).trans
      ((congrArg (arity.change boundary.value.old).apply ((anchorRead arity cell first).over point)).trans
        (congrArg (fun map => map.apply ((arityProjection arity cell first).apply point))
          (kept_base arity cell first edge boundary triangle)))⟩

/-- A single projected filler equality suffices for an anchored source
    mapping into the exact original kept carrier. -/
theorem toKept_filling
    (preserves : boundary.value.value.apply
        (A.apex.family.kan.cchmFilling.fill ((anchorRead arity cell first).mapBox box) ok) =
      T.apex.family.kan.cchmFilling.fill (boundary.value.display.value.mapBox ((anchorRead arity cell first).mapBox box)) ok) :
    (toKept arity cell first edge boundary triangle).value.apply ((chosen arity cell first).cchmFilling.fill box ok) =
      T.apex.family.kan.cchmFilling.fill ((toKept arity cell first edge boundary triangle).mapBox box) ok :=
  coordinate_filling (anchorRead arity cell first) (FamilyMap.identityFamily T.apex.project)
    (toKept arity cell first edge boundary triangle) boundary.value.display.value
    (kept_base arity cell first edge boundary triangle).symm rfl (chosen arity cell first) A.apex.family.kan
    T.apex.family.kan T.apex.family.kan (SignatureNativeRoofProfileBaseChange.preserves arity cell first)
    (FamilyMap.identity_preserves T.apex.family.kan) box ok preserves

end Kept

end
end NatCubical.Glue.Sections.SignatureNativeRoofExteriorScopedTransfer
