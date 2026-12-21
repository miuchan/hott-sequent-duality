import CubicalRelativeTypes

namespace NatCubical.Glue.Sections.SignatureNativePointwiseKanPullback

open BoundSides (CubeSub)

universe u

variable {P E C A B : Presheaf.{u}}
  {overP : Map P A} {overE : Map E B} {overC : Map C B} {change : Map A B}
  (first : FamilyMap overP overC change) (next : FamilyMap overE overC (Map.identityMap B))

abbrev Carrier := next.value.pullback first.value

abbrev over := (next.value.pullbackProjection first.value).thenMap overP

def firstLeg : FamilyMap (over first next) overP (Map.identityMap A) :=
  ⟨next.value.pullbackProjection first.value, fun _ => rfl⟩

def nextLeg : FamilyMap (over first next) overE change where
  value := next.value.pullbackForget first.value
  over point := (next.over point.val.2).symm.trans
    ((congrArg overC.apply point.property).trans (first.over point.val.1))

private theorem square : (nextLeg first next).thenFamily next = (firstLeg first next).thenFamily first :=
  FamilyMap.equal_of_value_eq fun point => point.property

private theorem compareBoxes {d : Nat} (box : Box (over first next) d) :
    next.mapBox ((nextLeg first next).mapBox box) = first.mapBox ((firstLeg first next).mapBox box) :=
  (FamilyMap.mapBox_then (nextLeg first next) next box).trans
    ((congrArg (fun map => map.mapBox box) (square first next)).trans
      (FamilyMap.mapBox_then (firstLeg first next) first box).symm)

variable (firstKan : Kan Cofibrations.original overP) (nextKan : Kan Cofibrations.original overE)
  (commonKan : Kan Cofibrations.original overC)
  (firstKeeps : first.Preserves firstKan commonKan) (nextKeeps : next.Preserves nextKan commonKan)

/-- The strict pullback of two chosen-operation-preserving maps
    inherits a pointwise composition. The maps into the common family
    need only preserve composition, with no relative lifting premise. -/
def chosen : Kan Cofibrations.original (over first next) where
  compose box ok := ⟨(firstKan.compose ((firstLeg first next).mapBox box) ok,
      nextKan.compose ((nextLeg first next).mapBox box) ok),
    (nextKeeps ((nextLeg first next).mapBox box) ok).trans
      ((commonKan.compose_equal (compareBoxes first next box) ok ok).trans
        (firstKeeps ((firstLeg first next).mapBox box) ok).symm)⟩
  atUpper box ok := firstKan.atUpper ((firstLeg first next).mapBox box) ok
  natural box ok sub := Subtype.ext (Prod.ext
    ((firstKan.natural ((firstLeg first next).mapBox box) ok sub).trans
      (firstKan.compose_equal ((firstLeg first next).mapBox_pull box sub) _ _))
    ((nextKan.natural ((nextLeg first next).mapBox box) ok sub).trans
      (nextKan.compose_equal ((nextLeg first next).mapBox_pull box sub) _ _)))
  full box ok active := Subtype.ext (Prod.ext
    ((firstKan.full ((firstLeg first next).mapBox box) ok active).trans
      ((firstLeg first next).value.natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm)
    ((nextKan.full ((nextLeg first next).mapBox box) ok active).trans
      ((nextLeg first next).value.natural (box.side.value CubeSub.identity active) (CubeSub.close true)).symm))

theorem first_preserves : (firstLeg first next).Preserves (chosen first next firstKan nextKan commonKan firstKeeps nextKeeps)
    firstKan := fun _ _ => rfl

theorem next_preserves : (nextLeg first next).Preserves (chosen first next firstKan nextKan commonKan firstKeeps nextKeeps)
    nextKan := fun _ _ => rfl

variable {S Q : Presheaf.{u}} {overS : Map S Q} {baseMove : Map Q A} (before : Kan Cofibrations.original overS)
  (pair : FamilyMap overS (over first next) baseMove)

/-- Preservation into this operation is detected by both actual
    coordinates of the pullback. -/
theorem jointly_preserves
    (left : (pair.thenFamily (firstLeg first next)).Preserves before firstKan)
    (right : (pair.thenFamily (nextLeg first next)).Preserves before nextKan) :
    pair.Preserves before (chosen first next firstKan nextKan commonKan firstKeeps nextKeeps) := by
  intro d box ok
  exact Subtype.ext (Prod.ext
    ((left box ok).trans (firstKan.compose_equal (FamilyMap.mapBox_then pair (firstLeg first next) box).symm ok ok))
    ((right box ok).trans (nextKan.compose_equal (FamilyMap.mapBox_then pair (nextLeg first next) box).symm ok ok)))

end NatCubical.Glue.Sections.SignatureNativePointwiseKanPullback
