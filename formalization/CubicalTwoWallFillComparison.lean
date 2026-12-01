import CubicalPresheafLineContraction

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)
open SquareAxes

namespace TwoWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (input : TwoWallBox over d) (kan : Kan Cofibrations.original over)
variable (other : family.At ((d+1)+1))
variable (otherAt : over.apply other = context.restrict input.line CubeSub.weaken.lift)
variable (otherLower : family.restrict other (CubeSub.close false) = input.cap)
variable (otherWall : ∀ j, family.restrict other (CubeSub.close j).lift = input.walls j)

private theorem restrict_weakenLift_closeLift (value : family.At (d+1)) (side : Bool) :
    family.restrict (family.restrict value CubeSub.weaken.lift) (CubeSub.close side).lift = value := by
  rw [family.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, family.identity]

/-- Compare the chosen fill with a supplied fill over the same line, cap and walls. -/
def compareFillerBox : FourWallBox over d where
  line := input.line
  cap := family.restrict input.cap CubeSub.weaken
  capAt := by
    rw [← over.natural, input.capAt, context.compose]
  wallsK k := if k then other else input.fill kan
  wallsJ j := family.restrict (input.walls j) CubeSub.weaken.lift
  wallKAt k := by
    cases k
    · exact input.fill_at kan
    · exact otherAt
  wallJAt j := by
    rw [← over.natural, input.wallAt]
  wallKLower k := by
    cases k
    · exact (input.fill_lower kan).trans (restrict_weaken_close family input.cap false).symm
    · exact otherLower.trans (restrict_weaken_close family input.cap true).symm
  wallJLower j := by
    rw [← Box.end_restrict, input.wallLower]
    exact (restrict_weaken_lift family input.cap (CubeSub.close j)).symm
  corners k j := by
    cases k
    · exact (input.fill_wall kan j).trans (restrict_weakenLift_closeLift (input.walls j) false).symm
    · exact (otherWall j).trans (restrict_weakenLift_closeLift (input.walls j) true).symm

/-- The upper comparison square, relative to the original two side endpoints. -/
def compareFiller : family.At ((d+1)+1) :=
  (input.compareFillerBox kan other otherAt otherLower otherWall).composite kan

theorem compareFiller_at :
    over.apply (input.compareFiller kan other otherAt otherLower otherWall) =
      context.restrict (context.restrict input.line (CubeSub.close true)) (dropBoth d) :=
  (kan.atUpper _ _).trans (Box.end_restrict input.line (dropBoth d) true).symm

theorem compareFiller_kZero :
    family.restrict (input.compareFiller kan other otherAt otherLower otherWall) (CubeSub.close false) =
      family.restrict (input.fill kan) (CubeSub.close true) :=
  (input.compareFillerBox kan other otherAt otherLower otherWall).composite_k kan false

theorem compareFiller_kOne :
    family.restrict (input.compareFiller kan other otherAt otherLower otherWall) (CubeSub.close true) =
      family.restrict other (CubeSub.close true) :=
  (input.compareFillerBox kan other otherAt otherLower otherWall).composite_k kan true

theorem compareFiller_j (j : Bool) :
    family.restrict (input.compareFiller kan other otherAt otherLower otherWall) (closeJ d j) =
      family.restrict (family.restrict (input.walls j) (CubeSub.close true)) CubeSub.weaken :=
  ((input.compareFillerBox kan other otherAt otherLower otherWall).composite_j kan j).trans
    (Box.end_restrict (input.walls j) CubeSub.weaken true).symm

end TwoWallBox

end NatCubical.Glue.Sections
