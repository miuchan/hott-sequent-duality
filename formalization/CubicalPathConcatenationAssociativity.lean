import CubicalUnglueTransport
import CubicalTwoWallFillComparison

namespace NatCubical.Glue.Sections.Kan

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable (parameter : context.At d) (first next last : family.At (d+1))
variable (firstAt : over.apply first = context.restrict parameter CubeSub.weaken)
variable (nextAt : over.apply next = context.restrict parameter CubeSub.weaken)
variable (lastAt : over.apply last = context.restrict parameter CubeSub.weaken)
variable (joinFirst : family.restrict first (CubeSub.close true) = family.restrict next (CubeSub.close false))
variable (joinNext : family.restrict next (CubeSub.close true) = family.restrict last (CubeSub.close false))

private abbrev firstTwo := concatenateBox parameter first next firstAt nextAt joinFirst
private abbrev nextTwo := concatenateBox parameter next last nextAt lastAt joinNext
private abbrev pThenQ := kan.concatenate parameter first next firstAt nextAt joinFirst
private abbrev qThenR := kan.concatenate parameter next last nextAt lastAt joinNext

include joinNext in
private theorem joinToLast :
    family.restrict (pThenQ kan parameter first next firstAt nextAt joinFirst) (CubeSub.close true) =
      family.restrict last (CubeSub.close false) :=
  (kan.concatenate_end parameter first next firstAt nextAt joinFirst true).trans joinNext

include joinFirst in
private theorem joinFromFirst :
    family.restrict first (CubeSub.close true) =
      family.restrict (qThenR kan parameter next last nextAt lastAt joinNext) (CubeSub.close false) :=
  joinFirst.trans (kan.concatenate_end parameter next last nextAt lastAt joinNext false).symm

abbrev leftBracket :=
  kan.concatenate parameter (pThenQ kan parameter first next firstAt nextAt joinFirst) last
    (kan.concatenate_at parameter first next firstAt nextAt joinFirst) lastAt
    (joinToLast kan parameter first next last firstAt nextAt joinFirst joinNext)

abbrev rightBracket :=
  kan.concatenate parameter first (qThenR kan parameter next last nextAt lastAt joinNext) firstAt
    (kan.concatenate_at parameter next last nextAt lastAt joinNext)
    (joinFromFirst kan parameter first next last nextAt lastAt joinFirst joinNext)

private abbrev leftBox :=
  concatenateBox parameter (pThenQ kan parameter first next firstAt nextAt joinFirst) last
    (kan.concatenate_at parameter first next firstAt nextAt joinFirst) lastAt
    (joinToLast kan parameter first next last firstAt nextAt joinFirst joinNext)

private abbrev rightBox :=
  concatenateBox parameter first (qThenR kan parameter next last nextAt lastAt joinNext) firstAt
    (kan.concatenate_at parameter next last nextAt lastAt joinNext)
    (joinFromFirst kan parameter first next last nextAt lastAt joinFirst joinNext)

private abbrev zero := family.restrict first (CubeSub.close false)
private abbrev constant (value : family.At d) : family.At (d+1) := family.restrict value CubeSub.weaken
private abbrev doubleConstant (value : family.At d) : family.At ((d+1)+1) :=
  family.restrict (constant (d := d) value) CubeSub.weaken

include firstAt in
private theorem zero_at : over.apply (zero first) = parameter :=
  (over.natural first (CubeSub.close false)).symm.trans
    ((congrArg (fun value => context.restrict value (CubeSub.close false)) firstAt).trans
      (restrict_weaken_close context parameter false))

private theorem both_weaken {r : Nat} (cube : context.At r) :
    context.restrict (context.restrict cube CubeSub.weaken) CubeSub.weaken.lift =
      context.restrict (context.restrict cube CubeSub.weaken) CubeSub.weaken :=
  restrict_weaken_lift context cube CubeSub.weaken

/-- Fill the box whose cap and non-degenerate walls are the three
    selected concatenation squares. Their corner equations follow
    from the actual named endpoints of the three paths. -/
def associativeBox : FourWallBox over d where
  line := context.restrict parameter CubeSub.weaken
  cap := (firstTwo parameter first next firstAt nextAt joinFirst).fill kan
  capAt := ((firstTwo parameter first next firstAt nextAt joinFirst).fill_at kan).trans
    ((both_weaken parameter).trans
      ((context.compose parameter CubeSub.weaken CubeSub.weaken).trans
        (congrArg (fun site => context.restrict site (dropBoth d))
          (restrict_weaken_close context parameter false).symm)))
  wallsK side := if side then (leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).fill kan
    else family.restrict first CubeSub.weaken
  wallsJ side := if side then (nextTwo parameter next last nextAt lastAt joinNext).fill kan else doubleConstant (zero first)
  wallKAt side := by
    cases side
    · exact (over.natural first CubeSub.weaken).symm.trans
        ((congrArg (fun value => context.restrict value CubeSub.weaken) firstAt).trans (both_weaken parameter).symm)
    · exact (leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).fill_at kan
  wallJAt side := by
    cases side
    · exact (over.natural (constant (zero first)) CubeSub.weaken).symm.trans
        ((congrArg (fun value => context.restrict value CubeSub.weaken) (over.natural (zero first) CubeSub.weaken).symm).trans
          ((congrArg (fun value => context.restrict (context.restrict value CubeSub.weaken) CubeSub.weaken)
            (zero_at parameter first firstAt)).trans (both_weaken parameter).symm))
    · exact (nextTwo parameter next last nextAt lastAt joinNext).fill_at kan
  wallKLower side := by
    cases side
    · exact (restrict_weaken_close family first false).trans ((firstTwo parameter first next firstAt nextAt joinFirst).fill_lower kan).symm
    · exact ((leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).fill_lower kan).trans
        (kan.cchmFilling.upper (firstTwo parameter first next firstAt nextAt joinFirst).box
          (firstTwo parameter first next firstAt nextAt joinFirst).allowed).symm
  wallJLower side := by
    cases side
    · exact (restrict_weaken_close family (constant (zero first)) false).trans
        ((firstTwo parameter first next firstAt nextAt joinFirst).fill_wall kan false).symm
    · exact ((nextTwo parameter next last nextAt lastAt joinNext).fill_lower kan).trans
        ((firstTwo parameter first next firstAt nextAt joinFirst).fill_wall kan true).symm
  corners k j := by
    cases k <;> cases j
    · exact (restrict_weaken_lift family first (CubeSub.close false)).trans
        ((restrict_weaken_lift family (constant (zero first)) (CubeSub.close false)).trans
          (congrArg (constant (d := d)) (restrict_weaken_close family (zero first) false))).symm
    · exact (restrict_weaken_lift family first (CubeSub.close true)).trans
        ((congrArg (constant (d := d)) joinFirst).trans
          ((nextTwo parameter next last nextAt lastAt joinNext).fill_wall kan false).symm)
    · exact ((leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).fill_wall kan false).trans
        ((congrArg (constant (d := d)) (kan.concatenate_end parameter first next firstAt nextAt joinFirst false)).trans
          ((restrict_weaken_lift family (constant (zero first)) (CubeSub.close true)).trans
            (congrArg (constant (d := d)) (restrict_weaken_close family (zero first) true))).symm)
    · exact ((leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).fill_wall kan true).trans
        ((nextTwo parameter next last nextAt lastAt joinNext).fill_wall kan true).symm

private abbrev suppliedSquare :=
  (associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).composite kan

private theorem supplied_at :
    over.apply (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext) =
      context.restrict (rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).line CubeSub.weaken.lift := by
  let input := associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext
  refine (kan.atUpper input.box input.allowed).trans ?_
  refine (Box.end_restrict (context.restrict parameter CubeSub.weaken) (dropBoth d) true).symm.trans ?_
  exact (congrArg (fun value => context.restrict value (dropBoth d))
    (restrict_weaken_close context parameter true)).trans
      (((context.compose parameter CubeSub.weaken CubeSub.weaken).symm).trans (both_weaken parameter).symm)

private theorem supplied_lower :
    family.restrict (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
      (CubeSub.close false) = first :=
  ((associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).composite_k kan false).trans
    (restrict_weaken_close family first true)

private theorem supplied_upper :
    family.restrict (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
      (CubeSub.close true) = leftBracket kan parameter first next last firstAt nextAt lastAt joinFirst joinNext :=
  let left := leftBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext
  ((associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).composite_k kan true).trans
    (kan.cchmFilling.upper left.box left.allowed)

private theorem supplied_wall (side : Bool) :
    family.restrict (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
      (CubeSub.close side).lift = (rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).walls side := by
  refine (associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).composite_j kan side |>.trans ?_
  cases side
  · exact restrict_weaken_close family (constant (zero first)) true
  · exact kan.cchmFilling.upper (nextTwo parameter next last nextAt lastAt joinNext).box
      (nextTwo parameter next last nextAt lastAt joinNext).allowed

/-- An actual associator for the chosen concatenations, relative to
    both path endpoints. All of its boundary squares come from the
    given three paths and the selected Kan operations. -/
def concatenateAssociator : family.At ((d+1)+1) :=
  (rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).compareFiller kan
    (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_at kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_lower kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_wall kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)

theorem concatenateAssociator_zero :
    family.restrict (kan.concatenateAssociator parameter first next last firstAt nextAt lastAt joinFirst joinNext) (CubeSub.close false) =
      rightBracket kan parameter first next last firstAt nextAt lastAt joinFirst joinNext :=
  let right := rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext
  (right.compareFiller_kZero kan
    (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_at kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_lower kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_wall kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)).trans
      (kan.cchmFilling.upper right.box right.allowed)

theorem concatenateAssociator_one :
    family.restrict (kan.concatenateAssociator parameter first next last firstAt nextAt lastAt joinFirst joinNext) (CubeSub.close true) =
      leftBracket kan parameter first next last firstAt nextAt lastAt joinFirst joinNext :=
  ((rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).compareFiller_kOne kan
    (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_at kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_lower kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_wall kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)).trans
      (supplied_upper kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)

theorem concatenateAssociator_at :
    over.apply (kan.concatenateAssociator parameter first next last firstAt nextAt lastAt joinFirst joinNext) =
      context.restrict parameter (dropBoth d) := by
  refine ((rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).compareFiller_at kan
    (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_at kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_lower kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_wall kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)).trans ?_
  exact congrArg (fun site => context.restrict site (dropBoth d)) (restrict_weaken_close context parameter true)

theorem concatenateAssociator_fixed (side : Bool) :
    family.restrict (kan.concatenateAssociator parameter first next last firstAt nextAt lastAt joinFirst joinNext) (closeJ d side) =
      constant (if side then family.restrict last (CubeSub.close true) else zero first) := by
  refine ((rightBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).compareFiller_j kan
    (suppliedSquare kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_at kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_lower kan parameter first next last firstAt nextAt lastAt joinFirst joinNext)
    (supplied_wall kan parameter first next last firstAt nextAt lastAt joinFirst joinNext) side).trans ?_
  apply congrArg (constant (d := d))
  cases side
  · exact restrict_weaken_close family (zero first) true
  · exact kan.concatenate_end parameter next last nextAt lastAt joinNext true


end NatCubical.Glue.Sections.Kan
