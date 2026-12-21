import CubicalHomotopyFibre
import CubicalUnglueTransport
import CubicalPathConcatenationAssociativity
import CubicalPresheafLineNaturality

namespace NatCubical.Glue.Sections.Kan

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}

section ConcatenationFill

variable {d e : Nat} {parameter : context.At d} {first next : family.At (d + 1)}
  {firstAt : over.apply first = context.restrict parameter CubeSub.weaken}
  {nextAt : over.apply next = context.restrict parameter CubeSub.weaken}
  {joins : family.restrict first (CubeSub.close true) = family.restrict next (CubeSub.close false)}
  (sub : CubeSub d e) {parameter' : context.At e} {first' next' : family.At (e + 1)}
  {firstAt' : over.apply first' = context.restrict parameter' CubeSub.weaken}
  {nextAt' : over.apply next' = context.restrict parameter' CubeSub.weaken}
  {joins' : family.restrict first' (CubeSub.close true) = family.restrict next' (CubeSub.close false)}
  (parameterEq : context.restrict parameter sub = parameter') (firstEq : family.restrict first sub.lift = first')
  (nextEq : family.restrict next sub.lift = next')

include parameterEq firstEq nextEq in
private theorem concatBox_pull : (concatenateBox parameter first next firstAt nextAt joins).pull sub =
    concatenateBox parameter' first' next' firstAt' nextAt' joins' := by
  apply TwoWallBox.eq_fields
  · exact (restrict_weaken_lift context parameter sub).trans (congrArg (fun site => context.restrict site CubeSub.weaken) parameterEq)
  · exact firstEq
  · intro side
    cases side
    · change family.restrict (family.restrict (family.restrict first (CubeSub.close false)) CubeSub.weaken) sub.lift =
        family.restrict (family.restrict first' (CubeSub.close false)) CubeSub.weaken
      exact (restrict_weaken_lift family (family.restrict first (CubeSub.close false)) sub).trans
        (congrArg (fun start => family.restrict start CubeSub.weaken)
          ((Box.end_restrict first sub false).trans (congrArg (fun line => family.restrict line (CubeSub.close false)) firstEq)))
    · exact nextEq

include parameterEq firstEq nextEq in
private theorem concatFill_pull (kan : Kan Cofibrations.original over) :
    family.restrict ((concatenateBox parameter first next firstAt nextAt joins).fill kan) sub.lift.lift =
      (concatenateBox parameter' first' next' firstAt' nextAt' joins').fill kan :=
  ((concatenateBox parameter first next firstAt nextAt joins).fill_natural kan sub).trans
    (congrArg (fun input => input.fill kan)
      (concatBox_pull (firstAt := firstAt) (nextAt := nextAt) (joins := joins) (firstAt' := firstAt') (nextAt' := nextAt')
        (joins' := joins') sub parameterEq firstEq nextEq))

include parameterEq firstEq nextEq in
private theorem concatTop_pull (kan : Kan Cofibrations.original over) :
    family.restrict (kan.concatenate parameter first next firstAt nextAt joins) sub.lift =
      kan.concatenate parameter' first' next' firstAt' nextAt' joins' :=
  (kan.natural _ _ sub.lift).trans (kan.compose_equal
    (((concatenateBox parameter first next firstAt nextAt joins).box_pull sub).trans
      (congrArg TwoWallBox.box
        (concatBox_pull (firstAt := firstAt) (nextAt := nextAt) (joins := joins) (firstAt' := firstAt') (nextAt' := nextAt')
          (joins' := joins') sub parameterEq firstEq nextEq))) _ _)

end ConcatenationFill

section CompareFiller

variable {d e : Nat} (kan : Kan Cofibrations.original over) (sub : CubeSub d e)
  (first : TwoWallBox over d) (next : TwoWallBox over e)
  (other : family.At ((d+1)+1)) (other' : family.At ((e+1)+1))
  (otherAt : over.apply other = context.restrict first.line CubeSub.weaken.lift)
  (otherLower : family.restrict other (CubeSub.close false) = first.cap)
  (otherWall : ∀ j, family.restrict other (CubeSub.close j).lift = first.walls j)
  (otherAt' : over.apply other' = context.restrict next.line CubeSub.weaken.lift)
  (otherLower' : family.restrict other' (CubeSub.close false) = next.cap)
  (otherWall' : ∀ j, family.restrict other' (CubeSub.close j).lift = next.walls j)
  (boxes : first.pull sub = next) (supplied : family.restrict other sub.lift.lift = other')

include boxes supplied in
private theorem comparisonBox_pull : (first.compareFillerBox kan other otherAt otherLower otherWall).pull sub =
    next.compareFillerBox kan other' otherAt' otherLower' otherWall' := by
  apply FourWallBox.eq_fields
  · exact congrArg TwoWallBox.line boxes
  · exact (restrict_weaken_lift family first.cap sub.lift).trans
      (congrArg (fun input => family.restrict input.cap CubeSub.weaken) boxes)
  · intro side
    cases side
    · exact (first.fill_natural kan sub).trans (congrArg (fun input => input.fill kan) boxes)
    · exact supplied
  · intro side
    exact (restrict_weakenLift_liftLift family (first.walls side) sub).trans
      (congrArg (fun input => family.restrict (input.walls side) CubeSub.weaken.lift) boxes)

include boxes supplied in
private theorem comparison_pull : family.restrict (first.compareFiller kan other otherAt otherLower otherWall) sub.lift.lift =
    next.compareFiller kan other' otherAt' otherLower' otherWall' :=
  ((first.compareFillerBox kan other otherAt otherLower otherWall).composite_natural kan sub).trans
    (congrArg (fun input => input.composite kan)
      (comparisonBox_pull kan sub first next other other' otherAt otherLower otherWall otherAt' otherLower' otherWall' boxes supplied))

end CompareFiller

section Associator

variable {d e : Nat} (kan : Kan Cofibrations.original over) (sub : CubeSub d e)
  {parameter : context.At d} {first next last : family.At (d + 1)}
  {firstAt : over.apply first = context.restrict parameter CubeSub.weaken}
  {nextAt : over.apply next = context.restrict parameter CubeSub.weaken}
  {lastAt : over.apply last = context.restrict parameter CubeSub.weaken}
  {joinFirst : family.restrict first (CubeSub.close true) = family.restrict next (CubeSub.close false)}
  {joinNext : family.restrict next (CubeSub.close true) = family.restrict last (CubeSub.close false)}
  {parameter' : context.At e} {first' next' last' : family.At (e + 1)}
  {firstAt' : over.apply first' = context.restrict parameter' CubeSub.weaken}
  {nextAt' : over.apply next' = context.restrict parameter' CubeSub.weaken}
  {lastAt' : over.apply last' = context.restrict parameter' CubeSub.weaken}
  {joinFirst' : family.restrict first' (CubeSub.close true) = family.restrict next' (CubeSub.close false)}
  {joinNext' : family.restrict next' (CubeSub.close true) = family.restrict last' (CubeSub.close false)}
  (parameterEq : context.restrict parameter sub = parameter') (firstEq : family.restrict first sub.lift = first')
  (nextEq : family.restrict next sub.lift = next') (lastEq : family.restrict last sub.lift = last')

include parameterEq firstEq nextEq lastEq in
private theorem associativeBox_pull :
    (associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).pull sub =
      associativeBox kan parameter' first' next' last' firstAt' nextAt' lastAt' joinFirst' joinNext' := by
  apply FourWallBox.eq_fields
  · exact (restrict_weaken_lift context parameter sub).trans (congrArg (fun site => context.restrict site CubeSub.weaken) parameterEq)
  · exact concatFill_pull sub parameterEq firstEq nextEq kan
  · intro side
    cases side
    · exact (restrict_weaken_lift family first sub.lift).trans (congrArg (fun line => family.restrict line CubeSub.weaken) firstEq)
    · exact concatFill_pull sub parameterEq (concatTop_pull sub parameterEq firstEq nextEq kan) lastEq kan
  · intro side
    cases side
    · change family.restrict (family.restrict (family.restrict (family.restrict first (CubeSub.close false))
        CubeSub.weaken) CubeSub.weaken) sub.lift.lift =
          family.restrict (family.restrict (family.restrict first' (CubeSub.close false)) CubeSub.weaken) CubeSub.weaken
      rw [restrict_weaken_lift family _ sub.lift, restrict_weaken_lift family _ sub, Box.end_restrict, firstEq]
    · exact concatFill_pull sub parameterEq nextEq lastEq kan

include parameterEq firstEq nextEq lastEq in
/-- The actual Kan associator commutes with simultaneous cube
    substitution, retaining both of its distinguished coordinates. -/
theorem concatenateAssociator_natural : family.restrict
    (kan.concatenateAssociator parameter first next last firstAt nextAt lastAt joinFirst joinNext) sub.lift.lift =
    kan.concatenateAssociator parameter' first' next' last' firstAt' nextAt' lastAt' joinFirst' joinNext' := by
  unfold concatenateAssociator
  refine comparison_pull kan sub _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact concatBox_pull sub parameterEq firstEq (concatTop_pull sub parameterEq nextEq lastEq kan)
  · exact ((associativeBox kan parameter first next last firstAt nextAt lastAt joinFirst joinNext).composite_natural kan sub).trans
      (congrArg (fun input => input.composite kan) (associativeBox_pull kan sub parameterEq firstEq nextEq lastEq))

end Associator

section Units

variable {d : Nat} (parameter : context.At d) (path : family.At (d + 1))
  (atBase : over.apply path = context.restrict parameter CubeSub.weaken)

private abbrev endpointConstant (side : Bool) : family.At (d + 1) :=
  family.restrict (family.restrict path (CubeSub.close side)) CubeSub.weaken

include atBase in
private theorem endpointConstant_at (side : Bool) : over.apply (endpointConstant path side) = context.restrict parameter CubeSub.weaken := by
  rw [← over.natural, ← over.natural, atBase, restrict_weaken_close]

private def unitBox (right : Bool) : TwoWallBox over d :=
  if right then concatenateBox parameter path (endpointConstant path true) atBase (endpointConstant_at parameter path atBase true)
    (restrict_weaken_close family _ false).symm
  else concatenateBox parameter (endpointConstant path false) path (endpointConstant_at parameter path atBase false) atBase
    (restrict_weaken_close family _ true)

private def suppliedUnitSquare (right : Bool) : family.At ((d + 1) + 1) :=
  family.restrict path (if right then CubeSub.weaken else Connection.diagonal d)

private theorem diagonal_left : CubeEquivalent ((Connection.diagonal d).thenDo (closeJ d false))
    ((CubeSub.close false).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && false) = false
  simp

include atBase in
private theorem unitSupplied_at (right : Bool) :
    over.apply (suppliedUnitSquare path right) = context.restrict (unitBox parameter path atBase right).line CubeSub.weaken.lift := by
  cases right <;>
    change over.apply (family.restrict path _) = context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift <;>
    rw [← over.natural, atBase, context.compose, context.compose]
  · rfl
  · exact congrArg (context.restrict parameter) (dropBoth_other d).symm

private theorem unitSupplied_lower (right : Bool) :
    family.restrict (suppliedUnitSquare path right) (CubeSub.close false) = (unitBox parameter path atBase right).cap := by
  cases right
  · change family.restrict (family.restrict path (Connection.diagonal d)) (CubeSub.close false) = endpointConstant path false
    exact (family.compose _ _ _).trans ((family.congruent path Connection.diagonal_lower).trans (family.compose _ _ _).symm)
  · exact restrict_weaken_close family path false

private theorem unitSupplied_wall (right side : Bool) :
    family.restrict (suppliedUnitSquare path right) (CubeSub.close side).lift = (unitBox parameter path atBase right).walls side := by
  cases right <;> cases side
  · change family.restrict (family.restrict path (Connection.diagonal d)) (closeJ d false) =
      family.restrict (family.restrict (endpointConstant path false) (CubeSub.close false)) CubeSub.weaken
    rw [restrict_weaken_close]
    exact (family.compose _ _ _).trans ((family.congruent path diagonal_left).trans (family.compose _ _ _).symm)
  · exact (family.compose _ _ _).trans ((family.congruent path Connection.diagonal_close_lift_upper).trans (family.identity path))
  · exact restrict_weaken_lift family path (CubeSub.close false)
  · exact restrict_weaken_lift family path (CubeSub.close true)

private theorem unitSupplied_upper (right : Bool) :
    family.restrict (suppliedUnitSquare path right) (CubeSub.close true) = path := by
  cases right
  · exact (family.compose _ _ _).trans ((family.congruent path Connection.diagonal_upper).trans (family.identity path))
  · exact restrict_weaken_close family path true

variable (kan : Kan Cofibrations.original over)

/-- The two unit squares are Kan comparisons with an explicit square
    over the same caps and walls. The left comparison uses the meet-
    coordinate square, and the right comparison uses weakening. -/
def concatenateUnit (right : Bool) : family.At ((d + 1) + 1) :=
  (unitBox parameter path atBase right).compareFiller kan (suppliedUnitSquare path right)
    (unitSupplied_at parameter path atBase right) (unitSupplied_lower parameter path atBase right)
    (unitSupplied_wall parameter path atBase right)

theorem concatenateUnit_at (right : Bool) : over.apply (kan.concatenateUnit parameter path atBase right) =
    context.restrict parameter (dropBoth d) := by
  have read := (unitBox parameter path atBase right).compareFiller_at kan (suppliedUnitSquare path right)
    (unitSupplied_at parameter path atBase right) (unitSupplied_lower parameter path atBase right)
    (unitSupplied_wall parameter path atBase right)
  cases right <;> exact read.trans
    (congrArg (fun point => context.restrict point (dropBoth d)) (restrict_weaken_close context parameter true))

theorem concatenateUnit_one (right : Bool) : family.restrict (kan.concatenateUnit parameter path atBase right) (CubeSub.close true) = path :=
  ((unitBox parameter path atBase right).compareFiller_kOne kan (suppliedUnitSquare path right)
    (unitSupplied_at parameter path atBase right) (unitSupplied_lower parameter path atBase right)
    (unitSupplied_wall parameter path atBase right)).trans (unitSupplied_upper path right)

theorem concatenateUnit_zero (right : Bool) : family.restrict (kan.concatenateUnit parameter path atBase right) (CubeSub.close false) =
    kan.compose (unitBox parameter path atBase right).box (unitBox parameter path atBase right).allowed :=
  ((unitBox parameter path atBase right).compareFiller_kZero kan (suppliedUnitSquare path right)
    (unitSupplied_at parameter path atBase right) (unitSupplied_lower parameter path atBase right)
    (unitSupplied_wall parameter path atBase right)).trans (kan.cchmFilling.upper _ _)

theorem concatenateUnit_fixed (right side : Bool) :
    family.restrict (kan.concatenateUnit parameter path atBase right) (closeJ d side) = endpointConstant path side := by
  refine ((unitBox parameter path atBase right).compareFiller_j kan (suppliedUnitSquare path right)
    (unitSupplied_at parameter path atBase right) (unitSupplied_lower parameter path atBase right)
    (unitSupplied_wall parameter path atBase right) side).trans ?_
  apply congrArg (fun endpoint => family.restrict endpoint CubeSub.weaken)
  cases right <;> cases side
  · change family.restrict (family.restrict (family.restrict (endpointConstant path false) (CubeSub.close false))
        CubeSub.weaken) (CubeSub.close true) = family.restrict path (CubeSub.close false)
    rw [restrict_weaken_close family, restrict_weaken_close family]
  · rfl
  · exact restrict_weaken_close family _ _
  · exact restrict_weaken_close family _ _

variable {e : Nat} (sub : CubeSub d e) {parameter' : context.At e} {path' : family.At (e + 1)}
  {atBase' : over.apply path' = context.restrict parameter' CubeSub.weaken}
  (parameterEq : context.restrict parameter sub = parameter') (pathEq : family.restrict path sub.lift = path')

include pathEq in
private theorem endpointConstant_pull (side : Bool) :
    family.restrict (endpointConstant path side) sub.lift = endpointConstant path' side :=
  (restrict_weaken_lift family (family.restrict path (CubeSub.close side)) sub).trans
    (congrArg (fun endpoint => family.restrict endpoint CubeSub.weaken)
      ((Box.end_restrict path sub side).trans (congrArg (fun line => family.restrict line (CubeSub.close side)) pathEq)))

include parameterEq pathEq in
private theorem unitBox_pull (right : Bool) :
    (unitBox parameter path atBase right).pull sub = unitBox parameter' path' atBase' right := by
  cases right
  · exact concatBox_pull (firstAt := endpointConstant_at parameter path atBase false) (nextAt := atBase)
      (joins := restrict_weaken_close family _ true) (firstAt' := endpointConstant_at parameter' path' atBase' false)
      (nextAt' := atBase') (joins' := restrict_weaken_close family _ true)
      sub parameterEq (endpointConstant_pull path sub pathEq false) pathEq
  · exact concatBox_pull (firstAt := atBase) (nextAt := endpointConstant_at parameter path atBase true)
      (joins := (restrict_weaken_close family _ false).symm) (firstAt' := atBase')
      (nextAt' := endpointConstant_at parameter' path' atBase' true) (joins' := (restrict_weaken_close family _ false).symm)
      sub parameterEq pathEq (endpointConstant_pull path sub pathEq true)

include pathEq in
private theorem unitSupplied_pull (right : Bool) :
    family.restrict (suppliedUnitSquare path right) sub.lift.lift = suppliedUnitSquare path' right := by
  cases right
  · change family.restrict (family.restrict path (Connection.diagonal d)) sub.lift.lift =
      family.restrict path' (Connection.diagonal e)
    rw [family.compose, Connection.diagonal_lift, ← family.compose, pathEq]
  · exact (restrict_weaken_lift family path sub.lift).trans (congrArg (fun line => family.restrict line CubeSub.weaken) pathEq)

include parameterEq pathEq in
theorem concatenateUnit_natural (right : Bool) :
    family.restrict (kan.concatenateUnit parameter path atBase right) sub.lift.lift = kan.concatenateUnit parameter' path' atBase' right :=
  comparison_pull kan sub _ _ _ _ _ _ _ _ _ _
    (unitBox_pull parameter path atBase sub parameterEq pathEq right) (unitSupplied_pull path sub pathEq right)

end Units

section Postcomposition

variable {output : Presheaf.{u}} {base : Presheaf.{v}} {overOutput : Map output base}
  {move : Map context base} (maps : FamilyMap over overOutput move)
  (sourceKan : Kan Cofibrations.original over) (targetKan : Kan Cofibrations.original overOutput)
  {d : Nat} (parameter : context.At d) (first next : family.At (d + 1))
  (firstAt : over.apply first = context.restrict parameter CubeSub.weaken)
  (nextAt : over.apply next = context.restrict parameter CubeSub.weaken)
  (joins : family.restrict first (CubeSub.close true) = family.restrict next (CubeSub.close false))

private theorem mappedLineAt {line : family.At (d + 1)}
    (checked : over.apply line = context.restrict parameter CubeSub.weaken) :
    overOutput.apply (maps.value.apply line) = base.restrict (move.apply parameter) CubeSub.weaken :=
  (maps.over line).trans ((congrArg move.apply checked).trans (move.natural parameter _).symm)

include joins in
private theorem mappedJoin : output.restrict (maps.value.apply first) (CubeSub.close true) =
    output.restrict (maps.value.apply next) (CubeSub.close false) :=
  (maps.value.natural first _).trans ((congrArg maps.value.apply joins).trans (maps.value.natural next _).symm)

private abbrev inputBox := concatenateBox parameter first next firstAt nextAt joins
private abbrev mappedBox := concatenateBox (move.apply parameter) (maps.value.apply first) (maps.value.apply next)
  (mappedLineAt maps parameter firstAt) (mappedLineAt maps parameter nextAt) (mappedJoin maps first next joins)
private abbrev supplied := maps.value.apply ((inputBox parameter first next firstAt nextAt joins).fill sourceKan)

private theorem mappedFill_at : overOutput.apply (supplied maps sourceKan parameter first next firstAt nextAt joins) =
    base.restrict (mappedBox maps parameter first next firstAt nextAt joins).line CubeSub.weaken.lift :=
  (maps.over _).trans
    ((congrArg move.apply ((inputBox parameter first next firstAt nextAt joins).fill_at sourceKan)).trans
      (((move.natural (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift).symm).trans
        (congrArg (fun line => base.restrict line CubeSub.weaken.lift) (move.natural parameter CubeSub.weaken).symm)))

private theorem mappedFill_lower : output.restrict (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (CubeSub.close false) = (mappedBox maps parameter first next firstAt nextAt joins).cap :=
  (maps.value.natural _ _).trans (congrArg maps.value.apply ((inputBox parameter first next firstAt nextAt joins).fill_lower sourceKan))

private theorem mappedFill_wall (side : Bool) : output.restrict
    (supplied maps sourceKan parameter first next firstAt nextAt joins) (CubeSub.close side).lift =
      (mappedBox maps parameter first next firstAt nextAt joins).walls side := by
  refine (maps.value.natural _ _).trans
    ((congrArg maps.value.apply ((inputBox parameter first next firstAt nextAt joins).fill_wall sourceKan side)).trans ?_)
  cases side
  · exact (maps.value.natural (family.restrict first (CubeSub.close false)) CubeSub.weaken).symm.trans
      (congrArg (fun endpoint => output.restrict endpoint CubeSub.weaken) (maps.value.natural first (CubeSub.close false)).symm)
  · rfl

/-- Comparing the mapped source filler with the target filler gives a
    relative square even for a map that changes the chosen Kan operation. -/
def concatenatePostcompose : output.At ((d + 1) + 1) :=
  (mappedBox maps parameter first next firstAt nextAt joins).compareFiller targetKan
    (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_at maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_lower maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_wall maps sourceKan parameter first next firstAt nextAt joins)

theorem concatenatePostcompose_at :
    overOutput.apply (concatenatePostcompose maps sourceKan targetKan parameter first next firstAt nextAt joins) =
      base.restrict (move.apply parameter) (dropBoth d) :=
  ((mappedBox maps parameter first next firstAt nextAt joins).compareFiller_at targetKan
    (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_at maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_lower maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_wall maps sourceKan parameter first next firstAt nextAt joins)).trans
    (congrArg (fun point => base.restrict point (dropBoth d)) (restrict_weaken_close base (move.apply parameter) true))

theorem concatenatePostcompose_zero : output.restrict
    (concatenatePostcompose maps sourceKan targetKan parameter first next firstAt nextAt joins) (CubeSub.close false) =
    targetKan.concatenate (move.apply parameter) (maps.value.apply first) (maps.value.apply next)
      (mappedLineAt maps parameter firstAt) (mappedLineAt maps parameter nextAt) (mappedJoin maps first next joins) :=
  ((mappedBox maps parameter first next firstAt nextAt joins).compareFiller_kZero targetKan
    (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_at maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_lower maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_wall maps sourceKan parameter first next firstAt nextAt joins)).trans (targetKan.cchmFilling.upper _ _)

theorem concatenatePostcompose_one : output.restrict
    (concatenatePostcompose maps sourceKan targetKan parameter first next firstAt nextAt joins) (CubeSub.close true) =
    maps.value.apply (sourceKan.concatenate parameter first next firstAt nextAt joins) :=
  ((mappedBox maps parameter first next firstAt nextAt joins).compareFiller_kOne targetKan
    (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_at maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_lower maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_wall maps sourceKan parameter first next firstAt nextAt joins)).trans
    ((maps.value.natural _ _).trans (congrArg maps.value.apply (sourceKan.cchmFilling.upper _ _)))

theorem concatenatePostcompose_fixed (side : Bool) : output.restrict
    (concatenatePostcompose maps sourceKan targetKan parameter first next firstAt nextAt joins) (closeJ d side) =
    output.restrict (if side then output.restrict (maps.value.apply next) (CubeSub.close true)
      else output.restrict (maps.value.apply first) (CubeSub.close false)) CubeSub.weaken := by
  refine ((mappedBox maps parameter first next firstAt nextAt joins).compareFiller_j targetKan
    (supplied maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_at maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_lower maps sourceKan parameter first next firstAt nextAt joins)
    (mappedFill_wall maps sourceKan parameter first next firstAt nextAt joins) side).trans ?_
  cases side
  · exact congrArg (fun endpoint => output.restrict endpoint CubeSub.weaken) (restrict_weaken_close output _ true)
  · rfl

variable {e : Nat} (sub : CubeSub d e) {parameter' : context.At e} {first' next' : family.At (e + 1)}
  {firstAt' : over.apply first' = context.restrict parameter' CubeSub.weaken}
  {nextAt' : over.apply next' = context.restrict parameter' CubeSub.weaken}
  {joins' : family.restrict first' (CubeSub.close true) = family.restrict next' (CubeSub.close false)}
  (parameterEq : context.restrict parameter sub = parameter') (firstEq : family.restrict first sub.lift = first')
  (nextEq : family.restrict next sub.lift = next')

include parameterEq firstEq nextEq in
theorem concatenatePostcompose_natural : output.restrict
    (concatenatePostcompose maps sourceKan targetKan parameter first next firstAt nextAt joins) sub.lift.lift =
    concatenatePostcompose maps sourceKan targetKan parameter' first' next' firstAt' nextAt' joins' := by
  refine comparison_pull targetKan sub _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact concatBox_pull sub ((move.natural parameter sub).trans (congrArg move.apply parameterEq))
      ((maps.value.natural first sub.lift).trans (congrArg maps.value.apply firstEq))
      ((maps.value.natural next sub.lift).trans (congrArg maps.value.apply nextEq))
  · exact (maps.value.natural _ sub.lift.lift).trans (congrArg maps.value.apply (concatFill_pull sub parameterEq firstEq nextEq sourceKan))

end Postcomposition

end NatCubical.Glue.Sections.Kan

namespace NatCubical.Glue.Sections.RelativeMapHomotopy

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ)

universe u v

variable {source target : Presheaf.{u}} {context : Presheaf.{v}}
  {overSource : Map source context} {overTarget : Map target context}

private theorem concat_congr (kan : Kan Cofibrations.original overTarget) {d : Nat}
    {firstParameter nextParameter : context.At d} {first next shiftedFirst shiftedNext : target.At (d + 1)}
    (parameter : firstParameter = nextParameter) (one : first = shiftedFirst) (two : next = shiftedNext)
    (firstAt : overTarget.apply first = context.restrict firstParameter CubeSub.weaken)
    (nextAt : overTarget.apply next = context.restrict firstParameter CubeSub.weaken)
    (shiftedFirstAt : overTarget.apply shiftedFirst = context.restrict nextParameter CubeSub.weaken)
    (shiftedNextAt : overTarget.apply shiftedNext = context.restrict nextParameter CubeSub.weaken)
    (joins : target.restrict first (CubeSub.close true) = target.restrict next (CubeSub.close false))
    (shiftedJoin : target.restrict shiftedFirst (CubeSub.close true) = target.restrict shiftedNext (CubeSub.close false)) :
    kan.concatenate firstParameter first next firstAt nextAt joins =
      kan.concatenate nextParameter shiftedFirst shiftedNext shiftedFirstAt shiftedNextAt shiftedJoin := by
  cases parameter
  cases one
  cases two
  rfl

private theorem joinedAt (first next : RelativeMapHomotopy overSource overTarget)
    (joins : first.atEnd true = next.atEnd false) {d : Nat} (point : source.At d) :
    target.restrict (first.line point) (CubeSub.close true) = target.restrict (next.line point) (CubeSub.close false) :=
  congrArg (fun map => map.value.apply point) joins

private theorem lineAt_restrict (line : RelativeMapHomotopy overSource overTarget) {d e : Nat}
    (point : source.At d) (sub : CubeSub d e) :
    overTarget.apply (target.restrict (line.line point) sub.lift) =
      context.restrict (context.restrict (overSource.apply point) sub) CubeSub.weaken :=
  (overTarget.natural (line.line point) sub.lift).symm.trans
    ((congrArg (fun parameter => context.restrict parameter sub.lift) (line.lineAt point)).trans
      (restrict_weaken_lift context (overSource.apply point) sub))

private theorem joinedAt_restrict (first next : RelativeMapHomotopy overSource overTarget)
    (joins : first.atEnd true = next.atEnd false) {d e : Nat} (point : source.At d) (sub : CubeSub d e) :
    target.restrict (target.restrict (first.line point) sub.lift) (CubeSub.close true) =
      target.restrict (target.restrict (next.line point) sub.lift) (CubeSub.close false) :=
  (Box.end_restrict (first.line point) sub true).symm.trans
    ((congrArg (fun endCube => target.restrict endCube sub) (joinedAt first next joins point)).trans
      (Box.end_restrict (next.line point) sub false))

variable (kan : Kan Cofibrations.original overTarget) (first next : RelativeMapHomotopy overSource overTarget)
  (joins : first.atEnd true = next.atEnd false)

/-- Concatenate the two genuine relative lines by the target's
    Kan box. The construction is uniform in all generalized source cubes. -/
def concatenate : RelativeMapHomotopy overSource overTarget where
  line point := kan.concatenate (overSource.apply point) (first.line point) (next.line point)
    (first.lineAt point) (next.lineAt point) (joinedAt first next joins point)
  lineAt point := kan.concatenate_at (overSource.apply point) (first.line point) (next.line point)
    (first.lineAt point) (next.lineAt point) (joinedAt first next joins point)
  natural point sub :=
    (kan.concatenate_natural (overSource.apply point) (first.line point) (next.line point)
      (first.lineAt point) (next.lineAt point) (joinedAt first next joins point) sub
      (lineAt_restrict first point sub) (lineAt_restrict next point sub) (joinedAt_restrict first next joins point sub)).trans
      (concat_congr kan (overSource.natural point sub) (first.natural point sub) (next.natural point sub)
        _ _ _ _ _ _)

theorem concatenate_end (side : Bool) : (concatenate kan first next joins).atEnd side =
    if side then next.atEnd true else first.atEnd false := by
  cases side <;> apply FamilyMap.equal_of_value_eq <;> intro degree point
  · exact kan.concatenate_end (overSource.apply point) _ _ _ _ _ false
  · exact kan.concatenate_end (overSource.apply point) _ _ _ _ _ true

theorem concatenate_left : (concatenate kan first next joins).atEnd false = first.atEnd false :=
  concatenate_end kan first next joins false

theorem concatenate_right : (concatenate kan first next joins).atEnd true = next.atEnd true :=
  concatenate_end kan first next joins true

/-- A relative square of family maps, retaining the two new coordinates
    under every substitution on the ordinary source cubes. -/
structure CoherenceSquare (overSource : Map source context) (overTarget : Map target context) where
  square : ∀ {d}, source.At d → target.At ((d + 1) + 1)
  over : ∀ {d} (point : source.At d), overTarget.apply (square point) = context.restrict (overSource.apply point) (dropBoth d)
  natural : ∀ {d e} (point : source.At d) (sub : CubeSub d e),
    target.restrict (square point) sub.lift.lift = square (source.restrict point sub)

namespace CoherenceSquare

def atEnd (coherence : CoherenceSquare overSource overTarget) (side : Bool) :
    RelativeMapHomotopy overSource overTarget where
  line point := target.restrict (coherence.square point) (CubeSub.close side)
  lineAt point := by
    rw [← overTarget.natural, coherence.over, context.compose]
    congr 1
  natural point sub := (Box.end_restrict (coherence.square point) sub.lift side).trans
    (congrArg (fun square => target.restrict square (CubeSub.close side)) (coherence.natural point sub))

end CoherenceSquare

variable (last : RelativeMapHomotopy overSource overTarget) (joinLast : next.atEnd true = last.atEnd false)

def leftAssociated : RelativeMapHomotopy overSource overTarget :=
  concatenate kan (concatenate kan first next joins) last ((concatenate_right kan first next joins).trans joinLast)

def rightAssociated : RelativeMapHomotopy overSource overTarget :=
  concatenate kan first (concatenate kan next last joinLast) (joins.trans (concatenate_left kan next last joinLast).symm)

/-- The associator consists of the actual relative Kan comparison
    square at every source cube, with simultaneous signed naturality. -/
def associator : CoherenceSquare overSource overTarget where
  square point := kan.concatenateAssociator (overSource.apply point) (first.line point) (next.line point) (last.line point)
    (first.lineAt point) (next.lineAt point) (last.lineAt point) (joinedAt first next joins point) (joinedAt next last joinLast point)
  over point := kan.concatenateAssociator_at (overSource.apply point) _ _ _ _ _ _ _ _
  natural point sub := kan.concatenateAssociator_natural sub (overSource.natural point sub)
    (first.natural point sub) (next.natural point sub) (last.natural point sub)

private theorem line_eq {one two : RelativeMapHomotopy overSource overTarget} (same : @one.line = @two.line) : one = two := by
  cases one
  cases two
  cases same
  rfl

theorem associator_end (side : Bool) : (associator kan first next joins last joinLast).atEnd side =
    if side then leftAssociated kan first next joins last joinLast else rightAssociated kan first next joins last joinLast := by
  cases side <;> apply line_eq <;> funext degree point
  · exact kan.concatenateAssociator_zero _ _ _ _ _ _ _ _ _
  · exact kan.concatenateAssociator_one _ _ _ _ _ _ _ _ _

theorem associator_fixed (side : Bool) {d : Nat} (point : source.At d) :
    target.restrict ((associator kan first next joins last joinLast).square point) (closeJ d side) =
      target.restrict ((if side then last.atEnd true else first.atEnd false).value.apply point) CubeSub.weaken := by
  cases side
  · exact kan.concatenateAssociator_fixed _ _ _ _ _ _ _ _ _ false
  · exact kan.concatenateAssociator_fixed _ _ _ _ _ _ _ _ _ true

section SourceChange

variable {earlier : Presheaf.{u}} (change : Map earlier source)

def precompose (line : RelativeMapHomotopy overSource overTarget) :
    RelativeMapHomotopy (change.thenMap overSource) overTarget where
  line point := line.line (change.apply point)
  lineAt point := line.lineAt (change.apply point)
  natural point sub := (line.natural (change.apply point) sub).trans (congrArg line.line (change.natural point sub))

def precomposeEnd (map : FamilyMap overSource overTarget (Map.identityMap context)) :
    FamilyMap (change.thenMap overSource) overTarget (Map.identityMap context) :=
  ⟨change.thenMap map.value, fun point => map.over (change.apply point)⟩

theorem precompose_atEnd (line : RelativeMapHomotopy overSource overTarget) (side : Bool) :
    (line.precompose change).atEnd side = precomposeEnd change (line.atEnd side) := rfl

def CoherenceSquare.precompose (coherence : CoherenceSquare overSource overTarget) :
    CoherenceSquare (change.thenMap overSource) overTarget where
  square point := coherence.square (change.apply point)
  over point := coherence.over (change.apply point)
  natural point sub := (coherence.natural (change.apply point) sub).trans (congrArg coherence.square (change.natural point sub))

theorem concatenate_precompose : (concatenate kan first next joins).precompose change =
    concatenate kan (first.precompose change) (next.precompose change) (congrArg (precomposeEnd change) joins) := rfl

theorem associator_precompose : (associator kan first next joins last joinLast).precompose change =
    associator kan (first.precompose change) (next.precompose change) (congrArg (precomposeEnd change) joins)
      (last.precompose change) (congrArg (precomposeEnd change) joinLast) := rfl

end SourceChange

section RelativeUnits

def stationary (map : FamilyMap overSource overTarget (Map.identityMap context)) : RelativeMapHomotopy overSource overTarget where
  line point := target.restrict (map.value.apply point) CubeSub.weaken
  lineAt point := (overTarget.natural (map.value.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun parameter => context.restrict parameter CubeSub.weaken) (map.over point))
  natural point sub := (restrict_weaken_lift target (map.value.apply point) sub).trans
    (congrArg (fun point => target.restrict point CubeSub.weaken) (map.value.natural point sub))

theorem stationary_end (map : FamilyMap overSource overTarget (Map.identityMap context)) (side : Bool) :
    (stationary map).atEnd side = map :=
  FamilyMap.equal_of_value_eq fun point => restrict_weaken_close target (map.value.apply point) side

variable (path : RelativeMapHomotopy overSource overTarget)

def unitComposite (right : Bool) : RelativeMapHomotopy overSource overTarget :=
  if right then concatenate kan path (stationary (path.atEnd true)) (stationary_end _ false).symm
  else concatenate kan (stationary (path.atEnd false)) path (stationary_end _ true)

/-- A parameterized left or right unit homotopy from the selected
    concatenation to the original path, with both endpoints fixed. -/
def unitCoherence (right : Bool) : CoherenceSquare overSource overTarget where
  square point := kan.concatenateUnit (overSource.apply point) (path.line point) (path.lineAt point) right
  over point := kan.concatenateUnit_at (overSource.apply point) (path.line point) (path.lineAt point) right
  natural point sub := kan.concatenateUnit_natural _ _ _ sub (overSource.natural point sub) (path.natural point sub) right

theorem unitCoherence_zero (right : Bool) : (unitCoherence kan path right).atEnd false = unitComposite kan path right := by
  cases right <;> apply line_eq <;> funext degree point
  · exact kan.concatenateUnit_zero _ _ _ false
  · exact kan.concatenateUnit_zero _ _ _ true

theorem unitCoherence_one (right : Bool) : (unitCoherence kan path right).atEnd true = path := by
  apply line_eq
  funext degree point
  exact kan.concatenateUnit_one _ _ _ right

theorem unitCoherence_fixed (right side : Bool) {d : Nat} (point : source.At d) :
    target.restrict ((unitCoherence kan path right).square point) (closeJ d side) =
      target.restrict ((path.atEnd side).value.apply point) CubeSub.weaken :=
  kan.concatenateUnit_fixed _ _ _ right side

end RelativeUnits

end NatCubical.Glue.Sections.RelativeMapHomotopy
