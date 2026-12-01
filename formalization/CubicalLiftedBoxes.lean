import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Box

theorem side_value_eq {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    {first next : Box over d} (same : first = next) (sub : CubeSub d e)
    (before : first.extent.holds sub) (after : next.extent.holds sub) :
    first.side.value sub before = next.side.value sub after := by
  subst next
  rfl

end Box

namespace FamilyMap.Lift

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {new : Presheaf.{w}} {old : Presheaf.{z}}
variable {sourceOver : Map source new} {targetOver : Map target old} {change : Map new old}
variable {map : FamilyMap sourceOver targetOver change} (lift : map.Lift)
variable (box : Box targetOver d) (parameter : new.At (d+1)) (named : change.apply parameter = box.parameter)

include named in
private theorem cap_parameter :
    targetOver.apply box.cap = change.apply (new.restrict parameter (CubeSub.close false)) := by
  rw [box.capAt, ← change.natural, named]

include named in
private theorem side_parameter (sub : CubeSub d e) (active : box.extent.holds sub) :
    targetOver.apply (box.side.value sub active) = change.apply (new.restrict parameter sub.lift) := by
  rw [box.sideAt, ← change.natural, named]

def liftWall : Wall source box.extent where
  value sub active :=
    lift.lift (new.restrict parameter sub.lift) (box.side.value sub active) (side_parameter box parameter named sub active)
  natural sub next active after := by
    apply lift.ext
    · rw [← sourceOver.natural, lift.lift_parameter, lift.lift_parameter, new.compose, CubeSub.lift_compose]
    · rw [← map.value.natural, lift.lift_value, lift.lift_value]
      exact box.side.natural sub next active after
  congruent same active after := by
    apply lift.ext
    · rw [lift.lift_parameter, lift.lift_parameter]
      exact new.congruent parameter same.lift
    · rw [lift.lift_value, lift.lift_value]
      exact box.side.congruent same active after

/-- Reconstruct an entire pullback box from a box and its new line.
    No chosen wall value or boundary is changed by projection. -/
def liftBox : Box sourceOver d where
  parameter := parameter
  extent := box.extent
  cap := lift.lift (new.restrict parameter (CubeSub.close false)) box.cap (cap_parameter box parameter named)
  side := lift.liftWall box parameter named
  capAt := lift.lift_parameter _ _ _
  sideAt sub active := lift.lift_parameter _ _ _
  lower sub active := by
    apply lift.ext
    · change sourceOver.apply (source.restrict ((lift.liftWall box parameter named).value sub active) (CubeSub.close false)) =
        sourceOver.apply (source.restrict (lift.lift _ box.cap _) sub)
      rw [← sourceOver.natural, ← sourceOver.natural]
      change new.restrict (sourceOver.apply (lift.lift (new.restrict parameter sub.lift) (box.side.value sub active) _))
        (CubeSub.close false) = _
      rw [lift.lift_parameter, lift.lift_parameter, Box.end_restrict]
    · change map.value.apply (source.restrict ((lift.liftWall box parameter named).value sub active) (CubeSub.close false)) =
        map.value.apply (source.restrict (lift.lift _ box.cap _) sub)
      rw [← map.value.natural, ← map.value.natural]
      change target.restrict (map.value.apply (lift.lift (new.restrict parameter sub.lift) (box.side.value sub active) _))
        (CubeSub.close false) = _
      rw [lift.lift_value, lift.lift_value]
      exact box.lower sub active

theorem liftBox_projects : map.mapBox (lift.liftBox box parameter named) = box := by
  apply Box.ext_components (left := map.mapBox (lift.liftBox box parameter named)) (right := box)
    named rfl (lift.lift_value _ _ _)
  intro e sub before after
  exact lift.lift_value _ _ _

include lift in
theorem boxes_equal {first next : Box sourceOver d} (sameLine : first.parameter = next.parameter)
    (sameImage : map.mapBox first = map.mapBox next) : first = next := by
  apply Box.ext_components sameLine (congrArg (fun input : Box targetOver d => input.extent) sameImage)
  · apply lift.ext
    · exact first.capAt.trans ((congrArg (fun line => new.restrict line (CubeSub.close false)) sameLine).trans next.capAt.symm)
    · exact congrArg (fun input : Box targetOver d => input.cap) sameImage
  · intro e sub before after
    apply lift.ext
    · exact (first.sideAt sub before).trans ((congrArg (fun line => new.restrict line sub.lift) sameLine).trans
        (next.sideAt sub after).symm)
    · exact Box.side_value_eq sameImage sub before after

theorem value_lift_natural (parameter : new.At d) (value : target.At d)
    (over : targetOver.apply value = change.apply parameter) (sub : CubeSub d e)
    (after : targetOver.apply (target.restrict value sub) = change.apply (new.restrict parameter sub)) :
    source.restrict (lift.lift parameter value over) sub =
      lift.lift (new.restrict parameter sub) (target.restrict value sub) after := by
  apply lift.ext
  · rw [← sourceOver.natural, lift.lift_parameter, lift.lift_parameter]
  · rw [← map.value.natural, lift.lift_value, lift.lift_value]

end FamilyMap.Lift

end NatCubical.Glue.Sections
