import CubicalRussellCompositionIso

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w z

namespace FamilyMap

variable {X Y Z : Presheaf} {a : Map X Y}
variable {S : Presheaf.{u}} {T : Presheaf.{v}} {U : Presheaf.{w}}
variable {s : Map S X} {t : Map T Y} {u : Map U Z} {b : Map Y Z}
variable {first : FamilyMap s t a} {second : FamilyMap t u b}

def Lift.thenLift (left : first.Lift) (right : second.Lift) : (first.thenFamily second).Lift where
  lift parameter value named :=
    left.lift parameter (right.lift (a.apply parameter) value named) (right.lift_parameter _ _ named)
  lift_parameter _ _ _ := left.lift_parameter _ _ _
  lift_value _ _ _ := (congrArg second.value.apply (left.lift_value _ _ _)).trans (right.lift_value _ _ _)
  ext names values := left.ext names (right.ext
    ((first.over _).trans ((congrArg a.apply names).trans (first.over _).symm)) values)

end FamilyMap

namespace Fibrant

variable {small : Presheaf.{w}} {large : Presheaf.{z}} {change : Map small large}
variable {source : Fibrant.{w,u} small} {target : Fibrant.{z,v} large}
variable (map : FamilyMap source.family.projection target.family.projection change)
variable (lift : map.Lift)

private abbrev projection := target.family.reindexFamilyMap change
private abbrev pullLift := target.family.reindexLift change

private def intoPullback : FamilyMap source.family.projection (target.reindex change).family.projection
    (Map.identityMap small) where
  value :=
    { apply := fun member => pullLift.lift member.1 (map.value.apply member) (map.over member)
      natural := fun member sub => by
        apply pullLift.ext
        · rfl
        · let current := pullLift.lift member.1 (map.value.apply member) (map.over member)
          let moved := source.family.total.restrict member sub
          exact (projection.value.natural current sub).symm.trans
            ((congrArg (fun value => target.family.total.restrict value sub)
              (pullLift.lift_value member.1 (map.value.apply member) (map.over member))).trans
              ((map.value.natural member sub).trans
                (pullLift.lift_value moved.1 (map.value.apply moved) (map.over moved)).symm)) }
  over member := pullLift.lift_parameter member.1 (map.value.apply member) (map.over member)

private theorem into_project {d : Nat} (member : source.family.total.At d) :
    projection.value.apply ((intoPullback map).value.apply member) = map.value.apply member :=
  pullLift.lift_value member.1 (map.value.apply member) (map.over member)

private def outOfPullback : FamilyMap (target.reindex change).family.projection source.family.projection
    (Map.identityMap small) where
  value :=
    { apply := fun member => lift.lift member.1 (projection.value.apply member) (projection.over member)
      natural := fun member sub => by
        let current := lift.lift member.1 (projection.value.apply member) (projection.over member)
        let moved := (target.reindex change).family.total.restrict member sub
        apply lift.ext
        · exact (source.family.projection.natural current sub).symm.trans
            ((congrArg (fun site => small.restrict site sub)
              (lift.lift_parameter member.1 (projection.value.apply member) (projection.over member))).trans
                (lift.lift_parameter moved.1 (projection.value.apply moved) (projection.over moved)).symm)
        · exact (map.value.natural current sub).symm.trans
            ((congrArg (fun value => target.family.total.restrict value sub)
              (lift.lift_value member.1 (projection.value.apply member) (projection.over member))).trans
              ((projection.value.natural member sub).trans
                (lift.lift_value moved.1 (projection.value.apply moved) (projection.over moved)).symm)) }
  over member := lift.lift_parameter member.1 (projection.value.apply member) (projection.over member)

private theorem out_project {d : Nat} (member : (target.reindex change).family.total.At d) :
    map.value.apply ((outOfPullback map lift).value.apply member) = projection.value.apply member :=
  lift.lift_value _ _ _

private theorem into_boxes {d : Nat} (box : Box source.family.projection d) :
    projection.mapBox ((intoPullback map).mapBox box) = map.mapBox box := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact into_project map box.cap
  · intro e sub before after
    exact into_project map (box.side.value sub before)

private theorem out_boxes {d : Nat} (box : Box (target.reindex change).family.projection d) :
    map.mapBox ((outOfPullback map lift).mapBox box) = projection.mapBox box := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact out_project map lift box.cap
  · intro e sub before after
    exact out_project map lift (box.side.value sub before)

variable (preserves : map.Preserves source.kan target.kan)

/-- A Kan-preserving family map with exact pullback lifts identifies
    its source with the reindexed target, including chosen composition. -/
def reindexIso : FibrantIso source (target.reindex change) where
  forward := intoPullback map
  backward := outOfPullback map lift
  backward_forward member := by
    apply lift.ext
    · exact ((outOfPullback map lift).over _).trans ((intoPullback map).over member)
    · exact (out_project map lift _).trans (into_project map member)
  forward_backward member := by
    apply pullLift.ext
    · exact ((intoPullback map).over _).trans ((outOfPullback map lift).over member)
    · exact (into_project map _).trans (out_project map lift member)
  forward_preserves box allowed := by
    apply pullLift.ext
    · exact ((intoPullback map).over _).trans ((source.kan.atUpper box allowed).trans
        (((target.reindex change).kan.atUpper ((intoPullback map).mapBox box) allowed).symm))
    · refine (into_project map _).trans ((preserves box allowed).trans ?_)
      exact (target.kan.compose_equal (into_boxes map box).symm _ _).trans
        ((target.reindex_preserves change ((intoPullback map).mapBox box) allowed).symm)
  backward_preserves box allowed := by
    apply lift.ext
    · exact ((outOfPullback map lift).over _).trans (((target.reindex change).kan.atUpper box allowed).trans
        ((source.kan.atUpper ((outOfPullback map lift).mapBox box) allowed).symm))
    · refine (out_project map lift _).trans ((target.reindex_preserves change box allowed).trans ?_)
      exact (target.kan.compose_equal (out_boxes map lift box).symm _ _).trans
        ((preserves ((outOfPullback map lift).mapBox box) allowed).symm)

theorem reindexIso_forward_project {d : Nat} (member : source.family.total.At d) :
    projection.value.apply ((reindexIso map lift preserves).forward.value.apply member) = map.value.apply member :=
  into_project map member

end Fibrant

end NatCubical.Glue.Sections
