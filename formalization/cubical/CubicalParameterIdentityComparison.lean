import CubicalFormationReindex

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {source target : Small context}
variable (comparison : Comparison source target (Map.identityMap context))

/-- Over the identity base map, invert the Cartesian comparison in
the original displayed types, with no reindexing cast in the fibre. -/
private def inverse :
    FamilyMap target.family.projection source.family.projection (Map.identityMap context) where
  value :=
    { apply := fun term => comparison.lift.lift term.1 term rfl
      natural := fun term sub => by
        let value := comparison.lift.lift term.1 term rfl
        let moved := target.family.total.restrict term sub
        apply comparison.lift.ext
        · exact (source.family.projection.natural value sub).symm.trans
            ((congrArg (fun parameter => context.restrict parameter sub)
              (comparison.lift.lift_parameter term.1 term rfl)).trans
              (comparison.lift.lift_parameter moved.1 moved rfl).symm)
        · exact (comparison.map.value.natural value sub).symm.trans
            ((congrArg (fun old => target.family.total.restrict old sub)
              (comparison.lift.lift_value term.1 term rfl)).trans
              (comparison.lift.lift_value moved.1 moved rfl).symm) }
  over term := comparison.lift.lift_parameter term.1 term rfl

private theorem inverse_projects {d : Nat} (value : target.family.total.At d) :
    comparison.map.value.apply (comparison.inverse.value.apply value) = value :=
  comparison.lift.lift_value value.1 value rfl

private theorem inverse_box {d : Nat} (box : Box target.family.projection d) :
    comparison.map.mapBox (comparison.inverse.mapBox box) = box := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact comparison.inverse_projects box.cap
  · intro e probe first next
    exact comparison.inverse_projects (box.side.value probe next)

/-- Specialization of the Cartesian isomorphism over an identity base.
The forward data are exactly the comparison map to the original type. -/
def identityIso : FibrantIso source target where
  forward := comparison.map
  backward := comparison.inverse
  backward_forward value := by
    apply comparison.lift.ext
    · exact (comparison.inverse.over (comparison.map.value.apply value)).trans (comparison.map.over value)
    · exact comparison.inverse_projects (comparison.map.value.apply value)
  forward_backward := comparison.inverse_projects
  forward_preserves := comparison.preserves
  backward_preserves box allowed := by
    apply comparison.lift.ext
    · exact ((comparison.inverse.over _).trans (target.kan.atUpper box allowed)).trans
        (source.kan.atUpper (comparison.inverse.mapBox box) allowed).symm
    · refine (comparison.inverse_projects (target.kan.compose box allowed)).trans ?_
      exact (target.kan.compose_equal (comparison.inverse_box box).symm allowed allowed).trans
        (comparison.preserves (comparison.inverse.mapBox box) allowed).symm

theorem identityIso_forward {d : Nat} (member : source.family.total.At d) :
    comparison.identityIso.forward.value.apply member = comparison.map.value.apply member :=
  rfl

end NatCubical.Glue.Sections.FormationCompiler.Comparison
