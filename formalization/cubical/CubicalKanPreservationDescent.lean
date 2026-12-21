import CubicalRelativeTypes

namespace NatCubical.Glue.Sections.FamilyMap

open BoundSides (CubeSub)

universe u v w x y z

variable {A : Presheaf.{u}} {B : Presheaf.{v}} {C : Presheaf.{w}}
  {X : Presheaf.{x}} {Y : Presheaf.{y}} {Z : Presheaf.{z}}
  {a : Map A X} {b : Map B Y} {c : Map C Z} {f : Map X Y} {g : Map Y Z}

private def boxFromCube (over : Map A X) {d : Nat} (extent : Extent d) (cube : A.At (d + 1)) : Box over d where
  parameter := over.apply cube
  extent := extent
  cap := A.restrict cube (CubeSub.close false)
  side := {
    value := fun sub _ => A.restrict cube sub.lift
    natural := fun sub next _ _ =>
      (A.compose cube sub.lift next.lift).trans
        (congrArg (A.restrict cube) (CubeSub.lift_compose sub next))
    congruent := fun same _ _ => A.congruent cube same.lift }
  capAt := (over.natural cube (CubeSub.close false)).symm
  sideAt sub _ := (over.natural cube sub.lift).symm
  lower sub _ := by
    change A.restrict (A.restrict cube sub.lift) (CubeSub.close false) =
      A.restrict (A.restrict cube (CubeSub.close false)) sub
    rw [A.compose, A.compose, CubeSub.lift_close]

/-- Lift the entire chosen filler and restrict it to the cap and all
    active side probes to lift an original-face box. -/
theorem mapBox_surjective_on_allowed (first : FamilyMap a b f)
    (covers : ∀ d, Function.Surjective (@first.value.apply d))
    (kan : Kan Cofibrations.original b) {d : Nat} (box : Box b d)
    (allowed : Cofibrations.original.allows box.extent) :
    ∃ lifted : Box a d, first.mapBox lifted = box := by
  let filled := kan.cchmFilling.fill box allowed
  obtain ⟨cube, reads⟩ := covers (d+1) filled
  refine ⟨boxFromCube a box.extent cube, Box.ext_components ?_ rfl ?_ ?_⟩
  · exact (first.over cube).symm.trans
      ((congrArg b.apply reads).trans (kan.cchmFilling.atParameter box allowed))
  · exact (first.value.natural cube (CubeSub.close false)).symm.trans
      ((congrArg (fun value => B.restrict value (CubeSub.close false)) reads).trans
        (kan.cchmFilling.lower box allowed))
  · intro e sub before after
    exact (first.value.natural cube sub.lift).symm.trans
      ((congrArg (fun value => B.restrict value sub.lift) reads).trans
        (kan.cchmFilling.onSide box allowed sub after))

/-- Preservation of chosen original-face operations descends along a
    map covering every total cube. Both base changes are allowed. -/
theorem Preserves.cancel_surjective_left {first : FamilyMap a b f} {next : FamilyMap b c g}
    {firstKan : Kan Cofibrations.original a} {middleKan : Kan Cofibrations.original b}
    {lastKan : Kan Cofibrations.original c}
    (covers : ∀ d, Function.Surjective (@first.value.apply d))
    (firstPreserves : first.Preserves firstKan middleKan)
    (compositePreserves : (first.thenFamily next).Preserves firstKan lastKan) :
    next.Preserves middleKan lastKan := by
  intro d box allowed
  obtain ⟨lifted, rfl⟩ := mapBox_surjective_on_allowed first covers middleKan box allowed
  exact (congrArg next.value.apply (firstPreserves lifted allowed)).symm.trans
    ((compositePreserves lifted allowed).trans
      (lastKan.compose_equal (mapBox_then first next lifted).symm _ _))

end NatCubical.Glue.Sections.FamilyMap
