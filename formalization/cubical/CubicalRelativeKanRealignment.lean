import CubicalPresheafFilling
import CubicalFibreExtensionPatching
import CubicalLiftedBoxes

namespace NatCubical.Glue.Sections.RelativeKanRealignment

open BoundSides (CubeSub)

universe u v

noncomputable section

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  (face : CofibrantParameterFace Cofibrations.original context)

namespace Region

/-- The part of the original exterior cube where the *whole* parameter
    line stays in the chosen face. -/
def onFace {d} (box : Box over d) : Extent d where
  holds sub := face.Holds (context.restrict box.parameter sub.lift)
  stable := by
    intro e f sub active next
    rw [← CubeSub.lift_compose, ← context.compose]
    exact face.stable active next.lift
  congruent same := by rw [context.congruent box.parameter same.lift]

theorem onFace_pull {d e} (box : Box over d) (sub : CubeSub d e) :
    (onFace face box).pull sub = onFace face (box.pull sub) := by
  apply Extent.ext_holds
  intro f next
  change face.Holds (context.restrict box.parameter (sub.thenDo next).lift) ↔
    face.Holds (context.restrict (context.restrict box.parameter sub.lift) next.lift)
  rw [context.compose, CubeSub.lift_compose]

theorem onFace_allowed {d} (box : Box over d) : Cofibrations.original.allows (onFace face box) := by
  obtain ⟨guard, selected⟩ := face.allows box.parameter
  refine ⟨Extent.quantifyNewest guard, Extent.ext_holds ?_⟩
  intro e sub
  change (Extent.formula (Extent.quantifyNewest guard)).holds sub ↔
    face.Holds (context.restrict box.parameter sub.lift)
  rw [face.restriction_holds, ← selected, Extent.formula_holds, Extent.formula_holds, Extent.quantified_truth]

end Region

open Region (onFace onFace_pull onFace_allowed)

variable {face}

/-- Compatible full fillings of every box at the exterior probes whose
    parameter lines are entirely on the selected face. -/
structure ChosenWall where
  wall : ∀ {d} (box : Box over d), Cofibrations.original.allows box.extent → Wall family (onFace face box)
  overAt : ∀ {d e} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (onFace face box).holds sub),
    over.apply ((wall box allowed).value sub active) = context.restrict box.parameter sub.lift
  lower : ∀ {d e} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (onFace face box).holds sub),
    ((wall box allowed).endpoint false).value sub active = family.restrict box.cap sub
  overlap : ∀ {d e} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (onFace face box).holds sub) (outer : box.extent.holds sub),
    (wall box allowed).value sub active = box.side.value sub outer
  pull : ∀ {d e f} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (next : CubeSub e f) (active : (onFace face box).holds (sub.thenDo next))
    (new : (onFace face (box.pull sub)).holds next),
    (wall box allowed).value (sub.thenDo next) active =
      (wall (box.pull sub) (Cofibrations.original.pull allowed sub)).value next new

namespace ChosenWall

variable (chosen : ChosenWall (over := over) (face := face))
  {d : Nat} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)

private local instance {n e : Nat} (extent : Extent n) (sub : CubeSub n e) : Decidable (extent.holds sub) :=
  Classical.propDecidable _

private def joined := (chosen.wall box allowed).union box.side (chosen.overlap box allowed)

private theorem joined_inner {e : Nat} (sub : CubeSub d e) (active : (onFace face box).holds sub) :
    (joined chosen box allowed).value sub (.inl active) = (chosen.wall box allowed).value sub active :=
  Wall.union_left _ _ _ sub active

private theorem joined_outer {e : Nat} (sub : CubeSub d e) (active : box.extent.holds sub) :
    (joined chosen box allowed).value sub (.inr active) = box.side.value sub active :=
  Wall.union_right _ _ _ sub active

private def enlarged : Box over d where
  parameter := box.parameter
  extent := (onFace face box).union box.extent
  cap := box.cap
  side := joined chosen box allowed
  capAt := box.capAt
  sideAt sub active := by
    rcases active with inner | outer
    · rw [joined_inner]
      exact chosen.overAt box allowed sub inner
    · rw [joined_outer]
      exact box.sideAt sub outer
  lower sub active := by
    rcases active with inner | outer
    · change family.restrict ((joined chosen box allowed).value sub (.inl inner)) (CubeSub.close false) = _
      rw [joined_inner]
      exact chosen.lower box allowed sub inner
    · change family.restrict ((joined chosen box allowed).value sub (.inr outer)) (CubeSub.close false) = _
      rw [joined_outer]
      exact box.lower sub outer

private theorem enlarged_allowed : Cofibrations.original.allows (enlarged chosen box allowed).extent :=
  Cofibrations.original.union (onFace_allowed face box) allowed

private theorem enlarged_pull {e : Nat} (sub : CubeSub d e) :
    (enlarged chosen box allowed).pull sub = enlarged chosen (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  refine Box.ext_components (left := (enlarged chosen box allowed).pull sub)
    (right := enlarged chosen (box.pull sub) (Cofibrations.original.pull allowed sub)) rfl ?_ rfl ?_
  · apply Extent.ext_holds
    intro f next
    change (onFace face box).holds (sub.thenDo next) ∨ box.extent.holds (sub.thenDo next) ↔
      (onFace face (box.pull sub)).holds next ∨ box.extent.holds (sub.thenDo next)
    exact or_congr (Iff.of_eq (congrArg (fun extent : Extent e => extent.holds next) (onFace_pull face box sub))) Iff.rfl
  · intro f next active new
    rcases active with inner | outer
    · have later := (Iff.of_eq (congrArg (fun extent : Extent e => extent.holds next) (onFace_pull face box sub))).mp inner
      change (joined chosen box allowed).value (sub.thenDo next) (.inl inner) = _
      rw [joined_inner]
      exact (chosen.pull box allowed sub next inner later).trans
        (joined_inner chosen (box.pull sub) (Cofibrations.original.pull allowed sub) next later).symm
    · change (joined chosen box allowed).value (sub.thenDo next) (.inr outer) = _
      rw [joined_outer]
      exact (joined_outer chosen (box.pull sub) (Cofibrations.original.pull allowed sub) next outer).symm

/-- Extend the selected partial composition by adjoining its actual full
    filler as an additional original face to the original box. -/
def realign (old : Kan Cofibrations.original over) : Kan Cofibrations.original over where
  compose box allowed := old.compose (enlarged chosen box allowed) (enlarged_allowed chosen box allowed)
  atUpper box allowed := old.atUpper (enlarged chosen box allowed) (enlarged_allowed chosen box allowed)
  natural box allowed sub :=
    (old.natural (enlarged chosen box allowed) (enlarged_allowed chosen box allowed) sub).trans
      (old.compose_equal (enlarged_pull chosen box allowed sub) _ _)
  full box allowed active :=
    (old.full _ (enlarged_allowed chosen box allowed) (.inr active)).trans
      (congrArg (fun value => family.restrict value (CubeSub.close true)) (joined_outer chosen box allowed _ active))

/-- Composition agrees with the prescribed full regional filler at
    every actual qualified exterior probe. -/
theorem realign_reads (old : Kan Cofibrations.original over) {e : Nat} (sub : CubeSub d e)
    (active : (onFace face box).holds sub) :
    family.restrict ((chosen.realign old).compose box allowed) sub =
      ((chosen.wall box allowed).endpoint true).value sub active :=
  (old.onSide (enlarged chosen box allowed) (enlarged_allowed chosen box allowed) sub (.inl active)).trans
    (congrArg (fun value => family.restrict value (CubeSub.close true)) (joined_inner chosen box allowed sub active))

/-- Boxes that never enter the selected face retain the original
    chosen composition, with precisely the same side values. -/
theorem realign_away (old : Kan Cofibrations.original over)
    (away : ∀ {e} (sub : CubeSub d e), ¬ (onFace face box).holds sub) :
    (chosen.realign old).compose box allowed = old.compose box allowed := by
  apply old.compose_equal
  refine Box.ext_components (left := enlarged chosen box allowed) (right := box) rfl ?_ rfl ?_
  · exact Extent.ext_holds fun sub => ⟨fun active => active.resolve_left (away sub), Or.inr⟩
  · intro e sub active outer
    exact joined_outer chosen box allowed sub outer

end ChosenWall

section Cartesian

variable {region : Presheaf.{v}} {source : Presheaf.{u}} {onRegion : Map source region}
  {includeRegion : Map region context} (read : FamilyMap onRegion over includeRegion) (lift : read.Lift)

/-- The classified face consists of the actual parameter cubes of a monic map. -/
structure Presentation (region : Presheaf.{v}) (includeRegion : Map region context) where
  injective : ∀ {d}, Function.Injective (@includeRegion.apply d)
  names : ∀ {d} (point : context.At d), face.Holds point ↔ ∃ name, includeRegion.apply name = point

variable {read lift} (presented : Presentation (face := face) region includeRegion)
  {localKan : Kan Cofibrations.original onRegion} (filling : Filling localKan)

private abbrev project (d : Nat) (box : Box over d) (active : face.Holds box.parameter) :=
  Classical.choose ((presented.names box.parameter).mp active)

private theorem project_exact {d : Nat} (box : Box over d) (active : face.Holds box.parameter) :
    includeRegion.apply (project presented d box active) = box.parameter :=
  Classical.choose_spec ((presented.names box.parameter).mp active)

private abbrev named {d : Nat} (box : Box over d) (active : face.Holds box.parameter) :=
  lift.liftBox box (project presented d box active) (project_exact presented box active)

private theorem named_image {d : Nat} (box : Box over d) (active : face.Holds box.parameter) :
    read.mapBox (named (lift := lift) presented box active) = box :=
  lift.liftBox_projects box _ _

private theorem named_pull {d e : Nat} (box : Box over d) (sub : CubeSub d e)
    (active : face.Holds box.parameter) (after : face.Holds (box.pull sub).parameter) :
    (named (lift := lift) presented box active).pull sub = named (lift := lift) presented (box.pull sub) after := by
  apply lift.boxes_equal
  · apply presented.injective
    exact (includeRegion.natural (project presented d box active) sub.lift).symm.trans
      ((congrArg (fun point => context.restrict point sub.lift) (project_exact presented box active)).trans
        (project_exact presented (box.pull sub) after).symm)
  · exact (read.mapBox_pull _ sub).symm.trans
      ((congrArg (fun input => input.pull sub) (named_image (lift := lift) presented box active)).trans
        (named_image (lift := lift) presented (box.pull sub) after).symm)

private theorem named_congr {d : Nat} {first next : Box over d} (same : first = next)
    (one : face.Holds first.parameter) (two : face.Holds next.parameter) :
    named (lift := lift) presented first one = named (lift := lift) presented next two := by
  cases same
  rfl

private abbrev liftedFill {d : Nat} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (active : face.Holds box.parameter) :=
  filling.fill (named (lift := lift) presented box active) allowed

private abbrev localReads {d : Nat} (box : Box over d) (allowed : Cofibrations.original.allows box.extent)
    (active : face.Holds box.parameter) :=
  read.value.apply (liftedFill (lift := lift) presented filling box allowed active)

private theorem pullIdentity {d : Nat} (box : Box over d) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change context.restrict box.parameter CubeSub.identity.lift = box.parameter
    rw [cube_lift_identity, context.identity]
  · exact Extent.ext_holds fun sub => by
      change box.extent.holds (CubeSub.identity.thenDo sub) ↔ box.extent.holds sub
      rw [cube_left_identity]
  · exact family.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

/-- Form the regional walls from the full selected fillers on the actual
    Cartesian restriction of the family to the classified parameter face. -/
def fromCartesian : ChosenWall (over := over) (face := face) where
  wall box allowed := {
    value sub active := localReads (lift := lift) presented filling (box.pull sub)
      (Cofibrations.original.pull allowed sub) active
    natural sub next atFirst atNext := by
      change face.Holds (box.pull sub).parameter at atFirst
      have pulled := (box.pull_compose sub next)
      have after : face.Holds ((box.pull sub).pull next).parameter :=
        (congrArg Box.parameter pulled).symm ▸ atNext
      have chosenBox := (named_pull (lift := lift) presented (box.pull sub) next atFirst after).trans
        (named_congr (lift := lift) presented pulled after atNext)
      exact (read.value.natural _ next.lift).trans
        (congrArg read.value.apply ((filling.natural _ _ next).trans (filling.fill_equal chosenBox _ _)))
    congruent same _ _ :=
      congrArg read.value.apply (filling.fill_equal (named_congr (lift := lift) presented
        (box.pull_congruent same) _ _) _ _) }
  overAt box allowed sub active :=
    (read.over _).trans ((congrArg includeRegion.apply (filling.atParameter _ _)).trans
      (project_exact presented (box.pull sub) active))
  lower box _ sub active :=
    (read.value.natural _ (CubeSub.close false)).trans
      ((congrArg read.value.apply (filling.lower _ _)).trans
        (congrArg Box.cap (named_image (lift := lift) presented (box.pull sub) active)))
  overlap box allowed sub active outer := by
    let chosen := named (lift := lift) presented (box.pull sub) active
    have onside : chosen.extent.holds CubeSub.identity := by
      change box.extent.holds (sub.thenDo CubeSub.identity)
      rwa [cube_right_identity]
    have filled := filling.onSide chosen (Cofibrations.original.pull allowed sub) CubeSub.identity onside
    rw [cube_lift_identity, source.identity] at filled
    change read.value.apply (filling.fill chosen _) = _
    have matched := Box.side_value_eq (named_image (lift := lift) presented (box.pull sub) active)
      CubeSub.identity (before := onside) (after := onside)
    change read.value.apply (chosen.side.value CubeSub.identity onside) =
      box.side.value (sub.thenDo CubeSub.identity) onside at matched
    exact (congrArg read.value.apply filled).trans
      (matched.trans (box.side.value_congr (cube_right_identity sub) onside outer))
  pull box _ sub next active after :=
    congrArg read.value.apply (filling.fill_equal
      (named_congr (lift := lift) presented (box.pull_compose sub next).symm active after) _ _)

variable (old : Kan Cofibrations.original over)

/-- The altered original composition restricts to precisely the original
    chosen composition of the admitted face family. -/
theorem cartesian_preserves :
    read.Preserves localKan ((fromCartesian (lift := lift) presented filling).realign old) := by
  intro d box allowed
  let image := read.mapBox box
  let active : face.Holds image.parameter := (presented.names image.parameter).mpr ⟨box.parameter, rfl⟩
  have right : face.Holds (image.pull CubeSub.identity).parameter := by
    rw [pullIdentity image]
    exact active
  have namedEq : named (lift := lift) presented (image.pull CubeSub.identity) right = box := by
    apply lift.boxes_equal
    · apply presented.injective
      exact (project_exact presented _ right).trans
        (congrArg Box.parameter (pullIdentity image))
    · exact (named_image (lift := lift) presented _ right).trans (pullIdentity image)
  have selected := (fromCartesian (lift := lift) presented filling).realign_reads image allowed old CubeSub.identity right
  rw [family.identity] at selected
  exact ((congrArg read.value.apply (filling.upper box allowed)).symm).trans
    ((congrArg (fun value => read.value.apply (source.restrict value (CubeSub.close true)))
      (filling.fill_equal namedEq _ allowed).symm).trans
      ((read.value.natural _ (CubeSub.close true)).symm.trans selected.symm))

end Cartesian

end
end NatCubical.Glue.Sections.RelativeKanRealignment
