import CubicalSignatureBrownMappingPaths
import CubicalPresheafPathKan

namespace NatCubical.Glue.Sections.SignatureNativePointwiseWholePathKan

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_close swap_close_lift swap_lift_lift swap_specialize)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)

set_option allowUnsafeReducibility true in
attribute [local reducible] paths applyPaths
set_option backward.isDefEq.respectTransparency false

universe u

variable {E A : Presheaf.{u}} (over : Map E A) {d : Nat} (box : Box (applyPaths over) d)

private def wall : Wall E (box.extent.pull CubeSub.weaken) where
  value sub active := E.restrict (box.side.value (exteriorMap sub) active) (FibreAxes.specializePath (sub 0))
  natural sub next active after := by
    rw [E.compose, FibreAxes.specializePath_natural, ← E.compose]
    exact congrArg (fun value => E.restrict value (FibreAxes.specializePath ((sub 0).subst next)))
      ((box.side.natural (exteriorMap sub) next active (box.extent.stable active next)).trans
        (box.side.value_congr (cube_compose CubeSub.weaken sub next) (box.extent.stable active next) after))
  congruent same active after := by
    rename_i _ first next
    exact (E.congruent _ (FibreAxes.specializePath_congruent (same 0))).trans
      (congrArg (fun value => E.restrict value (FibreAxes.specializePath (next 0)))
        (box.side.congruent (same.before CubeSub.weaken) active after))

private theorem side_base {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    over.apply ((wall over box).value sub active) = A.restrict (A.restrict box.parameter (swapFresh d)) sub.lift := by
  change over.apply (E.restrict (box.side.value (exteriorMap sub) active) (FibreAxes.specializePath (sub 0))) = _
  rw [← over.natural]
  change A.restrict ((applyPaths over).apply (box.side.value (exteriorMap sub) active)) (FibreAxes.specializePath (sub 0)) = _
  rw [box.sideAt (exteriorMap sub) active]
  change A.restrict (A.restrict box.parameter (exteriorMap sub).lift.lift) (FibreAxes.specializePath (sub 0)) = _
  rw [A.compose, A.compose, swap_specialize]

private theorem side_lower {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    E.restrict ((wall over box).value sub active) (CubeSub.close false) = E.restrict box.cap sub := by
  change E.restrict (E.restrict (box.side.value (exteriorMap sub) active)
    (FibreAxes.specializePath (sub 0))) (CubeSub.close false) = _
  rw [E.compose, FibreAxes.specializePath_close, ← E.compose]
  change E.restrict ((paths E).restrict (box.side.value (exteriorMap sub) active) (CubeSub.close false))
    (FibreAxes.specialize (sub 0)) = _
  refine (congrArg (fun value => E.restrict value (FibreAxes.specialize (sub 0))) (box.lower (exteriorMap sub) active)).trans ?_
  exact (E.compose box.cap (exteriorMap sub).lift (FibreAxes.specialize (sub 0))).trans
    (congrArg (E.restrict box.cap) (FibreAxes.lift_specialize_exterior sub))

/-- Move the entire clock of the original path into an exterior
    dimension of the original chosen composition problem. -/
def shift : Box over (d+1) where
  parameter := A.restrict box.parameter (swapFresh d)
  extent := box.extent.pull CubeSub.weaken
  cap := box.cap
  side := wall over box
  capAt := box.capAt.trans ((A.compose box.parameter (swapFresh d) (CubeSub.close false)).trans
    (congrArg (A.restrict box.parameter) (swap_close d false))).symm
  sideAt := side_base over box
  lower := side_lower over box

private theorem shift_pull {e : Nat} (sub : CubeSub d e) :
    (shift over box).pull sub.lift = shift over (box.pull sub) := by
  apply Box.ext_components
  · change A.restrict (A.restrict box.parameter (swapFresh d)) sub.lift.lift =
      A.restrict (A.restrict box.parameter sub.lift.lift) (swapFresh e)
    rw [A.compose, A.compose, swap_lift_lift]
  · exact Extent.ext_holds fun _ => Iff.of_eq (congrArg (fun value => box.extent.holds value) (exteriorMap_lift sub _))
  · rfl
  · intro _ next before after
    exact congrArg (fun value => E.restrict value (FibreAxes.specializePath (next 0)))
      (box.side.value_congr (exteriorMap_lift sub next) before after)

private theorem full_wall (active : box.extent.holds CubeSub.identity) :
    E.restrict ((wall over box).value CubeSub.identity
      (by change box.extent.holds (CubeSub.weaken.thenDo CubeSub.identity)
          rw [cube_right_identity]
          exact box.extent.stable active CubeSub.weaken)) (CubeSub.close true) =
    (paths E).restrict (box.side.value CubeSub.identity active) (CubeSub.close true) := by
  have checked : box.extent.holds ((CubeSub.identity : CubeSub d d).thenDo CubeSub.weaken) :=
    box.extent.stable active CubeSub.weaken
  have values : (paths E).restrict (box.side.value CubeSub.identity active) CubeSub.weaken.lift =
      box.side.value (exteriorMap (CubeSub.identity : CubeSub (d+1) (d+1))) (by
        unfold exteriorMap
        rw [cube_right_identity]
        exact box.extent.stable active CubeSub.weaken) :=
    (box.side.natural CubeSub.identity CubeSub.weaken active checked).trans
      (box.side.value_congr (by unfold exteriorMap; rw [cube_left_identity, cube_right_identity]) _ _)
  have axes := swap_specialize (CubeSub.identity : CubeSub (d+1) (d+1))
  rw [cube_lift_identity, cube_right_identity] at axes
  change E.restrict (E.restrict (box.side.value _ _) (FibreAxes.specializePath ((CubeSub.identity : CubeSub (d+1) (d+1)) 0)))
    (CubeSub.close true) = _
  rw [← values]
  change E.restrict (E.restrict (E.restrict (box.side.value CubeSub.identity active)
      (exteriorMap (CubeSub.identity : CubeSub (d+1) (d+1))).lift.lift)
      (FibreAxes.specializePath ((CubeSub.identity : CubeSub (d+1) (d+1)) 0))) (CubeSub.close true) = _
  rw [E.compose, E.compose, ← cube_compose, ← axes, swap_close]

/-- Pointwise chosen Kan composition on the whole path family,
    allowing its full base path to vary. -/
def chosen (kan : Kan Cofibrations.original over) : Kan Cofibrations.original (applyPaths over) where
  compose box ok := kan.compose (shift over box) (Cofibrations.original.pull ok CubeSub.weaken)
  atUpper box ok := (kan.atUpper (shift over box) _).trans
    ((A.compose box.parameter (swapFresh _) (CubeSub.close true)).trans
      (congrArg (A.restrict box.parameter) (swap_close _ true)))
  natural box ok sub := (kan.natural (shift over box) _ sub.lift).trans (kan.compose_equal (shift_pull over box sub) _ _)
  full box ok active := (kan.full (shift over box) _ (by
    change box.extent.holds (CubeSub.weaken.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact box.extent.stable active CubeSub.weaken)).trans (full_wall over box active)

def evaluate (side : Bool) : FamilyMap (applyPaths over) over (endpoint A side) :=
  ⟨endpoint E side, fun point => (over.natural point (CubeSub.close side)).symm⟩

private theorem shift_close (side : Bool) : (shift over box).pull (CubeSub.close side) = (evaluate over side).mapBox box := by
  apply Box.ext_components
  · change A.restrict (A.restrict box.parameter (swapFresh d)) (CubeSub.close side).lift = A.restrict box.parameter (CubeSub.close side)
    rw [A.compose, swap_close_lift]
  · exact Extent.ext_holds fun sub => Iff.of_eq (congrArg (fun move => box.extent.holds move) (exteriorMap_close side sub))
  · rfl
  · intro e sub outer inner
    have axes : FibreAxes.specializePath (((CubeSub.close side).thenDo sub) 0) = (CubeSub.close side : CubeSub ((e+1)+1) (e+1)) := by
      cases side <;> rfl
    change E.restrict (box.side.value (exteriorMap ((CubeSub.close side).thenDo sub)) outer)
      (FibreAxes.specializePath (((CubeSub.close side).thenDo sub) 0)) = _
    rw [axes]
    exact congrArg (fun point => E.restrict point (CubeSub.close side)) (box.side.value_congr (exteriorMap_close side sub) outer inner)

theorem evaluate_preserves (kan : Kan Cofibrations.original over) (side : Bool) :
    (evaluate over side).Preserves (chosen over kan) kan := fun box ok =>
  (kan.natural (shift over box) (Cofibrations.original.pull ok CubeSub.weaken) (CubeSub.close side)).trans
    (kan.compose_equal (shift_close over box side) _ ok)

def constantFamily : FamilyMap over (applyPaths over) (constant A) :=
  ⟨constant E, fun point => (over.natural point CubeSub.weaken).symm⟩

private theorem shift_constant (box0 : Box over d) : shift over ((constantFamily over).mapBox box0) = box0.pull CubeSub.weaken := by
  apply Box.ext_components
  · change A.restrict (A.restrict box0.parameter CubeSub.weaken) (swapFresh d) = _
    rw [A.compose]
    rfl
  · rfl
  · rfl
  · intro _ sub active _
    change E.restrict (E.restrict (box0.side.value (exteriorMap sub) active) CubeSub.weaken) (FibreAxes.specializePath (sub 0)) = _
    rw [E.compose, FibreAxes.weaken_specializePath, E.identity]
    rfl

theorem constant_preserves (kan : Kan Cofibrations.original over) : (constantFamily over).Preserves kan (chosen over kan) :=
  fun box ok => (kan.natural box ok CubeSub.weaken).trans (kan.compose_equal (shift_constant over box).symm _ _)

section Maps

variable {F B : Presheaf.{u}} {next : Map F B} {base : Map A B} (move : FamilyMap over next base)

def mapFamily : FamilyMap (applyPaths over) (applyPaths next) (applyPaths base) :=
  ⟨applyPaths move.value, move.over⟩

private theorem shift_map : move.mapBox (shift over box) = shift next ((mapFamily over move).mapBox box) := by
  apply Box.ext_components
  · exact (base.natural box.parameter (swapFresh d)).symm
  · rfl
  · rfl
  · intro _ sub active _
    exact (move.value.natural (box.side.value (exteriorMap sub) active) (FibreAxes.specializePath (sub 0))).symm

theorem map_preserves {kan : Kan Cofibrations.original over} {nextKan : Kan Cofibrations.original next}
    (keeps : move.Preserves kan nextKan) : (mapFamily over move).Preserves (chosen over kan) (chosen next nextKan) :=
  fun box ok => (keeps (shift over box) (Cofibrations.original.pull ok CubeSub.weaken)).trans
    (nextKan.compose_equal (shift_map over box move) _ _)

end Maps

end NatCubical.Glue.Sections.SignatureNativePointwiseWholePathKan
