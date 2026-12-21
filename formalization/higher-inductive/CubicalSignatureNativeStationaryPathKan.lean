import CubicalSignatureNativeCheckedLoopHomotopy
import CubicalPresheafPathKan

namespace NatCubical.Glue.Sections.SignatureNativeStationaryPathKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedLoopHomotopy (stationary constantFamily constantFamily_trajectory evaluateFamily evaluateFamily_trajectory)
open SignatureNativeLinePathSpans (displayed trajectory name trajectory_name)
open SquareAxes (swapFresh swap_close swap_specialize)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

variable {K : Context.{u}} (family : Fibrant.{u+1,u} K)

private abbrev old := (family : SignatureNativeUniverseRoofs.Model K)
abbrev displayedPath := displayed stationary (old family)
private abbrev trace := trajectory stationary (old family)
private abbrev Total := family.family.total
private abbrev project := family.family.projection

variable {d : Nat} (box : Box (displayedPath family).projection d)

private def wall : Wall (Total family) (box.extent.pull CubeSub.weaken) where
  value sub active := (Total family).restrict ((trace family).apply (box.side.value (exteriorMap sub) active))
    (FibreAxes.specializePath (sub 0))
  natural sub next active after := by
    have moved : (exteriorMap sub).thenDo next = exteriorMap (sub.thenDo next) :=
      cube_compose CubeSub.weaken sub next
    have values := (box.side.natural (exteriorMap sub) next active (box.extent.stable active next)).trans
      (box.side.value_congr moved (box.extent.stable active next) after)
    change (Total family).restrict ((Total family).restrict ((trace family).apply
        (box.side.value (exteriorMap sub) active)) (FibreAxes.specializePath (sub 0))) next.lift =
      (Total family).restrict ((trace family).apply
        (box.side.value (exteriorMap (sub.thenDo next)) after)) (FibreAxes.specializePath ((sub 0).subst next))
    rw [(Total family).compose, FibreAxes.specializePath_natural, ← (Total family).compose]
    exact congrArg (fun value => (Total family).restrict value (FibreAxes.specializePath ((sub 0).subst next)))
      (((trace family).natural _ next.lift).trans (congrArg (trace family).apply values))
  congruent same active after := by
    rename_i e before next
    exact ((Total family).congruent _ (FibreAxes.specializePath_congruent (same 0))).trans
      (congrArg (fun value => (Total family).restrict ((trace family).apply value) (FibreAxes.specializePath (next 0)))
        (box.side.congruent (same.before CubeSub.weaken) active after))

private theorem side_base {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (project family).apply ((wall family box).value sub active) =
      K.restrict (K.restrict box.parameter (CubeSub.weaken : CubeSub d (d+1)).lift) sub.lift := by
  change (project family).apply ((Total family).restrict ((trace family).apply (box.side.value (exteriorMap sub) active))
    (FibreAxes.specializePath (sub 0))) = _
  rw [← (project family).natural]
  change K.restrict (K.restrict ((box.side.value (exteriorMap sub) active).1) CubeSub.weaken)
    (FibreAxes.specializePath (sub 0)) = _
  rw [K.compose, FibreAxes.weaken_specializePath, K.identity]
  rw [K.compose, CubeSub.lift_compose]
  exact box.sideAt (exteriorMap sub) active

private theorem side_lower {e : Nat} (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (Total family).restrict ((wall family box).value sub active) (CubeSub.close false) =
      (Total family).restrict ((trace family).apply box.cap) sub := by
  change (Total family).restrict ((Total family).restrict ((trace family).apply (box.side.value (exteriorMap sub) active))
    (FibreAxes.specializePath (sub 0))) (CubeSub.close false) = _
  rw [(Total family).compose, FibreAxes.specializePath_close, ← (Total family).compose]
  refine (congrArg (fun value => (Total family).restrict value (FibreAxes.specialize (sub 0)))
    (((trace family).natural _ (CubeSub.close false)).trans (congrArg (trace family).apply (box.lower (exteriorMap sub) active)))).trans ?_
  rw [← (trace family).natural]
  change (Total family).restrict ((Total family).restrict ((trace family).apply box.cap) (exteriorMap sub).lift)
    (FibreAxes.specialize (sub 0)) = _
  rw [(Total family).compose, FibreAxes.lift_specialize_exterior]

/-- Move the path coordinate into the exterior of an ambient Kan
    request without adding any conditions at its two ends. -/
abbrev exteriorBox : Box (project family) (d+1) where
  parameter := K.restrict box.parameter (CubeSub.weaken : CubeSub d (d+1)).lift
  extent := box.extent.pull CubeSub.weaken
  cap := (trace family).apply box.cap
  side := wall family box
  capAt := (congrArg (fun value => K.restrict value CubeSub.weaken) box.capAt).trans
    (Box.end_restrict box.parameter CubeSub.weaken false)
  sideAt := side_base family box
  lower := side_lower family box

private theorem exterior_pull {e : Nat} (sub : CubeSub d e) :
    (exteriorBox family box).pull sub.lift = exteriorBox family (box.pull sub) := by
  apply Box.ext_components
  · change K.restrict (K.restrict box.parameter (CubeSub.weaken : CubeSub d (d+1)).lift) sub.lift.lift =
          K.restrict (K.restrict box.parameter sub.lift) (CubeSub.weaken : CubeSub e (e+1)).lift
    rw [K.compose, K.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]
  · exact Extent.ext_holds fun _ => Iff.of_eq (congrArg (fun value => box.extent.holds value) (exteriorMap_lift sub _))
  · exact (trace family).natural box.cap sub
  · intro f next before after
    exact congrArg (fun value => (Total family).restrict ((trace family).apply value) (FibreAxes.specializePath (next 0)))
      (box.side.value_congr (exteriorMap_lift sub next) before after)

private theorem upper_over (allowed : Cofibrations.original.allows box.extent) :
    (project family).apply (family.kan.compose (exteriorBox family box) (Cofibrations.original.pull allowed CubeSub.weaken)) =
      K.restrict box.upper CubeSub.weaken :=
  (family.kan.atUpper (exteriorBox family box) _).trans (Box.end_restrict box.parameter CubeSub.weaken true).symm

private theorem full_trajectory (active : box.extent.holds CubeSub.identity) :
    (Total family).restrict ((wall family box).value CubeSub.identity
      (by change box.extent.holds (CubeSub.weaken.thenDo CubeSub.identity)
          rw [cube_right_identity]
          exact box.extent.stable active CubeSub.weaken)) (CubeSub.close true) =
    (trace family).apply ((displayedPath family).total.restrict (box.side.value CubeSub.identity active) (CubeSub.close true)) := by
  have checked : box.extent.holds ((CubeSub.identity : CubeSub d d).thenDo CubeSub.weaken) :=
    box.extent.stable active CubeSub.weaken
  have values :
      (displayedPath family).total.restrict (box.side.value CubeSub.identity active) CubeSub.weaken.lift =
        box.side.value (exteriorMap (CubeSub.identity : CubeSub (d+1) (d+1))) (by
          unfold exteriorMap
          rw [cube_right_identity]
          exact box.extent.stable active CubeSub.weaken) :=
    (box.side.natural CubeSub.identity CubeSub.weaken active checked).trans
      (box.side.value_congr (by unfold exteriorMap; rw [cube_left_identity, cube_right_identity]) _ _)
  have axes := swap_specialize (CubeSub.identity : CubeSub (d+1) (d+1))
  rw [cube_lift_identity, cube_right_identity] at axes
  change (Total family).restrict ((Total family).restrict ((trace family).apply (box.side.value _ _))
    (FibreAxes.specializePath ((CubeSub.identity : CubeSub (d+1) (d+1)) 0))) (CubeSub.close true) = _
  rw [← values, ← (trace family).natural]
  change (Total family).restrict ((Total family).restrict ((Total family).restrict
    ((trace family).apply (box.side.value CubeSub.identity active)) (exteriorMap (CubeSub.identity : CubeSub (d+1) (d+1))).lift.lift)
    (FibreAxes.specializePath ((CubeSub.identity : CubeSub (d+1) (d+1)) 0))) (CubeSub.close true) = _
  rw [(Total family).compose, (Total family).compose, ← cube_compose, ← axes, swap_close]
  exact (trace family).natural _ (CubeSub.close true)

/-- Every chosen composition is pointwise in the stationary path
    coordinate. Equations at either end use the original Kan choices. -/
def chosen : Kan Cofibrations.original (displayedPath family).projection where
  compose box allowed :=
    name stationary (old family) box.upper
      (family.kan.compose (exteriorBox family box) (Cofibrations.original.pull allowed CubeSub.weaken)) (upper_over family box allowed)
  atUpper _ _ := rfl
  natural box allowed sub := by
    apply SignatureNativeLinePathSpans.ext stationary (old family)
    · exact Box.end_restrict box.parameter sub true
    rw [← (trace family).natural, trajectory_name, trajectory_name]
    exact (family.kan.natural (exteriorBox family box) _ sub.lift).trans
      (family.kan.compose_equal (exterior_pull family box sub) _ _)
  full box allowed active := by
    apply SignatureNativeLinePathSpans.ext stationary (old family)
    · have base := box.sideAt CubeSub.identity active
      rw [cube_lift_identity, K.identity] at base
      exact (congrArg (fun value => K.restrict value (CubeSub.close true)) base).symm
    rw [trajectory_name]
    have inside : (exteriorBox family box).extent.holds CubeSub.identity := by
      change box.extent.holds (CubeSub.weaken.thenDo CubeSub.identity)
      rw [cube_right_identity]
      exact box.extent.stable active CubeSub.weaken
    exact (family.kan.full (exteriorBox family box) _ inside).trans (full_trajectory family box active)

abbrev pointwise : Fibrant.{u+1,u} K := ⟨displayedPath family, chosen family⟩

private theorem exterior_close (side : Bool) :
    (exteriorBox family box).pull (CubeSub.close side) = (evaluateFamily family side).mapBox box := by
  apply Box.ext_components
  · change K.restrict (K.restrict box.parameter (CubeSub.weaken : CubeSub d (d+1)).lift) (CubeSub.close side).lift = box.parameter
    rw [K.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, K.identity]
  · apply Extent.ext_holds
    intro e sub
    change box.extent.holds (exteriorMap ((CubeSub.close side).thenDo sub)) ↔ box.extent.holds sub
    rw [exteriorMap_close]
  · exact (congrArg (fun map => map.apply box.cap) (evaluateFamily_trajectory family side)).symm
  · intro e sub outer inner
    change (Total family).restrict ((trace family).apply
      (box.side.value (exteriorMap ((CubeSub.close side).thenDo sub)) outer))
      (FibreAxes.specializePath (((CubeSub.close side).thenDo sub) 0)) =
        (evaluateFamily family side).value.apply (box.side.value sub inner)
    have coordinate : FibreAxes.specializePath (((CubeSub.close side).thenDo sub) 0) = (CubeSub.close side : CubeSub ((e+1)+1) (e+1)) := by
      cases side <;> rfl
    rw [coordinate]
    exact (congrArg (fun value => (endpoint (Total family) side).apply ((trace family).apply value))
      (box.side.value_congr (exteriorMap_close side sub) outer inner)).trans
        (congrArg (fun map => map.apply (box.side.value sub inner)) (evaluateFamily_trajectory family side)).symm

/-- Either signed evaluation preserves the original chosen Kan
    operation exactly. -/
theorem evaluate_preserves (side : Bool) : (evaluateFamily family side).Preserves (chosen family) family.kan := by
  intro d box allowed
  have reads := congrArg (fun map => map.apply ((chosen family).compose box allowed)) (evaluateFamily_trajectory family side)
  refine reads.trans ?_
  change (Total family).restrict ((trace family).apply (name stationary (old family) box.upper
    (family.kan.compose (exteriorBox family box) (Cofibrations.original.pull allowed CubeSub.weaken))
    (upper_over family box allowed))) (CubeSub.close side) = _
  rw [trajectory_name]
  exact (family.kan.natural (exteriorBox family box) _ (CubeSub.close side)).trans
    (family.kan.compose_equal (exterior_close family box side) _ _)

private theorem exterior_constant (input : Box (project family) d) :
    exteriorBox family ((constantFamily family).mapBox input) = input.pull CubeSub.weaken := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact congrArg (fun map => map.apply input.cap) (constantFamily_trajectory family)
  · intro e sub active after
    change (Total family).restrict ((trace family).apply
      ((constantFamily family).value.apply (input.side.value (exteriorMap sub) active)))
      (FibreAxes.specializePath (sub 0)) = input.side.value (exteriorMap sub) after
    refine (congrArg (fun value => (Total family).restrict value (FibreAxes.specializePath (sub 0)))
      (congrArg (fun map => map.apply (input.side.value (exteriorMap sub) active)) (constantFamily_trajectory family))).trans ?_
    change (Total family).restrict ((Total family).restrict (input.side.value (exteriorMap sub) active) CubeSub.weaken)
      (FibreAxes.specializePath (sub 0)) = _
    rw [(Total family).compose, FibreAxes.weaken_specializePath, (Total family).identity]

/-- Naming the constant path also preserves chosen Kan, by weakening
    the ordinary composition cube in the extra path coordinate. -/
theorem constant_preserves : (constantFamily family).Preserves family.kan (chosen family) := by
  intro d box allowed
  apply SignatureNativeLinePathSpans.ext stationary (old family)
  · exact (family.kan.atUpper box allowed).trans ((constantFamily family).mapBox_upper box)
  · refine (congrArg (fun map => map.apply (family.kan.compose box allowed)) (constantFamily_trajectory family)).trans ?_
    change (Total family).restrict (family.kan.compose box allowed) CubeSub.weaken =
      (trace family).apply (name stationary (old family) ((constantFamily family).mapBox box).upper
        (family.kan.compose (exteriorBox family ((constantFamily family).mapBox box)) (Cofibrations.original.pull allowed CubeSub.weaken))
        (upper_over family ((constantFamily family).mapBox box) allowed))
    rw [trajectory_name]
    exact (family.kan.natural box allowed CubeSub.weaken).trans (family.kan.compose_equal (exterior_constant family box).symm _ _)

end
end NatCubical.Glue.Sections.SignatureNativeStationaryPathKan
