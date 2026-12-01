import CubicalRussellDecoding
import CubicalRussellSystems

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

def substituteNewest (position : Dimension d) : CubeSub (d+1) d :=
  Fin.cases position (fun index => .literal index true)

theorem substituteNewest_restrict (position : Dimension d) (sub : CubeSub d e) :
    (substituteNewest position).thenDo sub = sub.lift.thenDo (substituteNewest (position.subst sub)) := by
  funext name
  refine Fin.cases rfl (fun index => ?_) name
  change sub index = ((sub index).subst CubeSub.weaken).subst (substituteNewest (position.subst sub))
  rw [Dimension.subst_compose]
  exact (sub index).subst_identity.symm

theorem substituteNewest_equiv {first next : Dimension d}
    (same : ∀ valuation, first.erase.eval valuation = next.erase.eval valuation) :
    CubeEquivalent (substituteNewest first) (substituteNewest next) := by
  intro name
  exact Fin.cases same (fun _ _ => rfl) name

theorem substituteNewest_lift_weaken (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (substituteNewest (.literal 0 true)) = CubeSub.identity := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

namespace Extent

variable (extent : Extent d)

abbrev cylinder := extent.pull (CubeSub.weaken : CubeSub d (d+1))

def endMap (upper : Bool) : Map extent.asFace.context extent.cylinder.asFace.context where
  apply := fun {e} parameter => ⟨(cubeMap (CubeSub.close upper)).apply parameter.val, by
    rcases parameter with ⟨parameter, active⟩
    induction parameter using Quot.ind with
    | mk sub =>
      change extent.holds (exteriorMap ((CubeSub.close upper).thenDo sub))
      rw [exteriorMap_close]
      exact active⟩
  natural parameter sub := Subtype.ext ((cubeMap (CubeSub.close upper)).natural parameter.val sub)

private def liftName (parameter : (representable d).At e) : (representable (d+1)).At (e+1) :=
  Quot.lift (fun sub => Quot.mk _ sub.lift) (fun _ _ equivalent => Quot.sound equivalent.lift) parameter

def lineAt (parameter : extent.asFace.context.At e) : extent.cylinder.asFace.context.At (e+1) :=
  ⟨liftName parameter.val, by
    rcases parameter with ⟨parameter, active⟩
    induction parameter using Quot.ind with
    | mk sub =>
      change extent.holds (CubeSub.weaken.thenDo sub.lift)
      rw [weaken_lift]
      exact extent.stable active CubeSub.weaken⟩

theorem lineAt_restrict (parameter : extent.asFace.context.At e) (sub : CubeSub e f) :
    extent.cylinder.asFace.context.restrict (extent.lineAt parameter) sub.lift =
      extent.lineAt (extent.asFace.context.restrict parameter sub) := by
  rcases parameter with ⟨parameter, active⟩
  induction parameter using Quot.ind with
  | mk name =>
    apply Subtype.ext
    exact congrArg (Quot.mk _) (CubeSub.lift_compose name sub)

theorem lineAt_end (parameter : extent.asFace.context.At e) (upper : Bool) :
    extent.cylinder.asFace.context.restrict (extent.lineAt parameter) (CubeSub.close upper) =
      (extent.endMap upper).apply parameter := by
  rcases parameter with ⟨parameter, active⟩
  induction parameter using Quot.ind with
  | mk name =>
    apply Subtype.ext
    exact congrArg (Quot.mk _) (CubeSub.lift_close name upper)

end Extent

namespace Wall

variable {family : Presheaf.{u}} {extent : Extent d} (wall : Wall family extent)

/-- A uniform open wall gives actual values at arbitrary substitutions
    for the free composition dimension, including connections. -/
def lineSection : Partial family extent.cylinder where
  value sub active := family.restrict (wall.value (exteriorMap sub) active) (substituteNewest (sub 0))
  natural sub next active after := by
    rw [family.compose, substituteNewest_restrict, ← family.compose]
    have same := cube_compose (CubeSub.weaken : CubeSub d (d+1)) sub next
    have afterHere := extent.stable active next
    exact congrArg (fun value => family.restrict value (substituteNewest ((sub 0).subst next)))
      ((wall.natural (exteriorMap sub) next active afterHere).trans (wall.value_congr same afterHere after))
  congruent := by
    intro e first next same active after
    exact (family.congruent _ (substituteNewest_equiv (same 0))).trans
      (congrArg (fun value => family.restrict value (substituteNewest (next 0)))
        (wall.congruent (same.before CubeSub.weaken) active after))

variable (truth : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub))

def lineMap : Map extent.cylinder.asFace.context family :=
  wall.lineSection.asMap (fun sub => truth (exteriorMap sub))

theorem lineMap_mk (sub : CubeSub (d+1) e) (active : extent.cylinder.holds sub) :
    (wall.lineMap truth).apply ⟨Quot.mk _ sub, active⟩ =
      family.restrict (wall.value (exteriorMap sub) active) (substituteNewest (sub 0)) :=
  wall.lineSection.asMap_mk (fun next => truth (exteriorMap next)) sub active

theorem lineMap_line (sub : CubeSub d e) (active : extent.holds sub) :
    (wall.lineMap truth).apply (extent.lineAt ⟨Quot.mk _ sub, active⟩) = wall.value sub active := by
  have visible : extent.holds (exteriorMap sub.lift) := by
    change extent.holds (CubeSub.weaken.thenDo sub.lift)
    rw [weaken_lift]
    exact extent.stable active CubeSub.weaken
  refine (wall.lineMap_mk truth sub.lift visible).trans ?_
  have exactWall := (wall.value_congr (weaken_lift sub) visible (extent.stable active CubeSub.weaken)).trans
    (wall.natural sub CubeSub.weaken active (extent.stable active CubeSub.weaken)).symm
  rw [exactWall, family.compose]
  change family.restrict (wall.value sub active)
    (CubeSub.weaken.lift.thenDo (substituteNewest (.literal 0 true))) = _
  rw [substituteNewest_lift_weaken]
  exact family.identity _

theorem lineMap_end (sub : CubeSub d e) (active : extent.holds sub) (upper : Bool) :
    (wall.lineMap truth).apply ((extent.endMap upper).apply ⟨Quot.mk _ sub, active⟩) =
      (wall.endpoint upper).value sub active := by
  have onEnd := (extent.lineAt_end ⟨Quot.mk _ sub, active⟩ upper).symm
  exact (congrArg (wall.lineMap truth).apply onEnd).trans
    (((wall.lineMap truth).natural (extent.lineAt ⟨Quot.mk _ sub, active⟩) (CubeSub.close upper)).symm.trans
      (congrArg (fun value => family.restrict value (CubeSub.close upper)) (wall.lineMap_line truth sub active)))

end Wall

namespace Russell

/-- The side of a universe box is a genuine fibrant line over the
    cylinder on its exterior face. It decodes using the chosen laws. -/
def lineOfWall {extent : Extent d} (wall : Wall russellUniverse.{u} extent)
    (truth : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub)) :
    Fibrant.{0,u} extent.cylinder.asFace.context :=
  decodeFibrant (wall.lineMap truth)

end Russell

end NatCubical.Glue.Sections
