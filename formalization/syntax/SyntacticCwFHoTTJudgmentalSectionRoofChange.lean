import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange
import CubicalSignatureAdaptiveRoofRowImage

namespace SyntacticCwF.HoTTComprehension.Judgmental.SectionRoofChange

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (SectionRoof sections)

universe u v

section General

variable {D : SortCategory.{u,v}} {B S X : D.Obj}
  {W : ∀ {A C : D.Obj}, D.Hom A C → Prop}
  (system : HypercoverSystem (D := D) W) {change : D.Hom S B} {over : D.Hom X B}
  (target : Pullback (D := D) change over)

private abbrev Old := sections (D := D) W (over := over)
private abbrev New := sections (D := D) W (over := target.left)

local infixr:70 " ≫ " => D.thenDo

private theorem through {A C E F : D.Obj} (a : D.Hom A C) {b : D.Hom C E} {c : D.Hom E F}
    {d : D.Hom C F} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (D.assoc a b c).trans (congrArg (D.thenDo a) reads)

private theorem fromPrefix {A C E F : D.Obj} {a : D.Hom A C} {b : D.Hom C E} (c : D.Hom E F)
    {d : D.Hom A E} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (D.assoc a b c).symm.trans (congrArg (fun k => k ≫ c) reads)

private theorem pulled_ext {A C K R : D.Obj} {a : D.Hom A K} {b : D.Hom C K}
    (p : Pullback (D := D) a b) {f g : D.Hom R p.apex}
    (left : f ≫ p.left = g ≫ p.left) (right : f ≫ p.right = g ≫ p.right) : f = g := by
  have fits : (g ≫ p.left) ≫ a = (g ≫ p.right) ≫ b :=
    (through g p.square).trans (D.assoc g p.right b).symm
  exact (p.unique _ _ fits f left right).trans (p.unique _ _ fits g rfl rfl).symm

/-- The selected pullback of the original marked denominator. -/
def pullApex (roof : (Old (W := W) (over := over)).Obj) : Pullback (D := D) change roof.val.left :=
  (system.baseChange change roof.val.left roof.val.cover).val

private theorem pull_fits (roof : (Old (W := W) (over := over)).Obj) :
    (pullApex (change := change) system roof).left ≫ change = ((pullApex (change := change) system roof).right ≫ roof.val.right) ≫ over :=
  (pullApex (change := change) system roof).square.trans (through (pullApex (change := change) system roof).right roof.property).symm

/-- Pull back the original marked apex and take the right leg given
    by the chosen pullback of the original target. -/
def pullRoof (roof : (Old (W := W) (over := over)).Obj) : (New (W := W) target).Obj :=
  let p := pullApex (change := change) system roof
  ⟨⟨p.apex, p.left, target.lift p.left (p.right ≫ roof.val.right) (pull_fits (change := change) system roof),
    (system.baseChange change roof.val.left roof.val.cover).property⟩,
    target.lift_left p.left (p.right ≫ roof.val.right) (pull_fits (change := change) system roof)⟩

theorem pullRoof_left (roof : (Old (W := W) (over := over)).Obj) :
    (pullRoof system target roof).val.left = (pullApex (change := change) system roof).left := rfl

theorem pullRoof_right (roof : (Old (W := W) (over := over)).Obj) :
    (pullRoof system target roof).val.right ≫ target.right = (pullApex (change := change) system roof).right ≫ roof.val.right :=
  target.lift_right _ _ (pull_fits (change := change) system roof)

private theorem lift_fits {first next : (Old (W := W) (over := over)).Obj}
    (move : (Old (W := W) (over := over)).Hom first next) :
    (pullApex (change := change) system first).left ≫ change =
      ((pullApex (change := change) system first).right ≫ move.value) ≫ next.val.left :=
  (pullApex (change := change) system first).square.trans (through (pullApex (change := change) system first).right move.left).symm

private def liftMove {first next : (Old (W := W) (over := over)).Obj}
    (move : (Old (W := W) (over := over)).Hom first next) :
    D.Hom (pullApex (change := change) system first).apex (pullApex (change := change) system next).apex :=
  (pullApex (change := change) system next).lift (pullApex (change := change) system first).left
    ((pullApex (change := change) system first).right ≫ move.value) (lift_fits (change := change) system move)

private theorem liftMove_left {first next : (Old (W := W) (over := over)).Obj}
    (move : (Old (W := W) (over := over)).Hom first next) :
    liftMove (change := change) system move ≫ (pullApex (change := change) system next).left = (pullApex (change := change) system first).left :=
  (pullApex (change := change) system next).lift_left _ _ (lift_fits (change := change) system move)

private theorem liftMove_right {first next : (Old (W := W) (over := over)).Obj}
    (move : (Old (W := W) (over := over)).Hom first next) :
    liftMove (change := change) system move ≫ (pullApex (change := change) system next).right = (pullApex (change := change) system first).right ≫ move.value :=
  (pullApex (change := change) system next).lift_right _ _ (lift_fits (change := change) system move)

def pullMove {first next : (Old (W := W) (over := over)).Obj}
    (move : (Old (W := W) (over := over)).Hom first next) :
    (New (W := W) target).Hom (pullRoof system target first) (pullRoof system target next) := by
  refine ⟨liftMove (change := change) system move, liftMove_left (change := change) system move, ?_⟩
  apply pulled_ext target
  · exact (through (liftMove (change := change) system move) (pullRoof system target next).property).trans
      ((liftMove_left (change := change) system move).trans (pullRoof system target first).property.symm)
  · exact (through (liftMove (change := change) system move) (pullRoof_right system target next)).trans
      ((fromPrefix next.val.right (liftMove_right (change := change) system move)).trans
        ((through (pullApex (change := change) system first).right move.right).trans (pullRoof_right system target first).symm))

/-- Reindex the original strict section roofs, including every strict
    commuting refinement. -/
def pull : Functor (Old (W := W) (over := over)) (New (W := W) target) where
  obj := pullRoof system target
  map := pullMove system target
  map_id roof := by
    apply Cocycle.Refinement.ext W
    apply pulled_ext (pullApex (change := change) system roof)
    · exact (liftMove_left (change := change) system _).trans (D.id_then _).symm
    · exact (liftMove_right (change := change) system _).trans ((D.then_id _).trans (D.id_then _).symm)
  map_comp first next := by
    apply Cocycle.Refinement.ext W
    apply pulled_ext (pullApex (change := change) system _)
    · exact (liftMove_left (change := change) system _).trans
        ((through (liftMove (change := change) system first) (liftMove_left (change := change) system next)).trans (liftMove_left (change := change) system first)).symm
    · exact (liftMove_right (change := change) system _).trans
        ((through (liftMove (change := change) system first) (liftMove_right (change := change) system next)).trans
          ((fromPrefix next.value (liftMove_right (change := change) system first)).trans
            (D.assoc (pullApex (change := change) system _).right first.value next.value))).symm

/-- Forget the new base by postcomposing both original roof legs.
    The new denominator is marked by closure under composition. -/
def pushRoof (marked : W change) (roof : (New (W := W) target).Obj) : (Old (W := W) (over := over)).Obj :=
  ⟨⟨roof.val.apex, roof.val.left ≫ change, roof.val.right ≫ target.right,
    system.composition roof.val.cover marked⟩,
    (through roof.val.right target.square.symm).trans (fromPrefix change roof.property)⟩

def push (marked : W change) : Functor (New (W := W) target) (Old (W := W) (over := over)) where
  obj := pushRoof system target marked
  map f := ⟨f.value, fromPrefix change f.left, fromPrefix target.right f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original right pullback leg is the counit refinement. -/
def counitAt (marked : W change) (roof : (Old (W := W) (over := over)).Obj) :
    (Old (W := W) (over := over)).Hom (pushRoof system target marked (pullRoof system target roof)) roof :=
  ⟨(pullApex (change := change) system roof).right, (pullApex (change := change) system roof).square.symm, (pullRoof_right system target roof).symm⟩

def counit (marked : W change) :
    Transformation ((pull system target).comp (push system target marked)) (Nerve.identity (Old (W := W) (over := over))) where
  component := counitAt system target marked
  natural move := Cocycle.Refinement.ext W (liftMove_right (change := change) system move)

private def unitValue (marked : W change) (roof : (New (W := W) target).Obj) :
    D.Hom roof.val.apex (pullApex (change := change) system (pushRoof system target marked roof)).apex :=
  (pullApex (change := change) system (pushRoof system target marked roof)).lift roof.val.left (D.id roof.val.apex)
    (D.id_then _).symm

theorem unitValue_left (marked : W change) (roof : (New (W := W) target).Obj) :
    unitValue system target marked roof ≫ (pullApex (change := change) system (pushRoof system target marked roof)).left = roof.val.left :=
  (pullApex (change := change) system (pushRoof system target marked roof)).lift_left _ _ (D.id_then _).symm

theorem unitValue_right (marked : W change) (roof : (New (W := W) target).Obj) :
    unitValue system target marked roof ≫ (pullApex (change := change) system (pushRoof system target marked roof)).right = D.id roof.val.apex :=
  (pullApex (change := change) system (pushRoof system target marked roof)).lift_right _ _ (D.id_then _).symm

/-- Name the unit refinement by the actual original denominator and
    the identity on its original roof apex. -/
def unitAt (marked : W change) (roof : (New (W := W) target).Obj) :
    (New (W := W) target).Hom roof (pullRoof system target (pushRoof system target marked roof)) := by
  let pushed := pushRoof system target marked roof
  let value := unitValue system target marked roof
  refine ⟨value, unitValue_left system target marked roof, ?_⟩
  apply pulled_ext target
  · exact (through value (pullRoof system target pushed).property).trans
      ((unitValue_left system target marked roof).trans roof.property.symm)
  · exact (through value (pullRoof_right system target pushed)).trans
      ((fromPrefix pushed.val.right (unitValue_right system target marked roof)).trans
        (D.id_then pushed.val.right))

def unit (marked : W change) :
    Transformation (Nerve.identity (New (W := W) target)) ((push system target marked).comp (pull system target)) where
  component := unitAt system target marked
  natural {first next} move := by
    apply Cocycle.Refinement.ext W
    let rel := (push system target marked).map move
    let a := unitValue system target marked first
    let b := unitValue system target marked next
    let p := pullApex (change := change) system (pushRoof system target marked next)
    change move.value ≫ b = a ≫ liftMove (change := change) system rel
    apply pulled_ext p
    · exact (through move.value (unitValue_left system target marked next)).trans
        (move.left.trans ((through a (liftMove_left (change := change) system rel)).trans (unitValue_left system target marked first)).symm)
    · exact (through move.value (unitValue_right system target marked next)).trans
        ((D.then_id move.value).trans
          (((through a (liftMove_right (change := change) system rel)).trans
            ((fromPrefix rel.value (unitValue_right system target marked first)).trans (D.id_then rel.value))).symm))

/-- The two comparisons are genuine simplicial homotopies of the
    actual strict section-roof nerves in every degree. -/
def unitHomotopy (marked : W change) :
    Nerve.SimplicialHomotopy (Nerve.identity (New (W := W) target)) ((push system target marked).comp (pull system target)) :=
  Nerve.transformationHomotopy (unit system target marked)

def counitHomotopy (marked : W change) :
    Nerve.SimplicialHomotopy ((pull system target).comp (push system target marked)) (Nerve.identity (Old (W := W) (over := over))) :=
  Nerve.transformationHomotopy (counit system target marked)

end General

section Judgmental

variable {B S : TelescopeContext} (u : Judgmental.Arrow S B) (X : FibrantSlice.Object B)

/-- The target pullback here is exactly the selected object used by
    the judgmental fibrant slice base-change functor. -/
noncomputable def judgmentalTarget : Pullback (D := Judgmental.category) u X.projection :=
  (FibrantSlice.BaseChange.selected u X).square

noncomputable abbrev judgmentalPull := pull sectionHypercoverSystem (judgmentalTarget u X)

noncomputable abbrev judgmentalPush (marked : RoofDenominator u) :=
  push sectionHypercoverSystem (judgmentalTarget u X) marked

noncomputable abbrev judgmentalUnit (marked : RoofDenominator u) :=
  unitHomotopy sectionHypercoverSystem (judgmentalTarget u X) marked

noncomputable abbrev judgmentalCounit (marked : RoofDenominator u) :=
  counitHomotopy sectionHypercoverSystem (judgmentalTarget u X) marked

end Judgmental

end SyntacticCwF.HoTTComprehension.Judgmental.SectionRoofChange
