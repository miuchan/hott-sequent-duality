import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange
import SyntacticCwFHoTTContextConversion

namespace SyntacticCwF.HoTTComprehension.Judgmental.ConvertedDisplayPullback

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open HoTTJudgments (TypeEquality)

noncomputable section

local infixr:70 " ≫ " => Judgmental.comp

variable {Γ Δ : TelescopeContext} {A : TypeAt Γ} {B : TypeAt Δ} (u : Hom Δ Γ)
  (same : TypeEquality Δ.written B.val (pullType A u).val)

/-- The actual written lift through judgmental conversion of the newest
    declaration. Its raw substitution is the literal lifted base tuple. -/
def writtenLift : Hom (extend B) (extend A) :=
  thenDo (convertExtension same) (liftDisplay A u)

theorem writtenLift_coordinates : (writtenLift u same).val = u.val.lift := by
  funext i
  exact RawBinders.Expr.substitute_identity _

theorem writtenLift_projection :
    thenDo (writtenLift u same) (project A) = thenDo (project B) u := by
  let conversion := convertExtension same
  exact (contexts.assoc conversion (liftDisplay A u) (project A)).trans
    ((congrArg (thenDo conversion) (liftDisplay_project A u)).trans
      ((contexts.assoc conversion (project (pullType A u)) u).symm.trans
        (congrArg (fun f => thenDo f u) (convertExtension_projection same))))

/-- The displayed pullback has the specified written representative
    as apex and the exact raw lifted substitution as its other leg. -/
def pullback : Pullback (D := category) (classOf u) (classOf (project A)) := by
  let standard := displayPullback A u
  let go := classOf (convertExtension same)
  let back := classOf (convertExtension same.symm)
  have check : back ≫ go = category.id standard.apex :=
    congrArg classOf (convertExtension_inverse same).inv_forward
  have cancel : go ≫ back = category.id (extend B) :=
    congrArg classOf (convertExtension_inverse same).forward_inv
  have baseRead : back ≫ classOf (project B) = standard.left := congrArg classOf (convertExtension_projection same.symm)
  have base : go ≫ standard.left = classOf (project B) := congrArg classOf (convertExtension_projection same)
  refine
    { apex := extend B
      left := classOf (project B)
      right := classOf (writtenLift u same)
      square := congrArg classOf (writtenLift_projection u same).symm
      lift := fun p q fits => standard.lift p q fits ≫ back
      lift_left := ?_
      lift_right := ?_
      unique := ?_ }
  · intro S p q fits
    exact (category.assoc (standard.lift p q fits) back (classOf (project B))).trans
      ((congrArg (comp (standard.lift p q fits)) baseRead).trans (standard.lift_left p q fits))
  · intro S p q fits
    let lifted := standard.lift p q fits
    change (lifted ≫ back) ≫ (go ≫ standard.right) = q
    exact (category.assoc lifted back (go ≫ standard.right)).trans
      ((congrArg (comp lifted) (category.assoc back go standard.right).symm).trans
        ((congrArg (fun f => lifted ≫ f ≫ standard.right) check).trans
          ((congrArg (comp lifted) (category.id_then standard.right)).trans (standard.lift_right p q fits))))
  · intro S p q fits candidate leftRead rightRead
    have chosen : candidate ≫ go = standard.lift p q fits :=
      standard.unique p q fits (candidate ≫ go)
        ((category.assoc candidate go standard.left).trans ((congrArg (comp candidate) base).trans leftRead))
        ((category.assoc candidate go standard.right).trans rightRead)
    exact (category.then_id candidate).symm.trans
      ((congrArg (comp candidate) cancel.symm).trans
        ((category.assoc candidate go back).symm.trans (congrArg (· ≫ back) chosen)))

theorem pullback_left : (pullback u same).left = classOf (project B) := rfl

theorem pullback_right : (pullback u same).right = classOf (writtenLift u same) := rfl

end
end SyntacticCwF.HoTTComprehension.Judgmental.ConvertedDisplayPullback
