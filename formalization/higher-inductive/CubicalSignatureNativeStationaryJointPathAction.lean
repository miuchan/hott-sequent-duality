import CubicalSignatureNativeStationaryJointPath

namespace NatCubical.Glue.Sections.SignatureNativeStationaryJointPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)

universe u

variable {E F A B : Context.{u}} {over₀ : Map E A} {over₁ : Map F B} {base : Map A B}
  (move : FamilyMap over₀ over₁ base)

/-- Change the stationary point and its entire trajectory by the same
    map of joint displays. The new path is still stationary over the pair. -/
def action : Map (Total over₀) (Total over₁) where
  apply point := ⟨(move.value.apply point.val.1, move.value.apply point.val.2), Subtype.ext (Prod.ext
    ((move.value.natural point.val.2 (CubeSub.close false)).trans
      (congrArg move.value.apply (congrArg (fun ends => ends.val.1) point.property)))
    ((move.over point.val.2).trans
      ((congrArg base.apply (congrArg (fun ends => ends.val.2) point.property)).trans
        ((base.natural (over₀.apply point.val.1) CubeSub.weaken).symm.trans
          (congrArg (fun q => B.restrict q CubeSub.weaken) (move.over point.val.1).symm)))))⟩
  natural point sub := Subtype.ext (Prod.ext (move.value.natural point.val.1 sub) (move.value.natural point.val.2 sub.lift))

/-- The action respects each literal endpoint, rather than only its
    fraction in the ordinary localization. -/
theorem action_evaluate (side : Bool) :
    (action move).thenMap (evaluate over₁ side).value = (evaluate over₀ side).value.thenMap move.value := by
  cases side
  · rfl
  · exact Map.equal_of_apply_eq fun point => move.value.natural point.val.2 (CubeSub.close true)

end NatCubical.Glue.Sections.SignatureNativeStationaryJointPath
