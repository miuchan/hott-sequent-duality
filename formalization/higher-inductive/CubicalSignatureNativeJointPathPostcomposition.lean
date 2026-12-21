import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeJointPathPostcomposition

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {E Q L R T A B C : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {nextOver : Map T C}
  {leftBase : Map Q A} {rightBase : Map Q B} {nextBase : Map B C}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)
  (next : FamilyMap rightOver nextOver nextBase)


/-- Postcomposition keeps the left endpoint and the original roof arity,
    applying the forward arrow only to the actual right value. -/
def postPair :
    FamilyMap (pairIndex (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver))
      (pairIndex (leftBase := leftBase) (rightBase := rightBase.thenMap nextBase) (leftOver := leftOver) (rightOver := nextOver))
      (Map.identityMap Q) where
  value := {
    apply point := ⟨(⟨(next.value.apply point.val.1.val.1, point.val.1.val.2),
      (congrArg nextBase.apply point.val.1.property).trans (next.over point.val.1.val.1).symm⟩, point.val.2), point.property⟩
    natural point sub := Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext (next.value.natural point.val.1.val.1 sub) rfl)) rfl) }
  over _ := rfl

private abbrev left₀ :=
  pairLeft (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)
private abbrev left₁ :=
  pairLeft (leftBase := leftBase) (rightBase := rightBase.thenMap nextBase) (leftOver := leftOver) (rightOver := nextOver)
private abbrev right₀ :=
  pairRight (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)
private abbrev right₁ :=
  pairRight (leftBase := leftBase) (rightBase := rightBase.thenMap nextBase) (leftOver := leftOver) (rightOver := nextOver)

private theorem left_box {d : Nat}
    (box : Box (pairIndex (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)) d) :
    (left₁ (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (nextOver := nextOver) (nextBase := nextBase)).mapBox
      ((postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).mapBox box) =
    (left₀ (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)).mapBox box :=
  Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)

private theorem right_box {d : Nat}
    (box : Box (pairIndex (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)) d) :
    (right₁ (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (nextOver := nextOver) (nextBase := nextBase)).mapBox
      ((postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).mapBox box) =
    next.mapBox ((right₀ (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) (rightOver := rightOver)).mapBox box) :=
  Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)

/-- Preservation of the chosen right operation suffices for the
    whole outer matching operation to be preserved exactly. -/
theorem postPair_preserves (leftKan : Kan Cofibrations.original leftOver) (rightKan : Kan Cofibrations.original rightOver)
    (nextKan : Kan Cofibrations.original nextOver) (preserves : next.Preserves rightKan nextKan) :
    (postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).Preserves
      (pairKan leftKan rightKan) (pairKan leftKan nextKan) := by
  intro d box allowed
  let forwarded := (postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).mapBox box
  have baseEq : box.upper = forwarded.upper :=
    (postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).mapBox_upper box
  exact Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((preserves ((right₀ (leftBase := leftBase) (rightBase := rightBase)
      (leftOver := leftOver) (rightOver := rightOver)).mapBox box) allowed).trans
        (nextKan.compose_equal (right_box next box).symm _ _)) baseEq))
    (Subtype.ext (Prod.ext (leftKan.compose_equal (left_box next box).symm _ _) baseEq)))

/-- Apply the right-hand arrow to the entire path, including its
    lower cap and every exterior restriction. -/
def postApex : Map (Apex right) (Apex (right.thenFamily next)) where
  apply point := ⟨(point.val.1, next.value.apply point.val.2), Subtype.ext (Prod.ext
    ((next.value.natural point.val.2 (CubeSub.close false)).trans
      (congrArg next.value.apply (congrArg (fun item => item.val.1) point.property)))
    ((next.over point.val.2).trans
      ((congrArg nextBase.apply (congrArg (fun item => item.val.2) point.property)).trans
        (nextBase.natural (rightBase.apply (over.apply point.val.1)) CubeSub.weaken).symm)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (next.value.natural point.val.2 sub.lift))

theorem postApex_graph :
    (graph right).thenMap (postApex right next) = graph (right.thenFamily next) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (next.value.natural (right.value.apply point) CubeSub.weaken).symm)

theorem postApex_left :
    (postApex right next).thenMap (refinedLeft left (right.thenFamily next)).value = (refinedLeft left right).value := rfl

theorem postApex_right :
    (postApex right next).thenMap (refinedRight (right.thenFamily next)).value = (refinedRight right).value.thenMap next.value :=
  Map.equal_of_apply_eq fun point => next.value.natural point.val.2 (CubeSub.close true)

/-- The raw path-apex comparison is a map over the matching pair
    before or after forward postcomposition. -/
def postRefined : FamilyMap (joint left right) (joint left (right.thenFamily next))
    (postPair (leftBase := leftBase) (rightBase := rightBase) (leftOver := leftOver) next).value where
  value := postApex right next
  over point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (next.value.natural point.val.2 (CubeSub.close true)) rfl)) rfl)

end
end NatCubical.Glue.Sections.SignatureNativeJointPathPostcomposition
