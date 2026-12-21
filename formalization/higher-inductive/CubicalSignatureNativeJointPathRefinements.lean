import CubicalSignatureNativeJointMappingPathFactorization
import CubicalPresheafSigmaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeJointPathRefinements

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint relativeLower applyPaths)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E₀ E₁ Q₀ Q₁ L R A B : Context.{u}} {over₀ : Map E₀ Q₀} {over₁ : Map E₁ Q₁}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase₀ : Map Q₀ A} {leftBase₁ : Map Q₁ A}
  {rightBase₀ : Map Q₀ B} {rightBase₁ : Map Q₁ B} {base : Map Q₀ Q₁}

private abbrev Pair₀ := Pair (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)
private abbrev Pair₁ := Pair (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)

variable (leftBaseEq : base.thenMap leftBase₁ = leftBase₀) (rightBaseEq : base.thenMap rightBase₁ = rightBase₀)

/-- Change only the named apex arity. Both actual endpoint values in
    the joint request are retained literally. -/
def changePair : FamilyMap (pairIndex (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver))
    (pairIndex (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)) base where
  value := {
    apply point :=
      let index := base.apply point.val.2.val.2
      ⟨(⟨(point.val.1.val.1, index),
          (congrArg (fun map => map.apply point.val.2.val.2) rightBaseEq).trans
            ((congrArg rightBase₀.apply point.property).trans point.val.1.property)⟩,
        ⟨(point.val.2.val.1, index), (congrArg (fun map => map.apply point.val.2.val.2) leftBaseEq).trans point.val.2.property⟩), rfl⟩
    natural point sub := Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext rfl (base.natural point.val.2.val.2 sub)))
      (Subtype.ext (Prod.ext rfl (base.natural point.val.2.val.2 sub)))) }
  over _ := rfl

theorem changePair_left : (changePair leftBaseEq rightBaseEq).value.thenMap
    (pairLeft (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)).value =
      (pairLeft (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)).value := rfl

theorem changePair_right : (changePair leftBaseEq rightBaseEq).value.thenMap
    (pairRight (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)).value =
      (pairRight (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)).value := rfl

private theorem leftBox {d : Nat}
    (box : Box (pairIndex (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)) d) :
    (pairLeft (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)).mapBox
        ((changePair leftBaseEq rightBaseEq).mapBox box) =
      (pairLeft (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)).mapBox box :=
  Box.ext_components (congrArg (fun map : Map Q₀ A => (applyPaths map).apply box.parameter) leftBaseEq) rfl rfl (fun _ _ _ => rfl)

private theorem rightBox {d : Nat}
    (box : Box (pairIndex (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)) d) :
    (pairRight (leftBase := leftBase₁) (leftOver := leftOver) (rightBase := rightBase₁) (rightOver := rightOver)).mapBox
        ((changePair leftBaseEq rightBaseEq).mapBox box) =
      (pairRight (leftBase := leftBase₀) (leftOver := leftOver) (rightBase := rightBase₀) (rightOver := rightOver)).mapBox box :=
  Box.ext_components (congrArg (fun map : Map Q₀ B => (applyPaths map).apply box.parameter) rightBaseEq) rfl rfl (fun _ _ _ => rfl)

/-- Changing the apex index preserves the joint operation that fills
    both unchanged target coordinates by their actual chosen Kan data. -/
theorem changePair_preserves (leftKan : Kan Cofibrations.original leftOver) (rightKan : Kan Cofibrations.original rightOver) :
    (changePair leftBaseEq rightBaseEq).Preserves (pairKan leftKan rightKan) (pairKan leftKan rightKan) := by
  intro d box allowed
  let next := (changePair leftBaseEq rightBaseEq).mapBox box
  have baseEq : base.apply box.upper = next.upper := (changePair leftBaseEq rightBaseEq).mapBox_upper box
  exact Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (rightKan.compose_equal (rightBox leftBaseEq rightBaseEq box) _ _).symm baseEq))
    (Subtype.ext (Prod.ext (leftKan.compose_equal (leftBox leftBaseEq rightBaseEq box) _ _).symm baseEq)))

variable (left₀ : FamilyMap over₀ leftOver leftBase₀) (right₀ : FamilyMap over₀ rightOver rightBase₀)
  (left₁ : FamilyMap over₁ leftOver leftBase₁) (right₁ : FamilyMap over₁ rightOver rightBase₁)
  (refinement : FamilyMap over₀ over₁ base)
  (leftEq : refinement.value.thenMap left₁.value = left₀.value)
  (rightEq : refinement.value.thenMap right₁.value = right₀.value)

include rightBaseEq rightEq in
private theorem cap_commutes : refinement.value.thenMap (lowerRequest right₁) = lowerRequest right₀ := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) rightEq)
    (congrArg (fun q => B.restrict q CubeSub.weaken)
      ((congrArg rightBase₁.apply (refinement.over point)).trans (congrArg (fun map => map.apply (over₀.apply point)) rightBaseEq))))

/-- A strict refinement acts on the right mapping-path apex by moving
    the original source value and leaving the entire right path unchanged. -/
def pathChange : Map (Apex right₀) (Apex right₁) where
  apply point := ⟨(refinement.value.apply point.val.1, point.val.2), point.property.trans
    (congrArg (fun map => map.apply point.val.1) (cap_commutes rightBaseEq right₀ right₁ refinement rightEq)).symm⟩
  natural point sub := Subtype.ext (Prod.ext (refinement.value.natural point.val.1 sub) rfl)

theorem pathChange_graph : (graph right₀).thenMap (pathChange rightBaseEq right₀ right₁ refinement rightEq) =
    refinement.value.thenMap (graph right₁) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    ((congrArg (fun map : Map E₀ R => R.restrict (map.apply point) CubeSub.weaken) rightEq).symm))

/-- The raw refinement of path apices is a strict map over the whole
    endpoint pair with the named parameter change. -/
def refinedMap : FamilyMap (joint left₀ right₀) (joint left₁ right₁) (changePair leftBaseEq rightBaseEq).value where
  value := pathChange rightBaseEq right₀ right₁ refinement rightEq
  over point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl (refinement.over point.val.1)))
    (Subtype.ext (Prod.ext (congrArg (fun map => map.apply point.val.1) leftEq) (refinement.over point.val.1))))

end
end NatCubical.Glue.Sections.SignatureNativeJointPathRefinements
