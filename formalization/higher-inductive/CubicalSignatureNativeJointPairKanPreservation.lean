import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeJointPairKanPreservation

open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization (Pair pairIndex pairLeft pairRight pairKan originalJoint)

universe u

noncomputable section

variable {E Q L R X Y : Context.{u}} {over : Map E Q}
  {leftOver : Map L X} {rightOver : Map R Y} {leftBase : Map Q X} {rightBase : Map Q Y}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)

private abbrev paired := pairIndex
  (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)

abbrev combined : FamilyMap over (paired (leftBase := leftBase) (leftOver := leftOver)
    (rightBase := rightBase) (rightOver := rightOver)) (Map.identityMap Q) :=
  ⟨originalJoint left right, fun _ => rfl⟩

private theorem left_box {d : Nat} (box : Box over d) :
    (pairLeft (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).mapBox
      ((combined left right).mapBox box) = left.mapBox box :=
  Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)

private theorem right_box {d : Nat} (box : Box over d) :
    (pairRight (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).mapBox
      ((combined left right).mapBox box) = right.mapBox box :=
  Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)

variable (sourceKan : Kan Cofibrations.original over)
  (firstKan : Kan Cofibrations.original leftOver) (nextKan : Kan Cofibrations.original rightOver)

/-- Preservation of both chosen legs gives preservation of the complete
    matching-pair choice with its original arity. -/
theorem preserves (keepsLeft : left.Preserves sourceKan firstKan) (keepsRight : right.Preserves sourceKan nextKan) :
    (combined left right).Preserves sourceKan (pairKan firstKan nextKan) := by
  intro d box allowed
  have atIndex : over.apply (sourceKan.compose box allowed) = ((combined left right).mapBox box).upper :=
    sourceKan.atUpper box allowed
  exact Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((keepsRight box allowed).trans
      (nextKan.compose_equal (right_box left right box).symm allowed allowed)) atIndex))
    (Subtype.ext (Prod.ext ((keepsLeft box allowed).trans
      (firstKan.compose_equal (left_box left right box).symm allowed allowed)) atIndex)))

end
end NatCubical.Glue.Sections.SignatureNativeJointPairKanPreservation
