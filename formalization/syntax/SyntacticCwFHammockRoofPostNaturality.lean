import SyntacticCwFHoTTJudgmentalHammockComparison
import SyntacticCwFHammockWeakInverses
import CubicalSignatureMarkedRoofTargetChange

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureMarkedRoofTargetChange (post)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (W : ∀ {S T : C.Obj}, C.Hom S T → Prop)
  {X Y Z : C.Obj}
  (oldMarked : ∀ {first next : Cocycle W X Y} (move : Cocycle.Refinement W first next), M.weak move.value)
  (newMarked : ∀ {first next : Cocycle W X Z} (move : Cocycle.Refinement W first next), M.weak move.value)
  (denominatorMarked : ∀ {S T} (f : C.Hom S T), W f → M.weak f) (f : C.Hom Y Z)

/-- Changing the actual right leg of roofs is exactly postcomposition
    by the original forward hammock after its one forward fusion. -/
theorem toHammock_post :
    (Simplicial.nerveMap (post W X f)).thenMap (toHammock M W newMarked denominatorMarked) =
      (toHammock M W oldMarked denominatorMarked).thenMap (postPoint M X (forward M f)) := by
  apply Simplicial.Map.ext
  intro n roof
  let middle := apexColumn M W oldMarked roof
  let right : Edge (Column.marking M n) .forward middle (Column.constant M n Y) := rightLeg M W oldMarked roof
  let head : Edge (Column.marking M n) .backward (Column.constant M n X) middle :=
    ⟨leftLeg M W oldMarked roof, leftLeg_marked M W oldMarked denominatorMarked roof⟩
  let one := forwardWord M n f
  let original := word M W oldMarked denominatorMarked roof
  let moved := word M W newMarked denominatorMarked (Nerve.map (post W X f) roof)
  have fused : Word.Step (original.append one) moved :=
    .inside head (.fuse (M := Column.marking M n) (direction := .forward) right (Column.constantHom M n f)
      (Word.nil (M := Column.marking M n) (Column.constant M n Z)))
  exact (Word.reduce_eq_of_steps (.single fused)).symm.trans (Word.reduce_append original one).symm

end SyntacticCwF.Hammock.RoofWords
