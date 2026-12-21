import SyntacticCwFHoTTJudgmentalHammockComparison
import SyntacticCwFHoTTJudgmentalRoofReplacementPost
import SyntacticCwFHammockWeakInverses

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

variable {X Y Z : TelescopeContext}

/-- Changing the right leg of a roof by any contextual substitution
    equals postcomposition by its forward hammock. The original middle
    column and denominator are untouched by the one forward fusion. -/
theorem acyclicToHammock_postcompose (f : Arrow Y Z) :
    (Simplicial.nerveMap (WeakRoofReplacement.Post.postAcyclic X f)).thenMap (acyclicToHammock X Z) =
      (acyclicToHammock X Y).thenMap (postPoint contextualMarking X (forward contextualMarking f)) := by
  apply Simplicial.Map.ext
  intro n roof
  let marked := contextualMarking
  let denominatorMarked := fun {A B : TelescopeContext} (arrow : Arrow A B) (mark : RoofDenominator arrow) =>
    WeakUnderPullback.weak mark.2
  let middle := RoofWords.apexColumn marked RoofDenominator acyclicRefinement_marked roof
  let left := RoofWords.leftLeg marked RoofDenominator acyclicRefinement_marked roof
  let right : Edge (Column.marking marked n) .forward middle (Column.constant marked n Y) :=
    RoofWords.rightLeg marked RoofDenominator acyclicRefinement_marked roof
  let head : Edge (Column.marking marked n) .backward (Column.constant marked n X)
      middle :=
    ⟨left, RoofWords.leftLeg_marked marked RoofDenominator acyclicRefinement_marked denominatorMarked roof⟩
  let one := forwardWord marked n f
  let moved := acyclicWord (Nerve.map (WeakRoofReplacement.Post.postAcyclic X f) roof)
  have fused : Word.Step ((acyclicWord roof).append one) moved :=
    .inside head (.fuse (M := Column.marking marked n) (direction := .forward) right (Column.constantHom marked n f)
      (Word.nil (M := Column.marking marked n) (Column.constant marked n Z)))
  exact (Word.reduce_eq_of_steps (.single fused)).symm.trans (Word.reduce_append (acyclicWord roof) one).symm

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
