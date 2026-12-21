import CubicalSignatureSimplicialWeightSkeletalExtensions
import CubicalSignatureSimplicialEdgeBoundary

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightFirstStage

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialDiagramMapping (Diagram)
open SignatureSimplicialRepresentableWeight (Weight diagram)
open SignatureSimplicialWeightSkeleta (stageInclusion)
open SignatureSimplicialWeightSkeletalExtensions (StageLift fibreTest fibreTestKan next_iff_fibres)
open SignatureSimplicialEdgeBoundary (vertex fillable_iff_components)
open SignatureSimplicialNondegenerate (Nondegenerate)
open SyntacticCwF.Hammock.Components (classOf)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) {F G : Diagram.{u,u} C}
  (move : Transformation F G) (bottom : Transformation (diagram W) G)
  (zero : StageLift W move bottom 1) (kan : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y))

/-- The prescribed transported endpoints of each genuine edge must
    have the same component in their strict vertex fibre. -/
abbrev EndpointsAgree := ∀ (q : W.shapes.grade 1), Nondegenerate W.shapes q →
  classOf (vertex (fibreTest W move bottom zero kan q).top false) =
    classOf (vertex (fibreTest W move bottom zero kan q).top true)

/-- The first positive extension is equivalent to equality of
    components of exactly those transported endpoint pairs. -/
theorem firstStage_iff :
    Nonempty { next : StageLift W move bottom 2 //
      compose (stageInclusion W (Nat.le_succ 1)) next.lift = zero.lift } ↔
    EndpointsAgree W move bottom zero kan := by
  rw [next_iff_fibres W move bottom zero kan]
  constructor
  · intro h q active
    exact (fillable_iff_components _ (fibreTestKan W move bottom zero kan q)).mp (h q active)
  · intro h q active
    exact (fillable_iff_components _ (fibreTestKan W move bottom zero kan q)).mpr (h q active)

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightFirstStage
