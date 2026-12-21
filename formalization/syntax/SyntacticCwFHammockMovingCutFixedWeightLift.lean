import SyntacticCwFHammockMovingCutFixedLift
import SyntacticCwFHammockMovingCutWeightCoverage

namespace SyntacticCwF.Hammock.MovingCutFixedWeightLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open SignatureSimplicialWeightSkeleta (intoSubobject skeleton)
open SignatureSimplicialWeightUnion (includeLeft)
open CoherentSection (testProjection testTarget testDiagram graphLift zeroExtension)
open CoherentCells (weightTarget zeroLift)
open DerivedRoofEntrance (Entrance)
open MovingCutWeight (weight shapes fromWeight graphInWeight)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev chosen := MovingCutFixedLift.imageLift M X d locality

/-- A strict lift over every original represented prefix of length at most two. -/
def lift := compose (fromWeight M X) (chosen M X d locality).map

theorem lift_reads :
    compose (lift M X d locality) (testProjection M X d) =
      compose (intoSubobject (weight M X) (shapes M X)) (weightTarget M X) :=
  MovingCutWeight.fromWeight_over M X (chosen M X d locality).map
    (testProjection M X d) (testTarget M X) (chosen M X d locality).reads

theorem lift_old :
    compose (MovingCutWeight.oldInWeight M X) (lift M X d locality) =
      compose (ForwardRoofCharts.fromWeight M X) (ForwardRoofCharts.lift M X d locality) := by
  have includes : MovingCutWeight.oldImage M X = MovingCutFixedCollisions.oldIntoMoving M X :=
    transformation_ext fun Y => Simplicial.Map.ext fun _ => Subtype.ext rfl
  exact (congrArg (fun t => compose t (chosen M X d locality).map) (MovingCutWeight.fromWeight_old M X)).trans
    ((congrArg (fun t => compose (ForwardRoofCharts.fromWeight M X) (compose t (chosen M X d locality).map)) includes).trans
      (congrArg (compose (ForwardRoofCharts.fromWeight M X)) (chosen M X d locality).onOld))

/-- Retain every moving prefix of length at most two together with the
    entire zero skeleton of the original reduced hammock. -/
def liftWithZero :=
  SignatureSimplicialWeightAdjoinZero.adjoinZero (weight M X) (shapes M X)
    (testProjection M X d) (weightTarget M X) (lift M X d locality)
    (lift_reads M X d locality) (zeroLift M X d (zeroExtension M X d locality))

theorem liftWithZero_old :
    compose (compose (MovingCutWeight.oldInWeight M X) (includeLeft (weight M X) (shapes M X) (skeleton (weight M X) 1)))
        (liftWithZero M X d locality).val =
      compose (ForwardRoofCharts.fromWeight M X) (ForwardRoofCharts.lift M X d locality) :=
  (congrArg (compose (MovingCutWeight.oldInWeight M X)) (liftWithZero M X d locality).property.1).trans
    (lift_old M X d locality)

theorem liftWithZero_graph :
    compose (compose (graphInWeight M X) (includeLeft (weight M X) (shapes M X) (skeleton (weight M X) 1)))
        (liftWithZero M X d locality).val = graphLift M X d :=
  (congrArg (compose (graphInWeight M X)) (liftWithZero M X d locality).property.1).trans
    ((congrArg (fun t => compose t (chosen M X d locality).map) (MovingCutWeight.fromWeight_graph M X)).trans
      ((congrArg (compose (MarkedRoofDiagram.graph M X)) (chosen M X d locality).initialIdentity).trans
        (MarkedRoofDiagram.strictLift_graph M X d)))

end
end SyntacticCwF.Hammock.MovingCutFixedWeightLift
