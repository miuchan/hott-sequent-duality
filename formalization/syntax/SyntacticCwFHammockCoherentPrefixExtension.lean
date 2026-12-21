import SyntacticCwFHammockMovingCutFixedWeightLift
import SyntacticCwFHammockSignedPrefixSuccessorLift
import SyntacticCwFHammockPrefixFiltrationAssembly

namespace SyntacticCwF.Hammock.CoherentPrefixExtension

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open SignatureSimplicialWeightSkeleta (subobjectInclusion)
open CoherentSection (GraphExtension testDiagram testProjection testTarget graphLift)
open CoherentCells (weightTarget)
open DerivedRoofEntrance (Entrance)
open PrefixFiltrationAssembly (Lift Tower intoWeight fromSuccessors assemble assemble_over assemble_reads)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev p := testProjection M X d
private abbrev bottom := weightTarget M X

private def readTwo : Transformation (PrefixFiltrationAssembly.stage M X 2) (MovingCutWeight.subdiagram M X) :=
  subobjectInclusion (RepresentableWeight.weight M X) fun q known => (PrefixFiltration.lowWidth M X q).mpr known

private def writeTwo : Transformation (MovingCutWeight.subdiagram M X) (PrefixFiltrationAssembly.stage M X 2) :=
  subobjectInclusion (RepresentableWeight.weight M X) fun q known => (PrefixFiltration.lowWidth M X q).mp known

private def initial : Lift M X (p M X d) (bottom M X) 2 :=
  ⟨compose (readTwo M X) (MovingCutFixedWeightLift.lift M X d locality),
    congrArg (compose (readTwo M X)) (MovingCutFixedWeightLift.lift_reads M X d locality)⟩

private def successor (n : Nat) (old : Lift M X (p M X d) (bottom M X) (2+n)) :
    { next : Lift M X (p M X d) (bottom M X) (2+n+1) //
      compose (PrefixFiltrationAssembly.inclusion M X (Nat.le_succ (2+n))) next.map = old.map } :=
  ⟨⟨SignedPrefixSuccessorLift.step M X d locality old.map old.over,
      SignedPrefixSuccessorLift.step_over M X d locality old.map old.over⟩,
    SignedPrefixSuccessorLift.step_prior M X d locality old.map old.over⟩

/-- Consecutive widths use the same choice on their full intersection. -/
def tower : Tower M X (p M X d) (bottom M X) 2 :=
  fromSuccessors M X (p M X d) (bottom M X) (initial M X d locality) (successor M X d locality)

private abbrev assembled := assemble M X (p M X d) (bottom M X) (tower M X d locality)

private theorem graphAtTwo :
    compose (compose (MovingCutWeight.graphInWeight M X) (writeTwo M X)) (initial M X d locality).map =
      graphLift M X d := by
  let named := MovingCutFixedLift.imageLift M X d locality
  change compose (compose (MovingCutWeight.graphInWeight M X) (MovingCutWeight.fromWeight M X)) named.map = _
  exact (congrArg (fun t => compose t named.map) (MovingCutWeight.fromWeight_graph M X)).trans
    ((congrArg (compose (MarkedRoofDiagram.graph M X)) named.initialIdentity).trans
      (MarkedRoofDiagram.strictLift_graph M X d))

private theorem compareTarget :
    compose (RepresentableWeight.comparison M X) (bottom M X) = testTarget M X :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    congrArg ((testTarget M X).component Y).apply (RepresentableDegrees.write_read M X x)

/-- A common strict section of the full original hammock works at every
    target. Its construction keeps all earlier widths and the given graph. -/
def graphExtension : GraphExtension M X d := by
  let full := assembled M X d locality
  refine ⟨compose (RepresentableWeight.comparison M X) full, ?_, ?_⟩
  · have names : compose (RepresentableWeight.forwardGraph M X) (RepresentableWeight.comparison M X) =
        compose (compose (MovingCutWeight.graphInWeight M X) (writeTwo M X)) (intoWeight M X 2) :=
      (RepresentableWeight.graphReads M X).trans (MovingCutWeight.graph_reads M X).symm
    have atBase : compose (intoWeight M X 2) full = (initial M X d locality).map :=
      assemble_reads M X (p M X d) (bottom M X) (tower M X d locality) 0
    exact (congrArg (fun t => compose t full) names).trans
      ((congrArg (compose (compose (MovingCutWeight.graphInWeight M X) (writeTwo M X))) atBase).trans
        (graphAtTwo M X d locality))
  · exact (congrArg (compose (RepresentableWeight.comparison M X))
      (assemble_over M X (p M X d) (bottom M X) (tower M X d locality))).trans (compareTarget M X)

end
end SyntacticCwF.Hammock.CoherentPrefixExtension
