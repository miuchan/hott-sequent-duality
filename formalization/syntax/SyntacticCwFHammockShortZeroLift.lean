import SyntacticCwFHammockMarkedRoofDiagram
import CubicalSignatureSimplicialWeightAdjoinZero
import CubicalSignatureSimplicialWeightRelativeStages
import SyntacticCwFHammockCoherentCells

namespace SyntacticCwF.Hammock.ShortZeroLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialWeightSkeleta (skeleton restrictTo intoSubobject)
open SignatureSimplicialWeightUnion (union includeLeft)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialWeightSkeletalExtensions (fibreTest fibreTestKan)
open SignatureSimplicialWeightRelativeStages (Lift absolute next_iff_fibres towerFromTests assemble assemble_reads assemble_over)
open SignatureSimplicialEdgeBoundary (vertex fillable_iff_components)
open SignatureSimplicialFiltrationLifting (Filler)
open SignatureSimplicialNondegenerate (Nondegenerate)
open Components (classOf)
open SignatureRoofLocalizedRepresentable (roofs)
open DerivedRoofEntrance (Entrance)
open CoherentSection (testDiagram testProjection testFibration testTarget graphLift zeroExtension GraphExtension)
open CoherentCells (weightTarget zeroLift)
open MarkedRoofDiagram (shortShapes shortGraph fromShortWeight toShortWeight shortWeight_roundtrip
  fromShortWeight_reads liftShort liftShort_graph liftShort_target)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev W := RepresentableWeight.weight M X

/-- The actual short-geometry shape subobject together with the entire
    zero skeleton of the original represented hammock. -/
abbrev shapes := union (W M X) (shortShapes M X) (skeleton (W M X) 1)

abbrev diagram := restrictTo (W M X) (shapes M X)

abbrev graph : Transformation (homDiagram X) (diagram M X) :=
  compose (compose (shortGraph M X) (toShortWeight M X)) (includeLeft (W M X) (shortShapes M X) (skeleton (W M X) 1))

variable (d : Entrance M X)

private abbrev shortLift := compose (fromShortWeight M X) (liftShort M X d)

private theorem shortLift_reads : compose (shortLift M X d) (testProjection M X d) =
    compose (intoSubobject (W M X) (shortShapes M X)) (weightTarget M X) :=
  (congrArg (compose (fromShortWeight M X)) (liftShort_target M X d)).trans
    (congrArg (fun t => compose t (testTarget M X)) (fromShortWeight_reads M X))

variable (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
  Inverse (nativeRealization.functor.map ((roofs M X).map f)))

/-- One strict natural lift on the actual union of the marked short
    hammocks and all degree-zero generators. The maps on both pieces
    literally agree on their overlap. -/
def lift : { result : Transformation (diagram M X) (testDiagram M X d) //
    compose (includeLeft (W M X) (shortShapes M X) (skeleton (W M X) 1)) result = shortLift M X d ∧
    compose result (testProjection M X d) = compose (intoSubobject (W M X) (shapes M X)) (weightTarget M X) } :=
  SignatureSimplicialWeightAdjoinZero.adjoinZero (W M X) (shortShapes M X) (testProjection M X d)
    (weightTarget M X) (shortLift M X d) (shortLift_reads M X d)
    (zeroLift M X d (zeroExtension M X d locality))

include locality in
theorem lift_graph : compose (graph M X) (lift M X d locality).val = graphLift M X d := by
  have h := congrArg (compose (compose (shortGraph M X) (toShortWeight M X))) (lift M X d locality).property.1
  have read := congrArg (fun f => compose (compose (shortGraph M X) f) (liftShort M X d))
    (shortWeight_roundtrip M X)
  exact h.trans (read.trans (liftShort_graph M X d))

private def initial :
    Lift (W M X) (shortShapes M X) (testProjection M X d) (weightTarget M X) 1 :=
  ⟨(lift M X d locality).val, (lift M X d locality).property.2⟩

/-- The common map on short roofs and all vertices is the initial
    exact lift of the filtration relative to the short roof diagram. -/
abbrev initialLift := initial M X d locality

private abbrev chart := RepresentableWeight.comparison M X

private theorem graph_chart :
    compose (graph M X) (intoSubobject (W M X) (shapes M X)) =
      compose (RepresentableWeight.forwardGraph M X) (chart M X) :=
  (congrArg (compose (shortGraph M X)) (MarkedRoofDiagram.toShortWeight_reads M X)).trans
    (congrArg (fun f => compose f (chart M X)) (MarkedRoofDiagram.shortGraph_reads M X))

/-- Only the positive-dimensional generators outside the already
    lifted short chart have to pass a fibre test. Each test holds fixed
    both the lower skeleton and the entire short chart. -/
abbrev RemainingFibreTests :=
  ∀ n (lower : Lift (W M X) (shortShapes M X) (testProjection M X d) (weightTarget M X) (n+1))
    (q : (W M X).shapes.grade (n+1)), Nondegenerate (W M X).shapes q → ¬ (shortShapes M X).holds q →
    Nonempty (Filler (fibreTest (W M X) (testProjection M X d) (weightTarget M X)
      (absolute _ _ _ _ lower) (testFibration M X d) q))

/-- After adjoining all vertices, only edge generators outside the
    short chart require comparison of their transported components. -/
theorem firstRemainingStage_iff :
    Nonempty { next : Lift (W M X) (shortShapes M X) (testProjection M X d) (weightTarget M X) 2 //
      compose (SignatureSimplicialWeightRelativeStages.step _ _ 1) next.map = (initialLift M X d locality).map } ↔
    ∀ (q : (W M X).shapes.grade 1), Nondegenerate (W M X).shapes q → ¬ (shortShapes M X).holds q →
      let square := fibreTest (W M X) (testProjection M X d) (weightTarget M X)
        (absolute _ _ _ _ (initialLift M X d locality)) (testFibration M X d) q
      classOf (vertex square.top false) = classOf (vertex square.top true) := by
  have test (q : (W M X).shapes.grade 1) :=
    fillable_iff_components
      (fibreTest _ _ _ (absolute _ _ _ _ (initialLift M X d locality)) (testFibration M X d) q).top
      (fibreTestKan _ _ _ (absolute _ _ _ _ (initialLift M X d locality)) (testFibration M X d) q)
  rw [next_iff_fibres _ _ _ _ (initialLift M X d locality) (testFibration M X d)]
  exact ⟨fun h q act missing => (test q).mp (h q act missing),
    fun h q act missing => (test q).mpr (h q act missing)⟩

/-- Glue the solved missing boundaries, retaining the short lift and
    the chosen initial lift on all represented vertices. -/
def extensionOfRemainingTests (fills : RemainingFibreTests M X d) : GraphExtension M X d := by
  let p := testProjection M X d
  let target := weightTarget M X
  let tower := towerFromTests (W M X) (shortShapes M X) p target (initialLift M X d locality)
    (testFibration M X d) (fun n lower q active outside => Classical.choice (fills n lower q active outside))
  let solved := assemble (W M X) (shortShapes M X) p target tower.val
  let result := compose (chart M X) solved
  have retained : compose (intoSubobject (W M X) (shapes M X)) solved = (lift M X d locality).val :=
    (assemble_reads (W M X) (shortShapes M X) p target tower.val 0).trans (congrArg Lift.map tower.property)
  have graphRead : compose (RepresentableWeight.forwardGraph M X) result = graphLift M X d :=
    (congrArg (fun t => compose t solved) (graph_chart M X).symm).trans
      ((congrArg (compose (graph M X)) retained).trans (lift_graph M X d locality))
  have targetRead : compose result p = testTarget M X :=
    (congrArg (compose (chart M X)) (assemble_over (W M X) (shortShapes M X) p target tower.val)).trans
      (transformation_ext fun Y => congrArg (fun t => t.thenMap ((testTarget M X).component Y))
        (RepresentableWeight.chartInverse M X Y).forward_inv)
  exact ⟨result, graphRead, targetRead⟩

include locality in
/-- The full entrance comparison is equivalent to the remaining tests,
    with all of the short-roof cells already retained. -/
theorem remainingTests_iff_inverses :
    RemainingFibreTests M X d ↔ ∀ Y, Nonempty (Inverse (nativeRealization.functor.map ((d.maps M X).component Y))) :=
  ⟨fun fills => (CoherentSection.graphExtensions_iff_inverses M X d locality).mp
    ⟨extensionOfRemainingTests M X d locality fills⟩,
    fun h n old q active _ => CoherentCells.fibreTestsOfInverses M X d
      (fun Y => Classical.choice (h Y)) n (absolute _ _ _ _ old) q active⟩

end
end SyntacticCwF.Hammock.ShortZeroLift
