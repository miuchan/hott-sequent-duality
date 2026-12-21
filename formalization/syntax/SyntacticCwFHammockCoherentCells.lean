import SyntacticCwFHammockCoherentSection
import CubicalSignatureSimplicialWeightFirstStage

namespace SyntacticCwF.Hammock.CoherentCells

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialWeightSkeleta (stageInclusion intoWeight)
open SignatureSimplicialWeightSkeletalExtensions (StageLift fibreTest fibreFillerOfTrivial assembleFromFibres)
open SignatureSimplicialWeightFirstStage (EndpointsAgree firstStage_iff)
open SignatureSimplicialFiltrationLifting (Filler)
open SignatureSimplicialNondegenerate (Nondegenerate)
open SignatureSimplicialDiagramCompletion (completeInverse kan)
open CoherentSection (testTarget testDiagram testProjection testFibration GraphExtension ZeroExtension)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)

private abbrev W := RepresentableWeight.weight M X
private abbrev chart := RepresentableWeight.comparison M X
private abbrev unchart := reverse (chart M X) (RepresentableWeight.chartInverse M X)
private abbrev R := nativeRealization.functor

/-- The actual twice-completion map named on the strict weight
    coordinates of the original hammock. -/
def weightTarget := compose (unchart M X) (testTarget M X)

/-- The exact zero-skeleton lift expressed on the named weight. -/
def zeroLift (zero : ZeroExtension M X d) : StageLift (W M X) (testProjection M X d) (weightTarget M X) 1 :=
  ⟨zero.lift, zero.readsTarget⟩

/-- The first positive obstruction for the specified original zero
    lift consists precisely in the components of the transported
    endpoints of its actual nondegenerate edges. -/
theorem firstObstruction (zero : ZeroExtension M X d) :
    Nonempty { next : StageLift (W M X) (testProjection M X d) (weightTarget M X) 2 //
      compose (stageInclusion (W M X) (Nat.le_succ 1)) next.lift = zero.lift } ↔
      EndpointsAgree (W M X) (testProjection M X d) (weightTarget M X) (zeroLift M X d zero) (testFibration M X d) :=
  firstStage_iff (W M X) (testProjection M X d) (weightTarget M X) (zeroLift M X d zero) (testFibration M X d)

/-- The positive-dimensional boundary tests for the actual coherent
    entrance. Each square is over the represented first vertex of
    the particular original generator. -/
abbrev PositiveFibreTests :=
  ∀ n (old : StageLift (W M X) (testProjection M X d) (weightTarget M X) (n+1))
      (q : (W M X).shapes.grade (n+1)), Nondegenerate (W M X).shapes q →
    Nonempty (Filler (fibreTest (W M X) (testProjection M X d) (weightTarget M X) old (testFibration M X d) q))

/-- Solving the specific positive-dimensional fibre boundaries
    supplies the original strict graph extension, retaining the
    entire prescribed zero-skeleton lift. -/
def extensionOfFibreTests (zero : ZeroExtension M X d) (tests : PositiveFibreTests M X d) :
    { lift : GraphExtension M X d //
      compose (CoherentSection.zeroIntoHammock M X) lift.lift = zero.lift } := by
  let solved := assembleFromFibres (W M X) (testProjection M X d) (weightTarget M X)
    (zeroLift M X d zero) (testFibration M X d) (fun n old q active => Classical.choice (tests n old q active))
  let lifted := compose (chart M X) solved.val
  have chartRead (Y : C.Obj) : ((chart M X).component Y).thenMap ((unchart M X).component Y) =
      Simplicial.Map.identity _ := (RepresentableWeight.chartInverse M X Y).forward_inv
  have unchartRead (Y : C.Obj) : ((unchart M X).component Y).thenMap ((chart M X).component Y) =
      Simplicial.Map.identity _ := (RepresentableWeight.chartInverse M X Y).inv_forward
  have onZero : compose (CoherentSection.zeroIntoHammock M X) lifted = zero.lift :=
    (transformation_ext fun Y =>
      congrArg (fun t => (((intoWeight (W M X) 1).component Y).thenMap t).thenMap (solved.val.component Y))
        (unchartRead Y)).trans solved.property.1
  have onGraph : compose (RepresentableWeight.forwardGraph M X) lifted = CoherentSection.graphLift M X d :=
    (congrArg (fun t => compose t solved.val) (RepresentableWeight.graphReads M X)).trans
      ((congrArg (fun t => compose t solved.val)
        (SignatureSimplicialWeightZeroSkeleton.name_reads (W M X) (RepresentableWeight.emptyGenerator M X 0)).symm).trans
          ((congrArg (compose (SignatureSimplicialWeightZeroSkeleton.name (W M X) (RepresentableWeight.emptyGenerator M X 0)))
            solved.property.1).trans zero.readsGraph))
  have over : compose lifted (testProjection M X d) = testTarget M X :=
    (congrArg (compose (chart M X)) solved.property.2).trans
      (transformation_ext fun Y => congrArg (fun t => t.thenMap ((testTarget M X).component Y)) (chartRead Y))
  exact ⟨⟨lifted, onGraph, over⟩, onZero⟩

/-- Conversely, an actual full inverse fills all positive tests,
    including those arising from any exact choice of lower lift. -/
theorem fibreTestsOfInverses
    (inverted : ∀ Y, Inverse (R.map ((d.maps M X).component Y))) : PositiveFibreTests M X d := by
  intro n old q _
  have trivial : ∀ Y, SignatureSimplicialTrivialExtension.Trivial ((testProjection M X d).component Y) :=
    SignatureSimplicialDiagramPathFactor.right_trivial _ (kan (SignatureRoofLocalizedRepresentable.roofs M X))
      (kan ((DerivedRoofEntrance.completed M X))) (fun Y => completeInverse _ (inverted Y))
  exact ⟨fibreFillerOfTrivial _ _ _ old (testFibration M X d) trivial q⟩

/-- Under original roof locality the positive fibre tests characterize
    the realized equivalence of the actual coherent entrance. The
    zero-skeleton lift is constructed unconditionally from locality. -/
theorem fibreTests_iff_inverses
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
      Inverse (R.map ((SignatureRoofLocalizedRepresentable.roofs M X).map f))) :
    PositiveFibreTests M X d ↔ ∀ Y, Nonempty (Inverse (R.map ((d.maps M X).component Y))) := by
  refine ⟨fun tests => (CoherentSection.graphExtensions_iff_inverses M X d locality).mp
    ⟨(extensionOfFibreTests M X d (CoherentSection.zeroExtension M X d locality) tests).val⟩,
    fun h => fibreTestsOfInverses M X d (fun Y => Classical.choice (h Y))⟩

end
end SyntacticCwF.Hammock.CoherentCells
