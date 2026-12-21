import SyntacticCwFHammockMovingCutBoundary

namespace SyntacticCwF.Hammock.MovingCutBoundaryMotion

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (tensor namePoint atHomotopy atPoint_namePoint transformation_ext)
open SignatureSimplicialDiagramPathNames (endpoint)
open SignatureSimplicialWeightVertex (relativeMap RelativeTarget summand)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open MovingCutDiagram
open CoherentSection (testProjection testDiagram)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev W := SignatureSimplicialBarWeight.weight (MarkedRoofDiagram.domains M X)
private abbrev point := (Simplicial.vertex (MarkedRoofDiagram.identityDenominator M X).obj).apply (n := 0) PUnit.unit
private abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1
private abbrev short := MarkedRoofDiagram.strictLift M X d
private abbrev A := MarkedRoofDiagram.markedRoofs M X

abbrev moving := compose (includeInitialIdentity M X) (MovingCutLift.lift M X d locality).map
private abbrev choice := MovingCutBoundary.comparison M X d locality

/-- Read the relative homotopy as a single strict map with a common clock. -/
def motion : Transformation (tensor (A M X) interval) (testDiagram M X d) where
  component Y := SignatureSimplicialKanFibrationInversion.homotopyMap (atHomotopy (choice M X d locality).val Y)
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (x.1, ⟨Nerve.OrdinalMap.identity _⟩))
      (((choice M X d locality).val.value PUnit.unit x.2.down).natural f)

theorem zero : endpoint (motion M X d locality) false = moving M X d locality :=
  (transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy (choice M X d locality).val Y).zero x).trans
    (atPoint_namePoint _)

theorem one : endpoint (motion M X d locality) true = short M X d :=
  (transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy (choice M X d locality).val Y).one x).trans
    (atPoint_namePoint _)

theorem projects (Y : C.Obj) {n : Nat} (x : ((A M X).obj Y).grade n) (time : Nerve.OrdinalMap n 1) :
    ((testProjection M X d).component Y).apply (((motion M X d locality).component Y).apply (x, ⟨time⟩)) =
      ((compose (moving M X d locality) (testProjection M X d)).component Y).apply x :=
  congrArg (fun (q : (RelativeTarget (W M X) (point M X) (testProjection M X d)).grade n) =>
    (q.val.1.component Y).apply (x, ⟨Nerve.OrdinalMap.identity n⟩))
    ((choice M X d locality).property time)

/-- Equality after reading the marked vertex summand is equality on
    its full representable, including all representing arrows and clocks. -/
theorem graphStationary (Y : C.Obj) {n : Nat} (f : C.Hom X Y) (time : Nerve.OrdinalMap n 1) :
    ((motion M X d locality).component Y).apply
      (((MarkedRoofDiagram.graph M X).component Y).apply f, ⟨time⟩) =
      ((moving M X d locality).component Y).apply (n := n) (((MarkedRoofDiagram.graph M X).component Y).apply f) := by
  let chosen := choice M X d locality
  let E := testDiagram M X d
  let before := (namePoint (moving M X d locality)).apply (n := n) PUnit.unit
  let atTime := chosen.val.value PUnit.unit time
  let vertex := summand (W M X) (point M X)
  let restriction := SignatureSimplicialDiagramMapping.pre (G := E) vertex
  let evaluate := SignatureSimplicialDiagramYoneda.read X E
  let chart := SignatureSimplicialDiagramYoneda.chart X E
  have sameValue : evaluate.apply (restriction.apply atTime) = evaluate.apply (restriction.apply before) :=
    congrArg (fun (q : (RelativeTarget (W M X) (point M X) (testProjection M X d)).grade n) => q.val.2)
      (chosen.property time)
  have cancel (t : (SignatureSimplicialDiagramMapping.mapping (SignatureSimplicialRepresentableBar.representable X) E).grade n) :
      chart.inv.apply (evaluate.apply t) = t :=
    congrArg (fun m : Simplicial.Map _ _ => m.apply t) chart.forward_inv
  have sameMap := (cancel (restriction.apply atTime)).symm.trans
    ((congrArg chart.inv.apply sameValue).trans (cancel (restriction.apply before)))
  have graph : vertex = MarkedRoofDiagram.graph M X :=
    SignatureSimplicialBarLocality.summandWeight_reads (MarkedRoofDiagram.identityDenominator M X) (MarkedRoofDiagram.domains M X)
  have sameGraph := (congrArg (fun g =>
    (SignatureSimplicialDiagramMapping.pre (G := E) g).apply atTime) graph).symm.trans
      (sameMap.trans (congrArg (fun g => (SignatureSimplicialDiagramMapping.pre (G := E) g).apply before) graph))
  exact congrArg (fun t => (t.component Y).apply (f, ⟨Nerve.OrdinalMap.identity n⟩)) sameGraph

end
end SyntacticCwF.Hammock.MovingCutBoundaryMotion
