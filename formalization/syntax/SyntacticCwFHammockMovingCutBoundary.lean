import SyntacticCwFHammockMovingCutLift

namespace SyntacticCwF.Hammock.MovingCutBoundary

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (pre post namePoint namePoint_pre namePoint_post)
open SignatureSimplicialDiagramCompletion (kan completeInverse)
open SignatureSimplicialDiagramCompletion renaming completed → Q, map → completeMap
open SignatureSimplicialDiagramPathFactor (factorKan mapInverseOfSource)
open SignatureSimplicialWeightVertex (relativeMap read)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open MovingCutDiagram
open CoherentSection (testProjection testTarget testFibration testDiagram graphLift)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev W := SignatureSimplicialBarWeight.weight (MarkedRoofDiagram.domains M X)
private abbrev point := (Simplicial.vertex (MarkedRoofDiagram.identityDenominator M X).obj).apply (n := 0) PUnit.unit
private abbrev change := completeMap (d.maps M X)
private abbrev target := Q (DerivedRoofEntrance.completed M X)
private abbrev mov := MovingCutLift.lift M X d locality
private abbrev moving := compose (includeInitialIdentity M X) (mov M X d locality).map
private abbrev short := MarkedRoofDiagram.strictLift M X d
private abbrev compare := relativeMap (W M X) (point M X) (testProjection M X d)

include locality in
private theorem sameTarget :
    compose (moving M X d locality) (testProjection M X d) = compose (short M X d) (testProjection M X d) :=
  (congrArg (compose (includeInitialIdentity M X)) (mov M X d locality).reads).trans
    ((congrArg (fun m => compose m (testTarget M X)) (includeInitialIdentity_hammock M X)).trans
      (MarkedRoofDiagram.strictLift_reads M X d).symm)

include locality in
private theorem sameGraph :
    compose (MarkedRoofDiagram.graph M X) (moving M X d locality) =
      compose (MarkedRoofDiagram.graph M X) (short M X d) := by
  exact (congrArg (fun t => compose t (mov M X d locality).map) (bothIdentity M X)).trans
    ((congrArg (compose (cutIdentity M X)) (mov M X d locality).identityTail).trans
      ((congrArg (fun t => compose t (graphLift M X d)) (cutIdentity_reads M X)).trans
        (MarkedRoofDiagram.strictLift_graph M X d).symm))

include locality in
private theorem sameCoordinates :
    (namePoint (moving M X d locality)).thenMap (compare M X d) =
      (namePoint (short M X d)).thenMap (compare M X d) := by
  have first := (namePoint_post (moving M X d locality) (testProjection M X d)).trans
    ((congrArg namePoint (sameTarget M X d locality)).trans (namePoint_post (short M X d) (testProjection M X d)).symm)
  let summand := SignatureSimplicialWeightVertex.summand (W M X) (point M X)
  have graph : summand = MarkedRoofDiagram.graph M X :=
    SignatureSimplicialBarLocality.summandWeight_reads (MarkedRoofDiagram.identityDenominator M X) (MarkedRoofDiagram.domains M X)
  have sameAtSummand : compose summand (moving M X d locality) = compose summand (short M X d) :=
    (congrArg (fun t => compose t (moving M X d locality)) graph).trans
      ((sameGraph M X d locality).trans (congrArg (fun t => compose t (short M X d)) graph).symm)
  have second := (namePoint_pre summand (moving M X d locality)).trans
    ((congrArg namePoint sameAtSummand).trans (namePoint_pre summand (short M X d)).symm)
  let read := SignatureSimplicialWeightVertex.read (W M X) (point M X) (testDiagram M X d)
  have readEq : (namePoint (moving M X d locality)).thenMap read = (namePoint (short M X d)).thenMap read :=
    congrArg (fun m => m.thenMap (SignatureSimplicialDiagramYoneda.read X (testDiagram M X d))) second
  exact Simplicial.Map.ext fun x =>
    Subtype.ext (Prod.ext (congrArg (fun m => m.apply x) first) (congrArg (fun m => m.apply x) readEq))

private def relativeTrivial : SignatureSimplicialTrivialExtension.Trivial (compare M X d) :=
  SignatureSimplicialBarLocality.summandRelativeTrivial (MarkedRoofDiagram.identityDenominator M X)
    (MarkedRoofDiagram.domains M X) (testProjection M X d)
    (factorKan (change M X d) (kan (roofs M X)) (kan (DerivedRoofEntrance.completed M X)))
    (kan (DerivedRoofEntrance.completed M X))
    (fun i => mapInverseOfSource (change M X d) i.name (completeInverse _ (locality i.name i.marked)))
    (fun i => completeInverse _ (DerivedRoofEntrance.markedTarget M X i.name i.marked))
    (testFibration M X d)

/-- When the first moving forward column is the literal identity,
    the cospan lift and the original short-roof lift are joined by a
    single natural homotopy that holds both the target and the entire
    identity-roof graph fixed in every degree. -/
def comparison :
    { motion : Simplicial.Homotopy (namePoint (moving M X d locality)) (namePoint (short M X d)) //
      ∀ {n} (time : Nerve.OrdinalMap n 1),
        (compare M X d).apply (motion.value PUnit.unit time) =
          ((namePoint (moving M X d locality)).thenMap (compare M X d)).apply PUnit.unit } := by
  let p := compare M X d
  let stationary := (namePoint (moving M X d locality)).thenMap p
  let hom : Simplicial.Homotopy stationary stationary :=
    ⟨fun x _ => stationary.apply x, fun _ => rfl, fun _ => rfl, fun a x _ => stationary.natural a x⟩
  exact SignatureSimplicialEdgeBoundary.liftPointMotion p (relativeTrivial M X d locality) hom rfl
    (sameCoordinates M X d locality).symm

end
end SyntacticCwF.Hammock.MovingCutBoundary
