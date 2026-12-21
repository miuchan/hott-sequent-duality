import SyntacticCwFHammockMovingCutBoundaryMotion
import SyntacticCwFHammockMovingCutUnitShapes
import SyntacticCwFHammockMovingCutCollisions
import CubicalSignatureSimplicialDiagramVerticalPaths

namespace SyntacticCwF.Hammock.MovingCutUnitLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open SignatureSimplicialWeightSkeleta (intoSubobject)
open SignatureSimplicialDiagramVerticalPaths
  (forgetTime name atEnd name_end name_agrees atEndTrivial atEnd_projects)
open MovingCutDiagram
open CoherentSection (testProjection testTarget testDiagram testFibration graphLift)
open DerivedRoofEntrance (Entrance)
open MovingCutUnitShapes (weight unitShapes tailInUnion initialInUnion)

universe u
noncomputable section

set_option maxHeartbeats 2000000

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev p := testProjection M X d
private abbrev old := MovingCutLift.lift M X d locality
private abbrev tailSource := compose (includeIdentity M X) (old M X d locality).map
private abbrev frontSource := MovingCutBoundaryMotion.moving M X d locality
private abbrev tailBase := compose (tailSource M X d locality) (p M X d)
private abbrev frontBase := compose (frontSource M X d locality) (p M X d)
private abbrev tailLine := compose (forgetTime (cutBar M X)) (tailSource M X d locality)
private abbrev frontLine := MovingCutBoundaryMotion.motion M X d locality

private theorem frontOver :
    compose (frontLine M X d locality) (p M X d) =
      compose (forgetTime (MarkedRoofDiagram.markedRoofs M X)) (frontBase M X d locality) :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    MovingCutBoundaryMotion.projects M X d locality Y x.1 x.2.down

private abbrev tailName :=
  name (p M X d) (tailBase M X d locality) (tailLine M X d locality) rfl

private abbrev frontName :=
  name (p M X d) (frontBase M X d locality) (frontLine M X d locality) (frontOver M X d locality)

private theorem tailRead (side : Bool) :
    compose (tailName M X d locality) (atEnd (p M X d) side) = tailSource M X d locality :=
  name_end (p M X d) (tailBase M X d locality) (tailLine M X d locality) rfl side

private theorem frontZero :
    compose (frontName M X d locality) (atEnd (p M X d) false) = frontSource M X d locality :=
  (name_end (p M X d) (frontBase M X d locality) (frontLine M X d locality) (frontOver M X d locality) false).trans
    (MovingCutBoundaryMotion.zero M X d locality)

private theorem frontOne :
    compose (frontName M X d locality) (atEnd (p M X d) true) = MarkedRoofDiagram.strictLift M X d :=
  (name_end (p M X d) (frontBase M X d locality) (frontLine M X d locality) (frontOver M X d locality) true).trans
    (MovingCutBoundaryMotion.one M X d locality)

include locality in
private theorem sameGraph :
    compose (cutIdentity M X) (tailSource M X d locality) =
      compose (MarkedRoofDiagram.graph M X) (frontSource M X d locality) :=
  congrArg (fun f => compose f (old M X d locality).map) (bothIdentity M X).symm

private theorem agree :
    compose (cutIdentity M X) (tailName M X d locality) =
      compose (MarkedRoofDiagram.graph M X) (frontName M X d locality) := by
  apply name_agrees (p M X d) (cutIdentity M X) (MarkedRoofDiagram.graph M X)
    (tailBase M X d locality) (frontBase M X d locality) (tailLine M X d locality) (frontLine M X d locality)
    rfl (frontOver M X d locality)
  · exact congrArg (fun f => compose f (p M X d)) (sameGraph M X d locality)
  · intro Y n f clock
    have oldRead := congrArg (fun m => (m.component Y).apply (n := n) f) (sameGraph M X d locality)
    exact oldRead.trans (MovingCutBoundaryMotion.graphStationary M X d locality Y f clock).symm

private abbrev unionInclusion := intoSubobject (weight M X) (unitShapes M X)

private def unionMotion :=
  MovingCutUnitShapes.glue M X (tailName M X d locality) (frontName M X d locality) (agree M X d locality)

private theorem unionZero :
    compose (unionMotion M X d locality) (atEnd (p M X d) false) =
      compose (unionInclusion M X) (old M X d locality).map := by
  apply MovingCutUnitShapes.union_ext M X
  · show compose (compose (tailInUnion M X) (unionMotion M X d locality)) (atEnd (p M X d) false) =
      compose (compose (tailInUnion M X) (unionInclusion M X)) (old M X d locality).map
    rw [unionMotion, MovingCutUnitShapes.glue_tail, MovingCutUnitShapes.tailInUnion_reads]
    exact tailRead M X d locality false
  · show compose (compose (initialInUnion M X) (unionMotion M X d locality)) (atEnd (p M X d) false) =
      compose (compose (initialInUnion M X) (unionInclusion M X)) (old M X d locality).map
    rw [unionMotion, MovingCutUnitShapes.glue_initial, MovingCutUnitShapes.initialInUnion_reads]
    exact frontZero M X d locality

private def whole :=
  SignatureSimplicialWeightRelativeStages.extendTrivial (weight M X) (unitShapes M X)
    (atEnd (p M X d) false) (old M X d locality).map
    (atEndTrivial (p M X d) (testFibration M X d) false)
    (unionMotion M X d locality) (unionZero M X d locality)

private abbrev corrected := compose (whole M X d locality).val (atEnd (p M X d) true)

/-- A strict lift of the full moving cut diagram with both prescribed
    unit restrictions retained simultaneously. -/
structure Lift where
  map : Transformation (cospanBar M X) (testDiagram M X d)
  reads : compose map (p M X d) = compose (toHammock M X) (testTarget M X)
  identityTail : compose (includeIdentity M X) map = compose (cutRead M X) (graphLift M X d)
  initialIdentity : compose (includeInitialIdentity M X) map = MarkedRoofDiagram.strictLift M X d

def lift : Lift M X d := by
  let h := whole M X d locality
  refine ⟨corrected M X d locality, ?_, ?_, ?_⟩
  · show compose h.val (compose (atEnd (p M X d) true) (p M X d)) = _
    rw [atEnd_projects, ← atEnd_projects (p M X d) false]
    show compose (compose h.val (atEnd (p M X d) false)) (p M X d) = _
    rw [h.property.2]
    exact (old M X d locality).reads
  · rw [← MovingCutUnitShapes.tailInUnion_reads M X]
    show compose (compose (tailInUnion M X) (compose (unionInclusion M X) h.val))
      (atEnd (p M X d) true) = _
    rw [h.property.1, unionMotion, MovingCutUnitShapes.glue_tail]
    exact (tailRead M X d locality true).trans (old M X d locality).identityTail
  · rw [← MovingCutUnitShapes.initialInUnion_reads M X]
    show compose (compose (initialInUnion M X) (compose (unionInclusion M X) h.val))
      (atEnd (p M X d) true) = _
    rw [h.property.1, unionMotion, MovingCutUnitShapes.glue_initial]
    exact frontOne M X d locality

/-- The strict lift on the actual image in the reduced hammock. -/
structure ImageLift where
  map : Transformation (MovingCutCollisions.image M X) (testDiagram M X d)
  reads : compose map (p M X d) = compose (MovingCutCollisions.includeImage M X) (testTarget M X)
  identityTail : compose (compose (includeIdentity M X) (MovingCutCollisions.intoImage M X)) map =
    compose (cutRead M X) (graphLift M X d)
  initialIdentity : compose (compose (includeInitialIdentity M X) (MovingCutCollisions.intoImage M X)) map =
    MarkedRoofDiagram.strictLift M X d

def Lift.toImage (chosen : Lift M X d) : ImageLift M X d := by
  let graph := graphLift M X d
  let images := MovingCutCollisions.descend M X chosen.map graph chosen.identityTail
  refine ⟨images, ?_, ?_, ?_⟩
  · exact MovingCutCollisions.descend_over M X chosen.map graph chosen.identityTail
      (p M X d) (testTarget M X) chosen.reads
  · exact (congrArg (compose (includeIdentity M X))
      (MovingCutCollisions.descend_reads M X chosen.map graph chosen.identityTail)).trans chosen.identityTail
  · exact MovingCutCollisions.descend_short M X chosen.map graph chosen.identityTail _ chosen.initialIdentity

def imageLift : ImageLift M X d :=
  (lift M X d locality).toImage M X d

end
end SyntacticCwF.Hammock.MovingCutUnitLift
