import SyntacticCwFHammockMovingCutFixedShape
import SyntacticCwFHammockMovingCutFixedCollisions
import SyntacticCwFHammockMovingCutUnitLift
import SyntacticCwFHammockShortRoofMotion
import CubicalSignatureSimplicialWeightFamily

namespace SyntacticCwF.Hammock.MovingCutFixedLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open SignatureSimplicialWeightSkeleta (intoSubobject restrictTo)
open SignatureSimplicialDiagramVerticalPaths (diagram atEnd atEndTrivial atEnd_projects constant constant_endpoint)
open CoherentSection (testDiagram testProjection testTarget testFibration graphLift)
open DerivedRoofEntrance (Entrance)
open MovingCutDiagram
open MovingCutUnitShapes (weight tailChart initialChart tailChart_reads initialChart_reads)
open MovingCutFixedShape (includeFixed fixedShapes fixedChart fixedRead)

universe u
noncomputable section

set_option maxHeartbeats 2000000

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev p := testProjection M X d
private abbrev old := MovingCutUnitLift.lift M X d locality
private abbrev source {U : C.Obj} (f : C.Hom X U) :=
  compose (includeFixed M X f) (old M X d locality).map
private abbrev selected {U : C.Obj} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :=
  ForwardRoofCharts.chosen M X d locality (.prefixed U f nonunit)

private theorem sameTarget {U : C.Obj} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    compose (source M X d locality f) (p M X d) = compose (selected M X d locality f nonunit) (p M X d) :=
  (congrArg (compose (includeFixed M X f)) (old M X d locality).reads).trans
    ((congrArg (fun h => compose h (testTarget M X)) (MovingCutFixedShape.route_reads M X f nonunit)).trans
      (ForwardRoofCharts.chosen_over M X d locality (.prefixed U f nonunit)).symm)

private theorem sameGraph {U : C.Obj} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    compose (MarkedRoofDiagram.graph M U) (source M X d locality f) =
      compose (MarkedRoofDiagram.graph M U) (selected M X d locality f nonunit) := by
  have overlap := congrArg (fun k => compose k (old M X d locality).map)
    (MovingCutFixedShape.overlap_identity M X f)
  have reads := (congrArg (compose (MovingCutFixedShape.cutSummand M X f)) (old M X d locality).identityTail)
  exact overlap.trans (reads.trans (transformation_ext fun Y => Simplicial.Map.ext fun {n} g =>
    (ForwardRoofCharts.chosen_prefixed_graph M X d locality f nonunit (n := n) (Y := Y) g).symm))

private def fixedMotion {U : C.Obj} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    ShortRoofMotion.Motion M X U d (source M X d locality f) (selected M X d locality f nonunit) :=
  ShortRoofMotion.between M X U d locality (sameTarget M X d locality f nonunit) (sameGraph M X d locality f nonunit)

private inductive Sheet where
  | tail
  | initial
  | fixed (U : C.Obj) (f : C.Hom X U) (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f)

private def shapes : Sheet M X → SignatureSimplicialBoundaryProduct.Subobject (weight M X).shapes
  | .tail => MovingCutRestriction.identityShapes M X
  | .initial => MovingCutUnitShapes.initialShapes M X
  | .fixed _ f _ => fixedShapes M X f

private def prescribed (i : Sheet M X) :
    Transformation (restrictTo (weight M X) (shapes M X i)) (diagram (p M X d)) :=
  match i with
  | .tail => compose (compose (intoSubobject (weight M X) (shapes M X .tail)) (old M X d locality).map)
      (constant (p M X d))
  | .initial => compose (compose (intoSubobject (weight M X) (shapes M X .initial)) (old M X d locality).map)
      (constant (p M X d))
  | .fixed _ f nonunit => compose (fixedRead M X f) (fixedMotion M X d locality f nonunit).paths

private theorem fixedTail {U : C.Obj} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) (Y : C.Obj) {n : Nat}
    (x : (SignatureSimplicialRepresentableWeight.space (weight M X) Y).grade n)
    (atFixed : (shapes M X (.fixed U f nonunit)).holds x.1) (atTail : (shapes M X .tail).holds x.1) :
    ((prescribed M X d locality (.fixed U f nonunit)).component Y).apply ⟨x, atFixed⟩ =
      ((prescribed M X d locality .tail).component Y).apply ⟨x, atTail⟩ := by
  obtain ⟨g, readsFixed, _⟩ := MovingCutFixedShape.overlap_coordinates M X f Y x atFixed atTail
  have fixedInput := congrArg (fun t => (t.component Y).apply (n := n) (((MarkedRoofDiagram.graph M U).component Y).apply g))
    (MovingCutFixedShape.fixedChart_reads M X f).symm
  have ambient : ((includeFixed M X f).component Y).apply (n := n) (((MarkedRoofDiagram.graph M U).component Y).apply g) = x := by
    have same := congrArg (fun t => (t.component Y).apply (n := n) ⟨x, atFixed⟩) (MovingCutFixedShape.fixedRead_chart M X f)
    exact fixedInput.trans (congrArg Subtype.val ((congrArg ((fixedChart M X f).component Y).apply readsFixed).symm.trans same))
  have stationary := congrArg (fun t => (t.component Y).apply (n := n) g) (fixedMotion M X d locality f nonunit).onGraph
  exact (congrArg ((fixedMotion M X d locality f nonunit).paths.component Y).apply readsFixed).trans
    (stationary.trans (congrArg (fun z =>
      ((constant (p M X d)).component Y).apply (((old M X d locality).map.component Y).apply z)) ambient))

private theorem agreement :
    SignatureSimplicialWeightFamily.Agreement (weight M X) (shapes M X) (prescribed M X d locality) := by
  intro Y n i j x first second
  cases i with
  | tail =>
    cases j with
    | tail | initial => rfl
    | fixed V g marked => exact (fixedTail M X d locality g marked Y x second first).symm
  | initial =>
    cases j with
    | tail | initial => rfl
    | fixed V g marked => exact (MovingCutFixedShape.initial_disjoint M X g marked x.1 second first).elim
  | fixed U f marked =>
    cases j with
    | tail => exact fixedTail M X d locality f marked Y x first second
    | initial => exact (MovingCutFixedShape.initial_disjoint M X f marked x.1 first second).elim
    | fixed V g marked' =>
      obtain ⟨equal, same⟩ := MovingCutFixedShape.prefix_eq_of_shapes M X f g x.1 first second
      subst V
      cases eq_of_heq same
      rfl

private abbrev union := SignatureSimplicialWeightFamily.union (weight M X) (shapes M X)
private abbrev entry (i : Sheet M X) := SignatureSimplicialWeightFamily.into (weight M X) (shapes M X) i
private abbrev glued := SignatureSimplicialWeightFamily.glue (weight M X) (shapes M X)
  (prescribed M X d locality) (agreement M X d locality)

private theorem fixedRead_ambient {U : C.Obj} (f : C.Hom X U) :
    compose (fixedRead M X f) (includeFixed M X f) = intoSubobject (weight M X) (fixedShapes M X f) :=
  (congrArg (compose (fixedRead M X f)) (MovingCutFixedShape.fixedChart_reads M X f)).symm.trans
    (congrArg (fun k => compose k (intoSubobject (weight M X) (fixedShapes M X f))) (MovingCutFixedShape.fixedRead_chart M X f))

private theorem prescribedZero (i : Sheet M X) :
    compose (prescribed M X d locality i) (atEnd (p M X d) false) =
      compose (intoSubobject (weight M X) (shapes M X i)) (old M X d locality).map := by
  cases i with
  | tail | initial =>
    exact transformation_ext fun Y => Simplicial.Map.ext fun x =>
      congrArg (fun k => k.apply (((old M X d locality).map.component Y).apply x.val)) (constant_endpoint (p M X d) false Y)
  | fixed U f marked =>
    exact (congrArg (compose (fixedRead M X f)) (fixedMotion M X d locality f marked).zero).trans
      (congrArg (fun k => compose k (old M X d locality).map) (fixedRead_ambient M X f))

private def whole :=
  SignatureSimplicialWeightRelativeStages.extendTrivial (weight M X) (union M X)
    (atEnd (p M X d) false) (old M X d locality).map (atEndTrivial (p M X d) (testFibration M X d) false)
    (glued M X d locality)
    (SignatureSimplicialWeightFamily.glue_over (weight M X) (shapes M X) (prescribed M X d locality)
      (agreement M X d locality) (atEnd (p M X d) false) (old M X d locality).map (prescribedZero M X d locality))

private abbrev corrected := compose (whole M X d locality).val (atEnd (p M X d) true)

private theorem readsSheet (i : Sheet M X) :
    compose (intoSubobject (weight M X) (shapes M X i)) (corrected M X d locality) =
      compose (prescribed M X d locality i) (atEnd (p M X d) true) := by
  let e := atEnd (p M X d) true
  let h := whole M X d locality
  change compose (compose (entry M X i) (compose (intoSubobject (weight M X) (union M X)) h.val)) e = _
  rw [h.property.1, glued, SignatureSimplicialWeightFamily.glue_reads]

private theorem unitReads (i : Sheet M X)
    (unit : i = .tail ∨ i = .initial) :
    compose (intoSubobject (weight M X) (shapes M X i)) (corrected M X d locality) =
      compose (intoSubobject (weight M X) (shapes M X i)) (old M X d locality).map := by
  refine (readsSheet M X d locality i).trans ?_
  rcases unit with rfl | rfl <;>
    exact transformation_ext fun Y => Simplicial.Map.ext fun x =>
      congrArg (fun k => k.apply (((old M X d locality).map.component Y).apply x.val)) (constant_endpoint (p M X d) true Y)

/-- One moving lift retains both original unit charts and every already
    prescribed fixed-forward translate. -/
structure Lift where
  underlying : MovingCutUnitLift.Lift M X d
  fixed {U : C.Obj} (f : C.Hom X U) (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    compose (includeFixed M X f) underlying.map = selected M X d locality f nonunit

def lift : Lift M X d locality := by
  let h := whole M X d locality
  refine ⟨⟨corrected M X d locality, ?_, ?_, ?_⟩, ?_⟩
  · change compose h.val (compose (atEnd (p M X d) true) (p M X d)) = _
    rw [atEnd_projects, ← atEnd_projects (p M X d) false]
    change compose (compose h.val (atEnd (p M X d) false)) (p M X d) = _
    rw [h.property.2]
    exact (old M X d locality).reads
  · rw [← tailChart_reads M X]
    exact (congrArg (compose (tailChart M X)) (unitReads M X d locality .tail (.inl rfl))).trans
      (old M X d locality).identityTail
  · rw [← initialChart_reads M X]
    exact (congrArg (compose (initialChart M X)) (unitReads M X d locality .initial (.inr rfl))).trans
      (old M X d locality).initialIdentity
  · intro U f marked
    rw [← MovingCutFixedShape.fixedChart_reads M X f]
    refine (congrArg (compose (fixedChart M X f)) (readsSheet M X d locality (.fixed U f marked))).trans ?_
    change compose (compose (fixedChart M X f) (fixedRead M X f))
      (compose (fixedMotion M X d locality f marked).paths (atEnd (p M X d) true)) = _
    rw [MovingCutFixedShape.fixedChart_read, (fixedMotion M X d locality f marked).one]
    rfl

/-- The lift on the actual reduced moving image restricts to the entire
    previously chosen lift on short and fixed-forward reduced images. -/
structure ImageLift extends MovingCutUnitLift.ImageLift M X d where
  onOld : compose (MovingCutFixedCollisions.oldIntoMoving M X) map = ForwardRoofCharts.lift M X d locality

def imageLift : ImageLift M X d locality := by
  let chosen := lift M X d locality
  let exactLift := chosen.underlying
  refine ⟨exactLift.toImage M X d, ?_⟩
  change compose (MovingCutFixedCollisions.oldIntoMoving M X)
    (MovingCutCollisions.descend M X exactLift.map (graphLift M X d) exactLift.identityTail) = _
  apply MovingCutFixedCollisions.descend_preserves_old
  intro i
  apply Eq.trans _ (ForwardRoofCharts.lift_chosen M X d locality i).symm
  cases i with
  | short => exact exactLift.initialIdentity
  | prefixed U f nonunit => exact chosen.fixed f nonunit

end
end SyntacticCwF.Hammock.MovingCutFixedLift
