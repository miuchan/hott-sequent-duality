import SyntacticCwFHammockRepresentableWeight
import CubicalSignatureSimplicialBarLocality
import CubicalSignatureSimplicialVertexFibreRecognition

namespace SyntacticCwF.Hammock.DiagramMapping

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping post pre pre_post pre_comp preInverse transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialHorn (Kan)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev raw := DerivedRoofEntrance.hammockDiagram M X
private abbrev represented := SignatureSimplicialRepresentableWeight.diagram (RepresentableWeight.weight M X)

private def comparisonInverse (H : Diagram.{u,u} C) :
    Inverse (E := Simplicial.category) (pre (G := H) (RepresentableWeight.comparison M X)) :=
  preInverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X)

private def carryLift {F G : Diagram.{u,u} C} (move : Transformation F G)
    {J K : Simplicial.{u}} {i : Simplicial.Map J K}
    (lift : Lifts i (post (F := represented M X) move)) :
    Lifts i (post (F := raw M X) move) :=
  Lifts.acrossIso lift (comparisonInverse M X F).inv (pre (RepresentableWeight.comparison M X))
    (comparisonInverse M X G).inv (pre (RepresentableWeight.comparison M X))
    (comparisonInverse M X F).inv_forward (comparisonInverse M X G).inv_forward
    (pre_post (GuardedCarrierReflection.LocalizedEquivalence.reverse (RepresentableWeight.comparison M X)
      (RepresentableWeight.chartInverse M X)) move)
    (pre_post (RepresentableWeight.comparison M X) move)

/-- Natural maps out of the full original hammock take a pointwise
    trivial fibration to a trivial fibration on whole mapping objects. -/
def postTrivial {F G : Diagram.{u,u} C} (move : Transformation F G)
    (fib : ∀ Y, Trivial (move.component Y)) : Trivial (post (F := raw M X) move) :=
  fun i monic => carryLift M X move (SignatureSimplicialWeightLifting.postTrivial
    (RepresentableWeight.weight M X) move fib i monic)

/-- Horns lift coherently in the entire diagram of reduced hammocks,
    for every pointwise Kan projection. -/
def postKan {F G : Diagram.{u,u} C} (move : Transformation F G)
    (fib : ∀ Y, Kan (move.component Y)) : Kan (post (F := raw M X) move) :=
  fun horn => carryLift M X move (SignatureSimplicialWeightLifting.postKan
    (RepresentableWeight.weight M X) move fib horn)

/-- The natural mapping space out of the original hammock is Kan for
    any objectwise Kan target diagram. -/
def mappingKan (H : Diagram.{u,u} C) (kan : ∀ Y, Kan (Simplicial.point (H.obj Y))) :
    Kan (Simplicial.point (mapping (raw M X) H)) :=
  fun horn => Lifts.acrossIso
    (SignatureSimplicialWeightLifting.mappingKan (RepresentableWeight.weight M X) H kan horn)
    (comparisonInverse M X H).inv (pre (RepresentableWeight.comparison M X))
    (Simplicial.Map.identity _) (Simplicial.Map.identity _)
    (comparisonInverse M X H).inv_forward rfl rfl rfl

/-- The actual full hammock diagram detects pointwise realized
    equivalences between objectwise Kan diagrams as equivalences
    of the realized simplicial spaces of strict natural maps. -/
def postInverse {F G : Diagram.{u,u} C} (move : Transformation F G)
    (source : ∀ Y, Kan (Simplicial.point (F.obj Y)))
    (target : ∀ Y, Kan (Simplicial.point (G.obj Y)))
    (inverted : ∀ Y, Inverse (nativeRealization.functor.map (move.component Y))) :
    Inverse (nativeRealization.functor.map (post (F := raw M X) move)) :=
  SignatureSimplicialBarLocality.postInverseOfTrivial (raw M X) move
    (fun f => postTrivial M X f) source target inverted

/-- Restriction to the literal forward graph of an actual original
    hammock is a Kan fibration into the mapping object of the strict
    representable. A lift holds the entire prescribed graph fixed. -/
def forwardGraphKan (H : Diagram.{u,u} C) (kan : ∀ Y, Kan (Simplicial.point (H.obj Y))) :
    Kan (pre (G := H) (RepresentableWeight.forwardGraph M X)) := by
  let W := RepresentableWeight.weight M X
  let q := RepresentableWeight.emptyGenerator M X 0
  let fromWeighted := pre (G := H) (RepresentableWeight.comparison M X)
  let toWeighted := (comparisonInverse M X H).inv
  let restrictGraph := pre (G := H) (RepresentableWeight.forwardGraph M X)
  let atSource := SignatureSimplicialDiagramYoneda.read X H
  let yoneda := SignatureSimplicialDiagramYoneda.chart X H
  let atVertex := SignatureSimplicialWeightVertex.read W q H
  have reads : (fromWeighted.thenMap restrictGraph).thenMap atSource = atVertex :=
    congrArg (fun m => m.thenMap atSource)
      ((pre_comp (G := H) (RepresentableWeight.forwardGraph M X) (RepresentableWeight.comparison M X)).trans
        (congrArg (pre (G := H)) (RepresentableWeight.graphReads M X)))
  have there : toWeighted.thenMap atVertex = restrictGraph.thenMap atSource :=
    (congrArg toWeighted.thenMap reads.symm).trans
      (congrArg (fun m => (m.thenMap restrictGraph).thenMap atSource) (comparisonInverse M X H).inv_forward)
  have back : fromWeighted.thenMap restrictGraph = atVertex.thenMap yoneda.inv :=
    (congrArg (fromWeighted.thenMap restrictGraph).thenMap yoneda.forward_inv.symm).trans
      (congrArg (fun m => m.thenMap yoneda.inv) reads)
  exact fun horn => Lifts.acrossIso (SignatureSimplicialWeightVertex.readKan W q H kan horn)
    toWeighted fromWeighted atSource yoneda.inv (comparisonInverse M X H).inv_forward
    yoneda.forward_inv there back

/-- The remaining equivalence test is contractibility of the literal
    fibres of graph restriction, one for each whole graph at degree zero.
    These tests give every simplicial monomorphism lift. -/
def forwardGraphTrivialOfFibres (H : Diagram.{u,u} C)
    (kan : ∀ Y, Kan (Simplicial.point (H.obj Y)))
    (fibres : ∀ y, Inverse (SignatureSimplicialKanRealization.evaluation.map
      (Simplicial.point (SignatureSimplicialVertexFibreRecognition.vertexFibre
        (pre (G := H) (RepresentableWeight.forwardGraph M X)) y).domain))) :
    Trivial (pre (G := H) (RepresentableWeight.forwardGraph M X)) :=
  SignatureSimplicialMonoProduct.monoLiftsFromBoundaries
    (SignatureSimplicialVertexFibreRecognition.boundaryOfVertexInversion _
      (forwardGraphKan M X H kan) fibres)

/-- Any pointwise trivial projection lifts a strict natural map out
    of the original reduced hammock relative to a prescribed lift of
    its literal forward graph. -/
def liftFromForwardGraph {F G : Diagram.{u,u} C} (move : Transformation F G)
    (trivial : ∀ Y, Trivial (move.component Y))
    (top : Transformation (homDiagram X) F) (bottom : Transformation (raw M X) G)
    (agrees : compose top move = compose (RepresentableWeight.forwardGraph M X) bottom) :
    { result : Transformation (raw M X) F //
      compose (RepresentableWeight.forwardGraph M X) result = top ∧ compose result move = bottom } := by
  let W := RepresentableWeight.weight M X
  let q := RepresentableWeight.emptyGenerator M X 0
  let name := RepresentableWeight.comparison M X
  let read := reverse name (RepresentableWeight.chartInverse M X)
  have restores (Y : C.Obj) : (name.component Y).thenMap (read.component Y) = Simplicial.Map.identity _ :=
    (RepresentableWeight.chartInverse M X Y).forward_inv
  have graph : compose (SignatureSimplicialWeightVertex.summand W q) read =
      RepresentableWeight.forwardGraph M X :=
    (congrArg (fun t => compose t read) (RepresentableWeight.graphReads M X)).symm.trans
      (transformation_ext fun Y => congrArg ((RepresentableWeight.forwardGraph M X).component Y).thenMap (restores Y))
  let solved := SignatureSimplicialWeightVertex.liftNatural W q move trivial top (compose read bottom)
    (agrees.trans (congrArg (fun t => compose t bottom) graph.symm))
  exact ⟨compose name solved.val,
    (congrArg (fun t => compose t solved.val) (RepresentableWeight.graphReads M X)).trans solved.property.1,
    (congrArg (compose name) solved.property.2).trans
      (transformation_ext fun Y => congrArg (fun f => f.thenMap (bottom.component Y)) (restores Y))⟩

end
end SyntacticCwF.Hammock.DiagramMapping
