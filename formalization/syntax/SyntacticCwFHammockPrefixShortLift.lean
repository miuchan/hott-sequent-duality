import SyntacticCwFHammockMarkedRoofDiagram

namespace SyntacticCwF.Hammock.PrefixShortLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves.Nerve (OrdinalMap)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (tensor parametrize atPoint)
open SignatureSimplicialRepresentableWeight (Weight)
open SignatureSimplicialWeightSkeleta (cellValue)
open SignatureSimplicialWeightVertex (read read_parametrize liftWithValue zeroOrdinal specification)
open SignatureSimplicialZeroBoundary (constantOrdinal simplexFromFirst)
open SignatureSimplicialMappingObject (sample)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialDiagramCompletion (kan completeInverse)
open SignatureSimplicialDiagramCompletion renaming completed → Q, map → completeMap
open SignatureSimplicialDiagramPathFactor (factorKan mapInverseOfSource)
open CoherentSection (testDiagram testProjection testTarget testFibration completedComponentsInverse liftRepresentableOfComponents)
open SignatureRoofLocalizedRepresentable (roofs)
open MarkedRoofDiagram (markedRoofs identityDenominator domains graph)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) {X U : C.Obj} {K : Simplicial.{u}}

/-- Prepend an actual parameterized hammock with a held receiving
    object to every marked roof there. All horizontal arrows and
    the entire parameter are the original ones. -/
def prepend (prefixMap : Simplicial.Map K (mappingSpace M X U)) :
    Transformation (tensor (markedRoofs M U) K) (DerivedRoofEntrance.hammockDiagram M X) where
  component Z := ⟨fun x => (composition M X U Z).apply
    (prefixMap.apply x.2, ((MarkedRoofDiagram.toHammock M U).component Z).apply x.1), fun a x =>
      (congrArg (composition M X U Z).apply
        (Prod.ext (prefixMap.natural a x.2) (((MarkedRoofDiagram.toHammock M U).component Z).natural a x.1))).trans
        ((composition M X U Z).natural a (prefixMap.apply x.2, ((MarkedRoofDiagram.toHammock M U).component Z).apply x.1))⟩
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro n x
    let stem := prefixMap.apply x.2
    let tail := ((MarkedRoofDiagram.toHammock M U).component Y).apply x.1
    let exit := (forward M f).apply (n := n) PUnit.unit
    have reads := congrArg (fun t => t.apply x.1) ((MarkedRoofDiagram.toHammock M U).natural f)
    exact (congrArg (fun t => (composition M X U Z).apply (stem, t)) reads).trans
      (associative M stem tail exit).symm

private abbrev W (U : C.Obj) := SignatureSimplicialBarWeight.weight (domains M U)
private abbrev q (U : C.Obj) := (Simplicial.vertex (identityDenominator M U).obj).apply (n := 0) PUnit.unit
private abbrev R := nativeRealization.functor

variable (X U) (d : Entrance M X)

/-- A family of translated roofs has a lift with the full prefix
    parameter retained at its literal identity roof. -/
structure TailLift (prefixMap : Simplicial.Map K (mappingSpace M X U))
    (chosen : Simplicial.Map K ((testDiagram M X d).obj U)) where
  lift : Transformation (tensor (markedRoofs M U) K) (testDiagram M X d)
  over : compose lift (testProjection M X d) = compose (prepend M prefixMap) (testTarget M X)
  atPrefix : (parametrize lift).thenMap (read (W M U) (q M U) (testDiagram M X d)) = chosen

private theorem identitySummandValue (n : Nat) :
    cellValue (W M U) (q M U) (C.id U) (zeroOrdinal n) =
      ((graph M U).component U).apply (n := n) (C.id U) :=
  congrArg (fun t => (t.component U).apply (n := n) (C.id U))
    (SignatureSimplicialBarLocality.summandWeight_reads (identityDenominator M U) (domains M U))

/-- On the entire ordinary graph of the tail the lifted value is
    exactly the original forward action on the prescribed prefix lift. -/
theorem TailLift.readGraph {prefixMap : Simplicial.Map K (mappingSpace M X U)}
    {chosen : Simplicial.Map K ((testDiagram M X d).obj U)}
    (lift : TailLift M X U d prefixMap chosen) {Y : C.Obj} {n : Nat} (f : C.Hom U Y) (x : K.grade n) :
    (lift.lift.component Y).apply (((graph M U).component Y).apply f, x) =
      ((testDiagram M X d).map f).apply (chosen.apply x) := by
  let seed := ((graph M U).component U).apply (n := n) (C.id U)
  have label : ((markedRoofs M U).map f).apply seed = ((graph M U).component Y).apply (n := n) f :=
    (congrArg (fun m => m.apply (n := n) (C.id U)) ((graph M U).natural f)).symm.trans
      (congrArg ((graph M U).component Y).apply (C.id_then f))
  have value : (lift.lift.component U).apply (seed, x) = chosen.apply x :=
    (congrArg (fun t => (lift.lift.component U).apply (t, x)) (identitySummandValue M U n).symm).trans
      ((read_parametrize (W M U) (q M U) lift.lift x).symm.trans (congrArg (fun m => m.apply x) lift.atPrefix))
  exact ((congrArg (fun t => (lift.lift.component Y).apply (t, x)) label).symm.trans
    ((congrArg (fun m => m.apply (seed, x)) (lift.lift.natural f)).trans
      (congrArg ((testDiagram M X d).map f).apply value)))

variable (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map ((roofs M X).map f)))

private abbrev change := completeMap (d.maps M X)
private abbrev input := Q (roofs M X)
private abbrev target := Q (DerivedRoofEntrance.completed M X)

private def localTarget {Y Z : C.Obj} (f : C.Hom Y Z) (h : M.weak f) :
    Inverse (R.map ((target M X).map f)) :=
  completeInverse _ (DerivedRoofEntrance.markedTarget M X f h)

include locality in
private def localFactor {Y Z : C.Obj} (f : C.Hom Y Z) (h : M.weak f) :
    Inverse (R.map ((testDiagram M X d).map f)) :=
  mapInverseOfSource (change M X d) f (completeInverse _ (locality f h))

/-- Restriction to the receiving map and the identity-roof value has
    the relative lifting property over every held intermediate object. -/
def relativeLift :
    SignatureSimplicialTrivialExtension.Trivial
      (SignatureSimplicialWeightVertex.relativeMap (W M U) (q M U) (testProjection M X d)) :=
  SignatureSimplicialBarLocality.summandRelativeTrivial (identityDenominator M U) (domains M U) (testProjection M X d)
    (factorKan (change M X d) (kan (roofs M X)) (kan (DerivedRoofEntrance.completed M X)))
    (kan (DerivedRoofEntrance.completed M X))
    (fun i => localFactor M X d locality i.name i.marked)
    (fun i => localTarget M X i.name i.marked) (testFibration M X d)

private theorem prependIdentity (prefixMap : Simplicial.Map K (mappingSpace M X U)) {n : Nat} (x : K.grade n) :
    ((prepend M prefixMap).component U).apply
      (cellValue (W M U) (q M U) (C.id U) (zeroOrdinal n), x) = prefixMap.apply x := by
  have atUnit : ((MarkedRoofDiagram.toHammock M U).component U).apply
      (cellValue (W M U) (q M U) (C.id U) (zeroOrdinal n)) = (unit M U).apply PUnit.unit :=
    (congrArg ((MarkedRoofDiagram.toHammock M U).component U).apply (identitySummandValue M U n)).trans
      ((congrArg (fun t => (t.component U).apply (n := n) (C.id U)) (MarkedRoofDiagram.toHammock_graph M U)).trans
        (congrArg (fun t => t.apply (n := n) PUnit.unit) (forward_id M U)))
  exact (congrArg (fun tail => (composition M X U U).apply (prefixMap.apply x, tail)) atUnit).trans
    (right_unit M (prefixMap.apply x))

private theorem readsPrefixValue (prefixMap : Simplicial.Map K (mappingSpace M X U))
    (chosen : Simplicial.Map K ((testDiagram M X d).obj U))
    (above : chosen.thenMap ((testProjection M X d).component U) = prefixMap.thenMap ((testTarget M X).component U)) :
    (parametrize (compose (prepend M prefixMap) (testTarget M X))).thenMap (read (W M U) (q M U) (target M X)) =
      chosen.thenMap ((testProjection M X d).component U) := by
  apply Simplicial.Map.ext
  intro n x
  exact (read_parametrize (W M U) (q M U) (compose (prepend M prefixMap) (testTarget M X)) x).trans
    ((congrArg ((testTarget M X).component U).apply (prependIdentity M X U prefixMap x)).trans
      (congrArg (fun t => t.apply x) above).symm)

/-- A given prefix lift extends over every marked short-roof tail
    with this fixed intermediate object, for an arbitrary simplicial
    parameter. Both the prescribed prefix lift and its original
    prepended target map are retained strictly. -/
def extend (prefixMap : Simplicial.Map K (mappingSpace M X U))
    (chosen : Simplicial.Map K ((testDiagram M X d).obj U))
    (above : chosen.thenMap ((testProjection M X d).component U) = prefixMap.thenMap ((testTarget M X).component U)) :
    TailLift M X U d prefixMap chosen := by
  let receiving := compose (prepend M prefixMap) (testTarget M X)
  let solved := liftWithValue _ _ _ (relativeLift M X U d locality) receiving chosen
    (readsPrefixValue M X U d prefixMap chosen above)
  exact ⟨solved.val, solved.property.1, solved.property.2⟩

/-- Once the fixed-cut prefix lift is specified, its marked-roof tail
    extensions form a strict simplicial space of relative choices. -/
abbrev choices (prefixMap : Simplicial.Map K (mappingSpace M X U))
    (chosen : Simplicial.Map K ((testDiagram M X d).obj U))
    (above : chosen.thenMap ((testProjection M X d).component U) = prefixMap.thenMap ((testTarget M X).component U)) :=
  SignatureSimplicialWeightVertex.choices (W M U) (q M U) (testProjection M X d)
    (specification (W M U) (q M U) (testProjection M X d) _ chosen (readsPrefixValue M X U d prefixMap chosen above))

/-- All higher parameters of tail lifts with the same specified prefix
    data contract relative to that data. -/
def choicesContraction (prefixMap : Simplicial.Map K (mappingSpace M X U))
    (chosen : Simplicial.Map K ((testDiagram M X d).obj U))
    (above : chosen.thenMap ((testProjection M X d).component U) = prefixMap.thenMap ((testTarget M X).component U)) :
    Σ centre : Simplicial.Map Simplicial.Point (choices M X U d prefixMap chosen above),
      Simplicial.Homotopy ((Simplicial.point _).thenMap centre) (Simplicial.Map.identity _) :=
  SignatureSimplicialWeightVertex.choicesContraction _ _ _ _ (relativeLift M X U d locality)

/-- Every original prefix point over the held intermediate object
    has a literal lift over its specified twice-completed target. -/
def pointLift (prefixMap : Simplicial.Map Simplicial.Point (mappingSpace M X U)) :
    { chosen : Simplicial.Map Simplicial.Point ((testDiagram M X d).obj U) //
      chosen.thenMap ((testProjection M X d).component U) =
        prefixMap.thenMap ((testTarget M X).component U) } := by
  let desired := prefixMap.thenMap ((testTarget M X).component U)
  let yn := SignatureSimplicialDiagramYoneda.chart U (target M X)
  let eye := SignatureSimplicialDiagramYoneda.read U (target M X)
  let b := atPoint (desired.thenMap yn.inv)
  let i := completedComponentsInverse M X d locality U
  let solved := liftRepresentableOfComponents U (change M X d) (kan (DerivedRoofEntrance.completed M X) U)
    (fun y => ⟨i.inv y, congrFun i.inv_forward y⟩) b
  let chosen : Simplicial.Map Simplicial.Point ((testDiagram M X d).obj U) :=
    ⟨fun _ => (solved.val.component U).apply (C.id U), fun a _ => (solved.val.component U).natural a (C.id U)⟩
  refine ⟨chosen, ?_⟩
  apply Simplicial.Map.ext
  intro n _
  have first := congrArg (fun t => (t.component U).apply (n := n) (C.id U)) solved.property
  exact first.trans (congrArg (fun m => m.apply (n := n) PUnit.unit) (congrArg desired.thenMap yn.inv_forward))

/-- In particular, every literal original prefix point admits a strict
    lift on the entire diagram of marked short-roof tails appended to it. -/
def extendPoint (prefixMap : Simplicial.Map Simplicial.Point (mappingSpace M X U)) :
    TailLift M X U d prefixMap (pointLift M X U d locality prefixMap).val :=
  extend M X U d locality prefixMap (pointLift M X U d locality prefixMap).val
    (pointLift M X U d locality prefixMap).property

/-- An actual moving prefix simplex lifts from any prescribed first
    vertex lift. Its whole translated roof family then extends,
    retaining that vertex strictly. -/
def extendSimplexFromFirst {n : Nat} (stem : (mappingSpace M X U).grade n)
    (initial : ((testDiagram M X d).obj U).grade 0)
    (above : ((testProjection M X d).component U).apply initial =
      ((testTarget M X).component U).apply ((mappingSpace M X U).restrict (constantOrdinal 0) stem)) :
    Σ chosen : ((testDiagram M X d).obj U).grade n,
      { _lift : TailLift M X U d (sample stem) (sample chosen) //
        ((testDiagram M X d).obj U).restrict (constantOrdinal 0) chosen = initial } := by
  let base := ((testTarget M X).component U).apply stem
  have root : ((testProjection M X d).component U).apply initial =
      ((target M X).obj U).restrict (constantOrdinal 0) base :=
    above.trans (((testTarget M X).component U).natural (constantOrdinal 0) stem)
  let lifted := simplexFromFirst ((testProjection M X d).component U) (testFibration M X d U) base initial root
  let chosen := Classical.choose lifted
  have reads := Classical.choose_spec lifted
  have over : (sample chosen).thenMap ((testProjection M X d).component U) =
      (sample stem).thenMap ((testTarget M X).component U) :=
    Simplicial.Map.ext fun t =>
      (((testProjection M X d).component U).natural t.down chosen).trans
        ((congrArg (((target M X).obj U).restrict t.down) reads.1).trans
          (((testTarget M X).component U).natural t.down stem).symm)
  exact ⟨chosen, ⟨extend M X U d locality (sample stem) (sample chosen) over, reads.2⟩⟩

end
end SyntacticCwF.Hammock.PrefixShortLift
