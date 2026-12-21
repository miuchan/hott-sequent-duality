import SyntacticCwFHammockPrefixShortLift
import SyntacticCwFHammockForwardPrefixedRoofs
import CubicalSignatureSimplicialDiagramChartImages
import CubicalSignatureSimplicialWeightAdjoinZero
import SyntacticCwFHammockCoherentCells

namespace SyntacticCwF.Hammock.ForwardRoofCharts

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialFibrantReduction (nativeRealization)
open MarkedRoofDiagram (markedRoofs domains graph chartRoof chartRoof_graph chartRoof_injective toHammock_word)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject lastSource)
open CoherentSection (zeroExtension)
open CoherentCells (zeroLift weightTarget)
open CoherentSection (testDiagram testProjection testTarget graphLift)
open DerivedRoofEntrance (Entrance)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

/-- Short roofs, or short roofs after a fixed genuine forward column. -/
inductive Chart : Type u where
  | short
  | prefixed (U : C.Obj) (f : C.Hom X U) (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f)

def domain : Chart M X → Diagram.{u,u} C
  | .short => markedRoofs M X
  | .prefixed U _ _ => markedRoofs M U

private def pointName (F : Diagram.{u,u} C) : Transformation F (tensor F Simplicial.Point) :=
  ⟨fun _ => ⟨fun x => (x, PUnit.unit), fun _ _ => rfl⟩, fun _ => rfl⟩

private abbrev H := DerivedRoofEntrance.hammockDiagram M X

private def shiftedRoute {U : C.Obj} (f : C.Hom X U) : Transformation (markedRoofs M U) (H M X) :=
  compose (pointName (markedRoofs M U)) (PrefixShortLift.prepend M (forward M f))

def route (i : Chart M X) : Transformation (domain M X i) (H M X) :=
  match i with
  | .short => MarkedRoofDiagram.toHammock M X
  | .prefixed _ f _ => shiftedRoute M X f

variable (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((SignatureRoofLocalizedRepresentable.roofs M X).map f)))

private def chosenPoint {U : C.Obj} (f : C.Hom X U) : Simplicial.Map Simplicial.Point ((testDiagram M X d).obj U) :=
  ⟨fun _ => ((graphLift M X d).component U).apply f, fun a _ => ((graphLift M X d).component U).natural a f⟩

private theorem chosenPoint_reads {U : C.Obj} (f : C.Hom X U) :
    (chosenPoint M X d f).thenMap ((testProjection M X d).component U) =
      (forward M f).thenMap ((testTarget M X).component U) :=
  Simplicial.Map.ext fun {n} _ =>
    congrArg (fun t => (t.component U).apply (n := n) f) (CoherentSection.graphLift_upper M X d)

private abbrev shiftedChoice {U : C.Obj} (f : C.Hom X U) :=
  PrefixShortLift.extend M X U d locality (forward M f) (chosenPoint M X d f) (chosenPoint_reads M X d f)

private def shiftedLift {U : C.Obj} (f : C.Hom X U) : Transformation (markedRoofs M U) (testDiagram M X d) :=
  compose (pointName (markedRoofs M U)) (shiftedChoice M X d locality f).lift

def chosen (i : Chart M X) : Transformation (domain M X i) (testDiagram M X d) :=
  match i with
  | .short => MarkedRoofDiagram.strictLift M X d
  | .prefixed _ f _ => shiftedLift M X d locality f

include locality in
theorem chosen_over (i : Chart M X) :
    compose (chosen M X d locality i) (testProjection M X d) =
      compose (route M X i) (testTarget M X) := by
  cases i with
  | short => exact MarkedRoofDiagram.strictLift_reads M X d
  | prefixed U f _ =>
    exact congrArg (compose (pointName (markedRoofs M U))) (shiftedChoice M X d locality f).over

private theorem shiftedRoute_graph {U Y : C.Obj} {n : Nat} (f : C.Hom X U) (g : C.Hom U Y) :
    ((shiftedRoute M X f).component Y).apply (((graph M U).component Y).apply (n := n) g) =
      ((MarkedRoofDiagram.toHammock M X).component Y).apply (((graph M X).component Y).apply (C.thenDo f g)) := by
  have right := congrArg (fun h => (h.component Y).apply (n := n) g) (MarkedRoofDiagram.toHammock_graph M U)
  have both := congrArg (fun h => (h.component Y).apply (n := n) (C.thenDo f g)) (MarkedRoofDiagram.toHammock_graph M X)
  exact (congrArg (fun tail => (composition M X U Y).apply ((forward M f).apply PUnit.unit, tail)) right).trans
    ((forward_comp M f g).trans both.symm)

include locality in
private theorem shiftedLift_graph {U Y : C.Obj} {n : Nat} (f : C.Hom X U) (g : C.Hom U Y) :
    ((shiftedLift M X d locality f).component Y).apply (((graph M U).component Y).apply (n := n) g) =
      ((MarkedRoofDiagram.strictLift M X d).component Y).apply (((graph M X).component Y).apply (C.thenDo f g)) := by
  have atGraph := congrArg (fun h => (h.component Y).apply (n := n) (C.thenDo f g))
    (MarkedRoofDiagram.strictLift_graph M X d)
  have moves := congrArg (fun t => t.apply (n := n) f) ((graphLift M X d).natural g)
  exact ((shiftedChoice M X d locality f).readGraph M X U d g PUnit.unit).trans
    (moves.symm.trans atGraph.symm)

include locality in
theorem chosen_prefixed_graph {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) (g : C.Hom U Y) :
    ((chosen M X d locality (.prefixed U f nonunit)).component Y).apply
      (((graph M U).component Y).apply (n := n) g) =
      ((graphLift M X d).component Y).apply (n := n) (C.thenDo f g) :=
  (shiftedLift_graph M X d locality f g).trans
    (congrArg (fun h => (h.component Y).apply (n := n) (C.thenDo f g))
      (MarkedRoofDiagram.strictLift_graph M X d))

private def prefixedWord {U Y : C.Obj} {n : Nat} (f : C.Hom X U) (s : Simplex (domains M U) Y n) :
    ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  ⟨Column.constant M n U, Column.constantHom M n f, chartRoof M U s⟩

private theorem shiftedRoute_reads {U Y : C.Obj} {n : Nat} (f : C.Hom X U) (s : Simplex (domains M U) Y n) :
    ((shiftedRoute M X f).component Y).apply s =
      Word.reduce (ForwardPrefixedRoofs.word (Column.marking M n) (prefixedWord M X f s)) :=
  (congrArg (fun tail => (composition M X U Y).apply ((forward M f).apply PUnit.unit, tail))
    (toHammock_word M U s)).trans
      (Word.reduce_append (forwardWord M n f) (BackwardForwardWords.word (Column.marking M n) (chartRoof M U s)))

private theorem nonunitAt {U : C.Obj} {n : Nat} (f : C.Hom X U) (unit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    ¬ Edge.IsUnit (M := Column.marking M n) (d := .forward) (Column.constantHom M n f) := by
  intro h
  obtain ⟨obj, arrow⟩ := h
  have eq : X = U := congrArg (fun c => c.diagram.obj (Fin.last n)) obj
  subst U
  have same := congrArg (fun t => t.component (Fin.last n)) (eq_of_heq arrow)
  exact unit ⟨rfl, heq_of_eq same⟩

private theorem readPrefixed {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) (s : Simplex (domains M U) Y n)
    (genuine : ¬ (chartRoof M U s).back.IsUnit) :
    ForwardPrefixedRoofs.read (Column.marking M n) (((shiftedRoute M X f).component Y).apply s).val =
      some (prefixedWord M X f s) :=
  (congrArg (fun w : Grade M n X Y => ForwardPrefixedRoofs.read (Column.marking M n) w.val)
    (shiftedRoute_reads M X f s)).trans (ForwardPrefixedRoofs.read_reduce _ _ (nonunitAt M X f nonunit) genuine)

private theorem readShort {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    ForwardPrefixedRoofs.read (Column.marking M n) (((MarkedRoofDiagram.toHammock M X).component Y).apply s).val = none :=
  (congrArg (fun w : Grade M n X Y => ForwardPrefixedRoofs.read (Column.marking M n) w.val)
    (toHammock_word M X s)).trans (ForwardPrefixedRoofs.read_short _ _)

private theorem prefixedEquality {U V Y : C.Obj} {n : Nat} {f : C.Hom X U} {g : C.Hom X V}
    {s : Simplex (domains M U) Y n} {t : Simplex (domains M V) Y n}
    (same : prefixedWord M X f s = prefixedWord M X g t) : HEq f g ∧ HEq s t := by
  have equal : U = V := congrArg (fun x => x.cut.diagram.obj (Fin.last n)) same
  subst V
  have first {a b : ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)}
      (eq : a = b) : HEq a.initial b.initial := by
    cases eq
    rfl
  have last {a b : ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)}
      (eq : a = b) : HEq a.roof b.roof := by
    cases eq
    rfl
  have arrows : Column.constantHom M n f = Column.constantHom M n g := eq_of_heq (first same)
  have roofs : chartRoof M U s = chartRoof M U t := eq_of_heq (last same)
  exact ⟨heq_of_eq (congrArg (fun h => h.component (Fin.last n)) arrows), heq_of_eq (chartRoof_injective M U Y n roofs)⟩

include locality in
private theorem shortShift_agrees {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f)
    (a : Simplex (domains M X) Y n) (b : Simplex (domains M U) Y n)
    (same : ((MarkedRoofDiagram.toHammock M X).component Y).apply a = ((shiftedRoute M X f).component Y).apply b) :
    ((MarkedRoofDiagram.strictLift M X d).component Y).apply a = ((shiftedLift M X d locality f).component Y).apply b := by
  classical
  by_cases identity : (chartRoof M U b).back.IsUnit
  · obtain ⟨g, reads⟩ := MarkedRoofDiagram.isGraphOfUnitBack M U b identity
    subst b
    have exactName := MarkedRoofDiagram.toHammock_mono M X Y n (same.trans (shiftedRoute_graph M X f g))
    rw [exactName]
    exact (shiftedLift_graph M X d locality f g).symm
  · have comparison := congrArg (fun w : Grade M n X Y => ForwardPrefixedRoofs.read (Column.marking M n) w.val) same
    rw [readShort M X a, readPrefixed M X f nonunit b identity] at comparison
    cases comparison

include locality in
private theorem chosen_agrees : SignatureSimplicialDiagramChartImages.Agree (route M X) (chosen M X d locality) := by
  classical
  intro Y n i j a b same
  cases i with
  | short =>
    cases j with
    | short =>
      have names := MarkedRoofDiagram.toHammock_mono M X Y n same
      exact congrArg ((MarkedRoofDiagram.strictLift M X d).component Y).apply names
    | prefixed U f nonunit => exact shortShift_agrees M X d locality f nonunit a b same
  | prefixed U f first =>
    cases j with
    | short => exact (shortShift_agrees M X d locality f first b a same.symm).symm
    | prefixed V g second =>
      change ((shiftedRoute M X f).component Y).apply a = ((shiftedRoute M X g).component Y).apply b at same
      by_cases aUnit : (chartRoof M U a).back.IsUnit
      · obtain ⟨h, reads⟩ := MarkedRoofDiagram.isGraphOfUnitBack M U a aUnit
        subst a
        exact (shiftedLift_graph M X d locality f h).trans
          (shortShift_agrees M X d locality g second (((graph M X).component Y).apply (C.thenDo f h)) b
            ((shiftedRoute_graph M X f h).symm.trans same))
      · by_cases bUnit : (chartRoof M V b).back.IsUnit
        · obtain ⟨h, reads⟩ := MarkedRoofDiagram.isGraphOfUnitBack M V b bUnit
          subst b
          exact (shortShift_agrees M X d locality f first (((graph M X).component Y).apply (C.thenDo g h)) a
            ((shiftedRoute_graph M X g h).symm.trans same.symm)).symm.trans (shiftedLift_graph M X d locality g h).symm
        · have comparison := congrArg (fun w : Grade M n X Y => ForwardPrefixedRoofs.read (Column.marking M n) w.val) same
          rw [readPrefixed M X f first a aUnit, readPrefixed M X g second b bUnit] at comparison
          have shapes := Option.some.inj comparison
          have equal : U = V := congrArg (fun x => x.cut.diagram.obj (Fin.last n)) shapes
          subst V
          obtain ⟨arrow, roof⟩ := prefixedEquality M X shapes
          cases eq_of_heq arrow
          cases eq_of_heq roof
          rfl

/-- The actual union of original short roofs and all their fixed
    forward-prefix translates. -/
abbrev extended := SignatureSimplicialDiagramChartImages.image (route M X)

abbrev includeExtended := SignatureSimplicialDiagramChartImages.includeImage (route M X)

/-- The entire union carries a single strict lift of the named
    projection. Overlaps are checked on the actual reduced words,
    including when the first forward leg fuses after a backward
    identity is deleted. -/
def lift : Transformation (extended M X) (testDiagram M X d) :=
  SignatureSimplicialDiagramChartImages.glue (route M X) (chosen M X d locality) (chosen_agrees M X d locality)

include locality in
theorem lift_over : compose (lift M X d locality) (testProjection M X d) =
    compose (includeExtended M X) (testTarget M X) :=
  SignatureSimplicialDiagramChartImages.glue_over (route M X) (chosen M X d locality)
    (chosen_agrees M X d locality) (testProjection M X d) (testTarget M X) (chosen_over M X d locality)

include locality in
theorem lift_chosen (i : Chart M X) :
    compose (SignatureSimplicialDiagramChartImages.intoImage (route M X) i)
        (lift M X d locality) = chosen M X d locality i :=
  SignatureSimplicialDiagramChartImages.glue_reads (route M X) (chosen M X d locality)
    (chosen_agrees M X d locality) i

include locality in
theorem lift_short :
    compose (SignatureSimplicialDiagramChartImages.intoImage (route M X) (.short : Chart M X))
        (lift M X d locality) = MarkedRoofDiagram.strictLift M X d :=
  lift_chosen M X d locality .short

private abbrev W := RepresentableWeight.weight M X

private abbrev middleEnd {U : C.Obj} {n : Nat} (chain : Nerve.Simplex (MarkedRoofDiagram.index M U) n) :=
  (domains M U).obj (chain.obj (Fin.last n))

private abbrev head {U : C.Obj} {n : Nat} (chain : Nerve.Simplex (MarkedRoofDiagram.index M U) n) :=
  chartRoof M U (⟨chain, C.id (middleEnd M chain)⟩ : Simplex (domains M U) (middleEnd M chain) n)

private def taggedPrefix {U : C.Obj} {n : Nat} (f : C.Hom X U) (nu : ¬ Edge.IsUnit (M := M) (d := .forward) f)
    (chain : Nerve.Simplex (MarkedRoofDiagram.index M U) n) (genuine : ¬ (head M chain).back.IsUnit) :
    (W M X).shapes.grade n :=
  let first : Edge (Column.marking M n) .forward (Column.constant M n X) (Column.constant M n U) :=
    Column.constantHom M n f
  let b := (head M chain).back
  let tail := Word.cons .backward b (.nil _)
  ⟨(head M chain).apex, ⟨⟨.cons .forward first tail,
    (Word.cons_reduced (d := .forward) first tail).mpr
      ⟨nonunitAt M X f nu, fun impossible => Direction.noConfusion impossible,
        (Word.cons_reduced (d := .backward) b (.nil _)).mpr ⟨genuine, True.intro, Word.nil_reduced _⟩⟩⟩,
    fun impossible => by
      change some Direction.backward = some Direction.forward at impossible
      exact Direction.noConfusion (Option.some.inj impossible)⟩⟩

private theorem taggedPrefix_reads {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (nu : ¬ Edge.IsUnit (M := M) (d := .forward) f) (s : Simplex (domains M U) Y n)
    (genuine : ¬ (head M s.1).back.IsUnit) :
    ((shiftedRoute M X f).component Y).apply s =
      RepresentableDegrees.write M X ⟨taggedPrefix M X f nu s.1 genuine, s.2⟩ :=
  shiftedRoute_reads M X f s

/-- This chart has either a short prefix, or an initial constant
    forward arrow followed by a genuinely nonunit backward column. -/
def retained {n : Nat} (q : (W M X).shapes.grade n) : Prop :=
  (MarkedRoofDiagram.shortShapes M X).holds q ∨
    ∃ (U : C.Obj) (f : C.Hom X U) (nu : ¬ Edge.IsUnit (M := M) (d := .forward) f)
      (chain : Nerve.Simplex (MarkedRoofDiagram.index M U) n)
      (genuine : ¬ (head M chain).back.IsUnit), taggedPrefix M X f nu chain genuine = q

private theorem retainedOfShort {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    retained M X (RepresentableDegrees.read M X (((MarkedRoofDiagram.toHammock M X).component Y).apply s)).1 :=
  Or.inl ⟨s.1, (congrArg Sigma.fst (MarkedRoofDiagram.toHammock_read M X s)).symm⟩

theorem retained_of_name {Y : C.Obj} {n : Nat} (i : Chart M X) (x : ((domain M X i).obj Y).grade n) :
    retained M X (RepresentableDegrees.read M X (((route M X i).component Y).apply x)).1 := by
  classical
  cases i with
  | short => exact retainedOfShort M X x
  | prefixed U f nu =>
    change Simplex (domains M U) Y n at x
    by_cases genuine : (chartRoof M U x).back.IsUnit
    · obtain ⟨h, reads⟩ := MarkedRoofDiagram.isGraphOfUnitBack M U x genuine
      have toShort := (congrArg ((shiftedRoute M X f).component Y).apply reads).trans (shiftedRoute_graph M X f h)
      exact (congrArg (fun z => (RepresentableDegrees.read M X z).1) toShort).symm ▸
        retainedOfShort M X (((graph M X).component Y).apply (C.thenDo f h))
    · exact Or.inr ⟨U, f, nu, x.1, genuine,
        (congrArg Sigma.fst ((congrArg (RepresentableDegrees.read M X) (taggedPrefix_reads M X f nu x genuine)).trans
          (RepresentableDegrees.read_write M X _))).symm⟩

private theorem write_retained {Y : C.Obj} {n : Nat} (x : RepresentableDegrees.Names M X Y n)
    (has : retained M X x.1) :
    ∃ i : Chart M X, ∃ y : ((domain M X i).obj Y).grade n,
      ((route M X i).component Y).apply y = RepresentableDegrees.write M X x := by
  obtain ⟨q, f⟩ := x
  obtain short | ⟨U, g, nu, chain, genuine, same⟩ := has
  · obtain ⟨chain, same⟩ := short
    change MarkedRoofDiagram.roofPrefix M X chain = q at same
    subst q
    let roof : Simplex (domains M X) Y n := ⟨chain, f⟩
    exact ⟨.short, roof, (RepresentableDegrees.write_read M X _).symm.trans
      (congrArg (RepresentableDegrees.write M X) (MarkedRoofDiagram.toHammock_read M X roof))⟩
  · change taggedPrefix M X g nu chain genuine = q at same
    subst q
    exact ⟨.prefixed U g nu, ⟨chain, f⟩, taggedPrefix_reads M X g nu ⟨chain, f⟩ genuine⟩

/-- The expanded chart is a shape subobject, independent of the last
    ordinary right arrow. -/
def shapes : Subobject (W M X).shapes where
  holds := retained M X
  restrict a q h := by
    let home := lastSource (W M X) q
    let pair : RepresentableDegrees.Names M X home _ := ⟨q, C.id home⟩
    obtain ⟨i, x, same⟩ := write_retained M X pair h
    have reads := congrArg (fun z => (RepresentableDegrees.read M X z).1)
      (((route M X i).component _).natural a x)
    have prefixAtHome : (RepresentableDegrees.read M X (RepresentableDegrees.write M X pair)).1 = q :=
      congrArg Sigma.fst (RepresentableDegrees.read_write M X pair)
    have shifted := (congrArg (fun z => (RepresentableDegrees.read M X ((restriction M a).map z)).1) same).trans
      ((congrArg Sigma.fst (RepresentableDegrees.read_restrict M X a (RepresentableDegrees.write M X pair))).trans
        (congrArg (fun g => (RepresentableDegrees.restrictedGenerator M X a g).1) prefixAtHome))
    have agrees : (RepresentableDegrees.read M X (((route M X i).component home).apply
        (((domain M X i).obj home).restrict a x))).1 = (W M X).shapes.restrict a q := reads.trans shifted
    exact agrees ▸ retained_of_name M X i (((domain M X i).obj home).restrict a x)

private abbrev unchart :=
  reverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X)

/-- Name the expanded chart with the original arbitrary represented
    arrows, before forgetting its shape predicate. -/
def fromWeight : Transformation (restrictTo (W M X) (shapes M X)) (extended M X) where
  component Y := ⟨fun x => ⟨((unchart M X).component Y).apply x.val, write_retained M X x.val x.property⟩,
    fun a x => Subtype.ext (((unchart M X).component Y).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) ((unchart M X).natural f))

private abbrev liftedWeight := compose (fromWeight M X) (lift M X d locality)

private theorem liftedWeight_over :
    compose (liftedWeight M X d locality) (testProjection M X d) =
      compose (intoSubobject (W M X) (shapes M X)) (weightTarget M X) :=
  congrArg (compose (fromWeight M X)) (lift_over M X d locality)

/-- The whole expanded chart and the entire zero skeleton now carry
    one strict lift with exact target. -/
def liftWithZero :=
  SignatureSimplicialWeightAdjoinZero.adjoinZero (W M X) (shapes M X) (testProjection M X d) (weightTarget M X)
    (liftedWeight M X d locality) (liftedWeight_over M X d locality)
    (CoherentCells.zeroLift M X d (zeroExtension M X d locality))

private abbrev routedGraph := compose (graph M X) (route M X .short)

def graphInWeight : Transformation (homDiagram X) (restrictTo (W M X) (shapes M X)) where
  component Y := ⟨fun f => ⟨((RepresentableWeight.comparison M X).component Y).apply ((routedGraph M X).component Y |>.apply f),
    retained_of_name M X .short (((graph M X).component Y).apply f)⟩,
    fun a f => Subtype.ext (((compose (routedGraph M X) (RepresentableWeight.comparison M X)).component Y).natural a f)⟩
  natural f := Simplicial.Map.ext fun a => Subtype.ext
    (congrArg (fun t => t.apply a) ((compose (routedGraph M X) (RepresentableWeight.comparison M X)).natural f))

theorem fromWeight_graph :
    compose (graphInWeight M X) (fromWeight M X) =
      compose (graph M X) (SignatureSimplicialDiagramChartImages.intoImage (route M X) .short) :=
  SignatureSimplicialDiagramMapping.transformation_ext fun Y => Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun f => f.apply (((routedGraph M X).component Y).apply x))
      (RepresentableWeight.chartInverse M X Y).forward_inv)

include locality in
/-- The enlarged relative seed extends exactly the chosen original
    forward graph, with its full prescribed path in every degree. -/
theorem liftWithZero_graph :
    compose (compose (graphInWeight M X)
        (SignatureSimplicialWeightUnion.includeLeft (W M X) (shapes M X)
          (SignatureSimplicialWeightSkeleta.skeleton (W M X) 1))) (liftWithZero M X d locality).val =
      graphLift M X d :=
  (congrArg (compose (graphInWeight M X)) (liftWithZero M X d locality).property.1).trans
    ((congrArg (fun t => compose t (lift M X d locality)) (fromWeight_graph M X)).trans
      ((congrArg (compose (graph M X)) (lift_short M X d locality)).trans
        (MarkedRoofDiagram.strictLift_graph M X d)))

end
end SyntacticCwF.Hammock.ForwardRoofCharts
