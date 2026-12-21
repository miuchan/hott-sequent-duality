import SyntacticCwFHammockMovingCutCollisions
import SyntacticCwFHammockMovingCutUnitShapes
import SyntacticCwFHammockForwardRoofCharts

namespace SyntacticCwF.Hammock.MovingCutFixedShape

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialBarChange (reindex)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject)
open SignatureCocycleNerveInitiality (constant)
open MovingCutDiagram
open MovingCutUnitShapes (weight shapeImage imageChart imageRead ShapesInjective)

universe u v
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) {U : C.Obj} (f : C.Hom X U)

abbrev fixedCut : Cut (C := C) X := ⟨U, f⟩

private theorem cospanMoveExt {p q : Cospan M X} {a b : CospanMove M X p q}
    (cut : a.cut = b.cut) (apex : a.apex = b.apex) : a = b := by
  cases a
  cases b
  cases cut
  cases apex
  rfl

/-- Insert the fixed forward cut, with all its vertical arrows
    literal identities and the whole original short roof retained. -/
def fixedIndex : Functor (MarkedRoofDiagram.index M U) (cospans M X) where
  obj a := ⟨fixedCut X f, a.apex, a.name, a.marked⟩
  map g := ⟨(cuts M X).id _, g.val.val, g.property, (C.then_id _).trans g.val.property.symm⟩
  map_id _ := rfl
  map_comp _ _ := cospanMoveExt M X ((cuts M X).id_then _).symm rfl

/-- The fixed forward translate as a strict represented diagram in
    the original moving cospan chart. -/
def includeFixed : Transformation (MarkedRoofDiagram.markedRoofs M U) (cospanBar M X) :=
  reindex (fixedIndex M X f) (apexDomains M X)

private theorem fixedObjMono {a b : (MarkedRoofDiagram.index M U).Obj} (same : (fixedIndex M X f).obj a = (fixedIndex M X f).obj b) : a = b := by
  cases a with
  | mk p g pg =>
    cases b with
    | mk q h qh =>
      have apex : p = q := congrArg Cospan.apex same
      cases apex
      have back {r s : Cospan M X} (e : r = s) : HEq r.back s.back := by cases e; rfl
      have reads : g = h := eq_of_heq (back same)
      cases reads
      rfl

private theorem fixedHomHEq {a b a' b' : (MarkedRoofDiagram.index M U).Obj} (left : a = a') (right : b = b')
    (g : (MarkedRoofDiagram.index M U).Hom a b) (h : (MarkedRoofDiagram.index M U).Hom a' b')
    (same : HEq ((fixedIndex M X f).map g) ((fixedIndex M X f).map h)) : HEq g h := by
  cases left
  cases right
  exact heq_of_eq (Subtype.ext (Subtype.ext (congrArg CospanMove.apex (eq_of_heq same))))

private theorem diagramMapHEq {I : SortCategory.{v,v}} {D : SortCategory.{u,u}} {F G : Functor I D} (same : F = G)
    {a b : I.Obj} (g : I.Hom a b) : HEq (F.map g) (G.map g) := by cases same; rfl

theorem fixedShapeInjective : ShapesInjective (fixedIndex M X f) := by
  intro n a b same
  have objects (i : Fin (n+1)) : a.obj i = b.obj i := fixedObjMono M X f (congrArg (fun t => t.obj i) same)
  exact Functor.ext_pointwise objects (fun {_ _} g => fixedHomHEq M X f (objects _) (objects _) _ _ (diagramMapHEq same g))

abbrev fixedShapes : Subobject (weight M X).shapes := shapeImage (fixedIndex M X f) (apexDomains M X)

abbrev fixedChart : Transformation (MarkedRoofDiagram.markedRoofs M U) (restrictTo (weight M X) (fixedShapes M X f)) :=
  imageChart (fixedIndex M X f) (apexDomains M X)

abbrev fixedRead : Transformation (restrictTo (weight M X) (fixedShapes M X f)) (MarkedRoofDiagram.markedRoofs M U) :=
  imageRead (fixedIndex M X f) (apexDomains M X) (fixedShapeInjective M X f)

theorem fixedChart_reads : compose (fixedChart M X f) (intoSubobject (weight M X) (fixedShapes M X f)) = includeFixed M X f := rfl

theorem fixedChart_read : compose (fixedChart M X f) (fixedRead M X f) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  MovingCutUnitShapes.imageChart_read (fixedIndex M X f) (apexDomains M X) (fixedShapeInjective M X f)

theorem fixedRead_chart : compose (fixedRead M X f) (fixedChart M X f) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  MovingCutUnitShapes.imageRead_chart (fixedIndex M X f) (apexDomains M X) (fixedShapeInjective M X f)

abbrev cutChain (n : Nat) := constant (Nerve.ordinal n) (cuts M X) (fixedCut X f)

/-- The complete cut chain is constant, including the original
    identities on every vertical arrow. -/
theorem cut_fixed {n : Nat} (t : Nerve.Simplex (MarkedRoofDiagram.index M U) n) :
    (t.comp (fixedIndex M X f)).comp (forget M X) = cutChain M X f n := rfl

/-- Every indexing shape in the fixed chart projects to the same
    entire constant cut. -/
theorem projected_cut {n : Nat} (q : (weight M X).shapes.grade n) (h : (fixedShapes M X f).holds q) :
    q.comp (forget M X) = cutChain M X f n := by
  obtain ⟨t, same⟩ := h
  exact (congrArg (fun q : Nerve.Simplex (cospans M X) n => q.comp (forget M X)) same).symm.trans (cut_fixed M X f t)

/-- The fixed chart preserves the full old short roof and the actual
    chosen initial arrow, before any width reductions. -/
theorem chart_reads {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M U) Y n) :
    MovingCutCollisions.chart M X (((includeFixed M X f).component Y).apply s) =
    (⟨Column.constant M n U, Column.constantHom M n f, MarkedRoofDiagram.chartRoof M U s⟩ :
      ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) := by
  have front : Column.constantHom M n f = (MovingCutCollisions.chart M X (((includeFixed M X f).component Y).apply s)).initial :=
    Column.hom_ext fun _ => rfl
  exact congrArg (fun g : Column.Hom (Column.constant M n X) (Column.constant M n U) =>
    (⟨Column.constant M n U, g, MarkedRoofDiagram.chartRoof M U s⟩ :
      ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y))) front.symm

/-- The exact original reduced route is the fixed forward arrow
    followed by the whole old short roof, with literal reduction. -/
theorem render_reads {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M U) Y n) :
    ((toHammock M X).component Y).apply (((includeFixed M X f).component Y).apply s) =
      (composition M X U Y).apply ((forward M f).apply PUnit.unit, ((MarkedRoofDiagram.toHammock M U).component Y).apply s) := by
  have word := (MovingCutCollisions.toHammock_chart M X (((includeFixed M X f).component Y).apply s)).trans
    (congrArg (fun q => Word.reduce (ForwardPrefixedRoofs.word (Column.marking M n) q)) (chart_reads M X f s))
  exact word.trans ((congrArg (fun q => (composition M X U Y).apply ((forward M f).apply PUnit.unit, q))
    (MarkedRoofDiagram.toHammock_word M U s)).trans
      (Word.reduce_append (forwardWord M n f) (BackwardForwardWords.word (Column.marking M n) (MarkedRoofDiagram.chartRoof M U s)))).symm

private theorem cutHEq {a b : Cut (C := C) X} (same : a = b) : HEq a.front b.front := by
  cases same
  rfl

/-- Distinct fixed prefixes have disjoint shape charts. This
    recovers the entire chosen prefix from any shared shape. -/
theorem prefix_eq_of_shapes {V : C.Obj} (g : C.Hom X V) {n : Nat} (q : (weight M X).shapes.grade n)
    (hf : (fixedShapes M X f).holds q) (hg : (fixedShapes M X g).holds q) : U = V ∧ HEq f g := by
  have cutsHere : fixedCut X f = fixedCut X g := congrArg (fun t => t.obj 0)
    ((projected_cut M X f q hf).symm.trans (projected_cut M X g q hg))
  exact ⟨congrArg Cut.obj cutsHere, cutHEq X cutsHere⟩

/-- A literally nonunit fixed prefix cannot lie in the initial
    identity chart in any degree. -/
theorem initial_disjoint (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f)
    {n : Nat} (q : (weight M X).shapes.grade n) (hf : (fixedShapes M X f).holds q) :
    ¬ (MovingCutUnitShapes.initialShapes M X).holds q := by
  rintro ⟨names, same⟩
  have identity : q.comp (forget M X) = cutChain M X (C.id X) n :=
    congrArg (fun t : Nerve.Simplex (cospans M X) n => t.comp (forget M X)) same.symm
  have reads : fixedCut X f = fixedCut X (C.id X) := congrArg (fun t => t.obj 0) ((projected_cut M X f q hf).symm.trans identity)
  exact nonunit ⟨(congrArg Cut.obj reads).symm, cutHEq X reads⟩

/-- The original identity denominator at the specified fixed cut,
    with every vertical refinement the literal identity. -/
def overlapChain (n : Nat) : (weight M X).shapes.grade n :=
  constant (Nerve.ordinal n) (cospans M X) ((identityTail M X).obj (fixedCut X f))

/-- The exact overlap of a fixed prefix and the tail-unit image is
    the original identity denominator at that prefix, in every grade. -/
theorem tail_intersection_iff {n : Nat} (q : (weight M X).shapes.grade n) :
    (fixedShapes M X f).holds q ∧ (MovingCutRestriction.identityShapes M X).holds q ↔ q = overlapChain M X f n := by
  constructor
  · rintro ⟨hf, t, same⟩
    have readTail : t = cutChain M X f n :=
      (congrArg (fun t : Nerve.Simplex (cospans M X) n => t.comp (forget M X)) same).trans (projected_cut M X f q hf)
    exact same.symm.trans (congrArg (fun t => t.comp (identityTail M X)) readTail)
  · intro same
    cases same
    exact ⟨⟨constant (Nerve.ordinal n) (MarkedRoofDiagram.index M U) (MarkedRoofDiagram.identityDenominator M U).obj, rfl⟩,
      ⟨cutChain M X f n, rfl⟩⟩

/-- The original represented summand at the fixed forward cut. -/
def cutSummand : Transformation (homDiagram U) (cutBar M X) :=
  SignatureSimplicialBarMapping.summandAt (cutDomains M X) (fixedCut X f)

/-- The fixed chart's identity graph and the fixed cut summand name
    exactly the same original moving cospan simplex. -/
theorem overlap_identity : compose (MarkedRoofDiagram.graph M U) (includeFixed M X f) =
    compose (cutSummand M X f) (includeIdentity M X) := rfl

/-- The strict inverse chart coordinates over an overlap are the
    same original represented arrow out of the fixed cut, read as
    an identity roof and as a cut summand. -/
theorem overlap_coordinates (Y : C.Obj) {n : Nat}
    (x : (SignatureSimplicialRepresentableWeight.space (weight M X) Y).grade n)
    (inFixed : (fixedShapes M X f).holds x.1) (inTail : (MovingCutRestriction.identityShapes M X).holds x.1) :
    ∃ g : C.Hom U Y,
      ((fixedRead M X f).component Y).apply (n := n) ⟨x, inFixed⟩ = ((MarkedRoofDiagram.graph M U).component Y).apply g ∧
      ((MovingCutUnitShapes.tailRead M X).component Y).apply (n := n) ⟨x, inTail⟩ = ((cutSummand M X f).component Y).apply g := by
  rcases x with ⟨shape, appended⟩
  have same := (tail_intersection_iff M X f shape).mp ⟨inFixed, inTail⟩
  cases same
  have first : ((fixedChart M X f).component Y).apply (((MarkedRoofDiagram.graph M U).component Y).apply (n := n) appended) =
      ⟨⟨overlapChain M X f n, appended⟩, inFixed⟩ := Subtype.ext rfl
  have second : ((MovingCutUnitShapes.tailChart M X).component Y).apply (((cutSummand M X f).component Y).apply (n := n) appended) =
      ⟨⟨overlapChain M X f n, appended⟩, inTail⟩ := Subtype.ext rfl
  exact ⟨appended, (congrArg ((fixedRead M X f).component Y).apply first.symm).trans
      (congrArg (fun t => (t.component Y).apply (((MarkedRoofDiagram.graph M U).component Y).apply (n := n) appended)) (fixedChart_read M X f)),
    (congrArg ((MovingCutUnitShapes.tailRead M X).component Y).apply second.symm).trans
      (congrArg (fun t => (t.component Y).apply (((cutSummand M X f).component Y).apply (n := n) appended)) (MovingCutUnitShapes.tailChart_read M X))⟩


/-- Routing through the fixed moving chart agrees with the old
    fixed-forward translate as an entire natural transformation. -/
theorem route_reads (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    compose (includeFixed M X f) (toHammock M X) = ForwardRoofCharts.route M X (.prefixed U f nonunit) :=
  transformation_ext fun _ => Simplicial.Map.ext fun s => render_reads M X f s

private def readOldRoof {Y : C.Obj} {n : Nat}
    (r : BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n U) (Column.constant M n Y)) :
    Simplex (MarkedRoofDiagram.domains M U) Y n := by
  let s : Nerve.Simplex (MarkedRoofDiagram.index M U) n :=
    { obj i := ⟨r.apex.diagram.obj i, r.back.val.component i, r.back.property i⟩
      map e := ⟨⟨r.apex.diagram.map e, (r.back.val.natural e).trans (C.then_id _)⟩, r.apex.marked e⟩
      map_id i := Subtype.ext (Subtype.ext (r.apex.diagram.map_id i))
      map_comp e h := Subtype.ext (Subtype.ext (r.apex.diagram.map_comp e h)) }
  exact ⟨s, r.forward.component (Fin.last n)⟩

private theorem readFixedColumns {Y : C.Obj} {n : Nat}
    (s : ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y))
    (same : s.cut = Column.constant M n U) (front : HEq s.initial (Column.constantHom M n f)) :
    ∃ t : Simplex (MarkedRoofDiagram.domains M U) Y n,
      MovingCutCollisions.readChart M X s = ((includeFixed M X f).component Y).apply t := by
  obtain ⟨cut, forward, roof⟩ := s
  change cut = Column.constant M n U at same
  subst cut
  have fixed : forward = Column.constantHom M n f := eq_of_heq front
  subst forward
  exact ⟨readOldRoof M roof, rfl⟩

private theorem applyHEq {I : Sort _} {T : I → Sort _} (g : (x : I) → T x) {p q : I} (same : p = q) : HEq (g p) (g q) := by
  cases same
  rfl

/-- Conversely, any original moving cospan shape whose entire cut
    chain is the designated constant cut lies in the fixed chart. -/
theorem shape_iff_cut_fixed {n : Nat} (q : (weight M X).shapes.grade n) :
    (fixedShapes M X f).holds q ↔ q.comp (forget M X) = cutChain M X f n := by
  refine ⟨projected_cut M X f q, fun same => ?_⟩
  let name : Simplex (apexDomains M X) ((apexDomains M X).obj (q.obj (Fin.last n))) n := ⟨q, C.id _⟩
  let raw := MovingCutCollisions.chart M X name
  have cutRead : raw.cut = Column.constant M n U := Column.ext
    (congrArg (fun c : Nerve.Simplex (cuts M X) n => c.comp (cutDomains M X)) same)
  have front : HEq raw.initial (Column.constantHom M n f) :=
    Column.hom_heq rfl cutRead (fun i => applyHEq (fun c : Nerve.Simplex (cuts M X) n => (c.obj i).front) same)
  obtain ⟨short, reads⟩ := readFixedColumns M X f raw cutRead front
  have nameEq := (MovingCutCollisions.read_chart M X name).symm.trans reads
  exact ⟨short.1, (congrArg Sigma.fst nameEq).symm⟩

end
end SyntacticCwF.Hammock.MovingCutFixedShape
