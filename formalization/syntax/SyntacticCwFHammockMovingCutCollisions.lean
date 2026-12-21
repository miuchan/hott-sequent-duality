import SyntacticCwFHammockMovingCutDiagram
import SyntacticCwFHammockForwardPrefixedRoofs
import CubicalSignatureSimplicialDiagramChartImages

namespace SyntacticCwF.Hammock.MovingCutCollisions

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
open MovingCutDiagram
open RepresentableDegrees (nameLast nameLast_reads)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)
local infixr:70 " ≫ " => C.thenDo

private abbrev Name (Y : C.Obj) (n : Nat) := Simplex (apexDomains M X) Y n
private abbrev Shape (Y : C.Obj) (n : Nat) := ForwardPrefixedRoofs.Shape (Column.marking M n)
  (Column.constant M n X) (Column.constant M n Y)

private def cutColumn {n : Nat} (s : Nerve.Simplex (cospans M X) n) : Column M n :=
  ⟨s.comp ((forget M X).comp (cutDomains M X)), fun f => (s.map f).cut.marked⟩
private def apexColumn {n : Nat} (s : Nerve.Simplex (cospans M X) n) : Column M n :=
  ⟨s.comp (apexDomains M X), fun f => (s.map f).marked⟩

/-- The three original columns of a moving cospan name, before any
    horizontal units have been removed. -/
def chart {Y : C.Obj} {n : Nat} (s : Name M X Y n) : Shape M X Y n where
  cut := cutColumn M X s.1
  initial := ⟨fun i => (s.1.obj i).cut.front, fun f => (C.id_then _).trans (CospanMove.cut (s.1.map f)).reads.symm⟩
  roof := ⟨apexColumn M X s.1,
    ⟨⟨fun i => (s.1.obj i).back, fun f => (s.1.map f).square.symm⟩, fun i => (s.1.obj i).marked⟩,
    nameLast M s.2⟩

/-- The public route is reduction of the literal three-column chart. -/
theorem toHammock_chart {Y : C.Obj} {n : Nat} (s : Name M X Y n) :
    ((toHammock M X).component Y).apply s = Word.reduce (ForwardPrefixedRoofs.word (Column.marking M n) (chart M X s)) := rfl

private theorem cutMoveExt {a b : Cut (C := C) X} {f g : CutMove M X a b} (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases same
  rfl

private theorem cospanMoveExt {a b : Cospan M X} {f g : CospanMove M X a b}
    (cut : f.cut = g.cut) (apex : f.apex = g.apex) : f = g := by
  cases f
  cases g
  cases cut
  cases apex
  rfl

private def readCut {n : Nat} (A : Column M n) (f : Column.Hom (Column.constant M n X) A) : Nerve.Simplex (cuts M X) n where
  obj i := ⟨A.diagram.obj i, f.component i⟩
  map e := ⟨A.diagram.map e, A.marked e, (f.natural e).symm.trans (C.id_then _)⟩
  map_id i := cutMoveExt M X (A.diagram.map_id i)
  map_comp e h := cutMoveExt M X (A.diagram.map_comp e h)

/-- Recover all objects, squares and marked vertical components of
    the original cospan, and the final represented arrow, by reading
    the three raw columns. -/
def readChart {Y : C.Obj} {n : Nat} (r : Shape M X Y n) : Name M X Y n := by
  let cut := readCut M X r.cut r.initial
  let roof := r.roof
  let s : Nerve.Simplex (cospans M X) n :=
    { obj i := ⟨cut.obj i, roof.apex.diagram.obj i, roof.back.val.component i, roof.back.property i⟩
      map f := ⟨cut.map f, roof.apex.diagram.map f, roof.apex.marked f, (roof.back.val.natural f).symm⟩
      map_id i := cospanMoveExt M X (cut.map_id i) (roof.apex.diagram.map_id i)
      map_comp f g := cospanMoveExt M X (cut.map_comp f g) (roof.apex.diagram.map_comp f g) }
  exact ⟨s, roof.forward.component (Fin.last n)⟩

theorem read_chart {Y : C.Obj} {n : Nat} (s : Name M X Y n) : readChart M X (chart M X s) = s :=
  Sigma.ext rfl (heq_of_eq (nameLast_reads M (A := apexColumn M X s.1) s.2))

theorem chart_mono {Y : C.Obj} {n : Nat} : Function.Injective (chart M X (Y := Y) (n := n)) :=
  fun {a b} same => (read_chart M X a).symm.trans ((congrArg (readChart M X) same).trans (read_chart M X b))

private def readShort {Y : C.Obj} {n : Nat}
    (r : BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    Simplex (MarkedRoofDiagram.domains M X) Y n := by
  let s : Nerve.Simplex (MarkedRoofDiagram.index M X) n :=
    { obj i := ⟨r.apex.diagram.obj i, r.back.val.component i, r.back.property i⟩
      map e := ⟨⟨r.apex.diagram.map e, (r.back.val.natural e).trans (C.then_id _)⟩, r.apex.marked e⟩
      map_id i := Subtype.ext (Subtype.ext (r.apex.diagram.map_id i))
      map_comp e h := Subtype.ext (Subtype.ext (r.apex.diagram.map_comp e h)) }
  exact ⟨s, r.forward.component (Fin.last n)⟩

/-- A literal identity initial column is exactly a name from the
    original short chart, retaining every backward and final arrow. -/
theorem initial_of_unit {Y : C.Obj} {n : Nat} (s : Name M X Y n)
    (unit : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X s).initial) :
    ∃ short : Simplex (MarkedRoofDiagram.domains M X) Y n, s = ((includeInitialIdentity M X).component Y).apply short := by
  have raw (r : Shape M X Y n) (unit : Edge.IsUnit (M := Column.marking M n) (d := .forward) r.initial) :
      ∃ short : Simplex (MarkedRoofDiagram.domains M X) Y n,
        readChart M X r = ((includeInitialIdentity M X).component Y).apply short := by
    obtain ⟨cut, forward, roof⟩ := r
    obtain ⟨same, arrow⟩ := unit
    change Column.constant M n X = cut at same
    subst cut
    have exactFront : forward = Column.identity (Column.constant M n X) := eq_of_heq arrow
    subst forward
    exact ⟨readShort M X roof, rfl⟩
  obtain ⟨t, same⟩ := raw (chart M X s) unit
  exact ⟨t, (read_chart M X s).symm.trans same⟩

/-- A literal identity backward column is exactly a name from the
    original moving identity-tail chart. -/
theorem tail_of_unit {Y : C.Obj} {n : Nat} (s : Name M X Y n) (unit : (chart M X s).roof.back.IsUnit) :
    ∃ tail : Simplex (cutDomains M X) Y n, s = ((includeIdentity M X).component Y).apply tail := by
  have raw (r : Shape M X Y n) (unit : r.roof.back.IsUnit) :
      ∃ tail : Simplex (cutDomains M X) Y n, readChart M X r = ((includeIdentity M X).component Y).apply tail := by
    obtain ⟨cut, forward, apex, backward, final⟩ := r
    obtain ⟨same, arrow⟩ := unit
    change cut = apex at same
    subst apex
    have exactBack : backward = Edge.identity (Column.marking M n) .backward cut := eq_of_heq arrow
    subst backward
    exact ⟨⟨readCut M X cut forward, final.component (Fin.last n)⟩, rfl⟩
  obtain ⟨t, same⟩ := raw (chart M X s) unit
  exact ⟨t, (read_chart M X s).symm.trans same⟩

/-- Conversely the whole backward column on the identity-tail chart
    is a literal identity at every moving cut. -/
theorem unit_of_tail {Y : C.Obj} {n : Nat} (t : Simplex (cutDomains M X) Y n) :
    (chart M X (((includeIdentity M X).component Y).apply t)).roof.back.IsUnit := ⟨rfl, HEq.rfl⟩


private abbrev render {Y : C.Obj} {n : Nat} (s : Name M X Y n) := ((toHammock M X).component Y).apply s
private abbrev shortRender {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M X) Y n) :=
  ((MarkedRoofDiagram.toHammock M X).component Y).apply s
private abbrev tailName {Y : C.Obj} {n : Nat} (s : Simplex (cutDomains M X) Y n) :=
  ((includeIdentity M X).component Y).apply s
private abbrev shortName {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M X) Y n) :=
  ((includeInitialIdentity M X).component Y).apply s
private abbrev cutValue {Y : C.Obj} {n : Nat} (s : Simplex (cutDomains M X) Y n) := ((cutRead M X).component Y).apply s
private abbrev graphName {Y : C.Obj} (n : Nat) (f : C.Hom X Y) := ((MarkedRoofDiagram.graph M X).component Y).apply (n := n) f

private theorem render_tail {Y : C.Obj} {n : Nat} (s : Simplex (cutDomains M X) Y n) :
    render M X (tailName M X s) = ((RepresentableWeight.forwardGraph M X).component Y).apply (cutValue M X s) :=
  congrArg (fun t => (t.component Y).apply s) (includeIdentity_hammock M X)
private theorem render_short {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M X) Y n) :
    render M X (shortName M X s) = shortRender M X s :=
  congrArg (fun t => (t.component Y).apply s) (includeInitialIdentity_hammock M X)
private theorem render_graph {Y : C.Obj} (n : Nat) (f : C.Hom X Y) :
    shortRender M X (graphName M X n f) = ((RepresentableWeight.forwardGraph M X).component Y).apply (n := n) f :=
  congrArg (fun t => (t.component Y).apply (n := n) f) (MarkedRoofDiagram.toHammock_graph M X)
private theorem short_graph_as_tail {Y : C.Obj} (n : Nat) (f : C.Hom X Y) :
    shortName M X (graphName M X n f) = tailName M X (((cutIdentity M X).component Y).apply (n := n) f) :=
  congrArg (fun t => (t.component Y).apply (n := n) f) (bothIdentity M X)
private theorem tail_graph_reads {Y : C.Obj} (n : Nat) (f : C.Hom X Y) :
    cutValue M X (((cutIdentity M X).component Y).apply (n := n) f) = f :=
  congrArg (fun t => (t.component Y).apply (n := n) f) (cutIdentity_reads M X)

private theorem forward_mono (Y : C.Obj) (n : Nat) :
    Function.Injective (((RepresentableWeight.forwardGraph M X).component Y).apply (n := n)) := by
  intro f g same
  have names := MarkedRoofDiagram.toHammock_mono M X Y n ((render_graph M X n f).trans (same.trans (render_graph M X n g).symm))
  injection names with _ sameArrow

private abbrev readReduced {Y : C.Obj} {n : Nat} (r : Grade M n X Y) := ForwardPrefixedRoofs.read (Column.marking M n) r.val

/-- When both the front and the back are nonunit, the original
    three columns are recovered exactly from the reduced word. -/
theorem read_genuine {Y : C.Obj} {n : Nat} (s : Name M X Y n)
    (front : ¬ Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X s).initial)
    (back : ¬ (chart M X s).roof.back.IsUnit) : readReduced M X (render M X s) = some (chart M X s) :=
  (congrArg (readReduced M X) (toHammock_chart M X s)).trans (ForwardPrefixedRoofs.read_reduce _ _ front back)

private theorem read_short {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M X) Y n) :
    readReduced M X (shortRender M X s) = none :=
  (congrArg (readReduced M X) (MarkedRoofDiagram.toHammock_word M X s)).trans (ForwardPrefixedRoofs.read_short _ _)
private theorem read_tail {Y : C.Obj} {n : Nat} (s : Simplex (cutDomains M X) Y n) :
    readReduced M X (render M X (tailName M X s)) = none :=
  (congrArg (readReduced M X) ((render_tail M X s).trans (render_graph M X n (cutValue M X s)).symm)).trans
    (read_short M X (graphName M X n (cutValue M X s)))

/-- The tail chart is the only source of nontrivial collisions:
    names on it agree precisely through their exact forward composite. -/
abbrev TailCollision {Y : C.Obj} {n : Nat} (s t : Name M X Y n) :=
  ∃ a b : Simplex (cutDomains M X) Y n, s = tailName M X a ∧ t = tailName M X b ∧ cutValue M X a = cutValue M X b

private theorem collision_with_tail {Y : C.Obj} {n : Nat} (a : Simplex (cutDomains M X) Y n) (t : Name M X Y n)
    (same : render M X (tailName M X a) = render M X t) :
    ∃ b : Simplex (cutDomains M X) Y n, t = tailName M X b ∧ cutValue M X a = cutValue M X b := by
  classical
  by_cases back : (chart M X t).roof.back.IsUnit
  · obtain ⟨b, rfl⟩ := tail_of_unit M X t back
    exact ⟨b, rfl, forward_mono M X Y n ((render_tail M X a).symm.trans (same.trans (render_tail M X b)))⟩
  by_cases front : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X t).initial
  · obtain ⟨b, rfl⟩ := initial_of_unit M X t front
    let f := cutValue M X a
    have roofs : b = graphName M X n f := MarkedRoofDiagram.toHammock_mono M X Y n
      ((render_short M X b).symm.trans (same.symm.trans ((render_tail M X a).trans (render_graph M X n f).symm)))
    exact ⟨((cutIdentity M X).component Y).apply (n := n) f,
      (congrArg (shortName M X) roofs).trans (short_graph_as_tail M X n f), (tail_graph_reads M X n f).symm⟩
  · have incompatible := (read_tail M X a).symm.trans
      ((congrArg (readReduced M X) same).trans (read_genuine M X t front back))
    cases incompatible

/-- Complete equality classification for actual reduced F--B--F
    words in a single moving chart. No choice of reduced representative
    is involved in either direction. -/
theorem render_collision {Y : C.Obj} {n : Nat} (s t : Name M X Y n) :
    render M X s = render M X t ↔ s = t ∨ TailCollision M X s t := by
  classical
  constructor
  · intro same
    by_cases sBack : (chart M X s).roof.back.IsUnit
    · obtain ⟨a, rfl⟩ := tail_of_unit M X s sBack
      obtain ⟨b, name, values⟩ := collision_with_tail M X a t same
      exact .inr ⟨a, b, rfl, name, values⟩
    by_cases tBack : (chart M X t).roof.back.IsUnit
    · obtain ⟨b, rfl⟩ := tail_of_unit M X t tBack
      obtain ⟨a, name, values⟩ := collision_with_tail M X b s same.symm
      exact .inr ⟨a, b, name, rfl, values.symm⟩
    by_cases sFront : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X s).initial
    · obtain ⟨a, name⟩ := initial_of_unit M X s sFront
      have sReads : render M X s = shortRender M X a := (congrArg (render M X) name).trans (render_short M X a)
      by_cases tFront : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X t).initial
      · obtain ⟨b, other⟩ := initial_of_unit M X t tFront
        have tReads : render M X t = shortRender M X b := (congrArg (render M X) other).trans (render_short M X b)
        have labels := MarkedRoofDiagram.toHammock_mono M X Y n (sReads.symm.trans (same.trans tReads))
        exact .inl (name.trans ((congrArg (shortName M X) labels).trans other.symm))
      · have shorter := (congrArg (readReduced M X) sReads).trans (read_short M X a)
        have incompatible := shorter.symm.trans ((congrArg (readReduced M X) same).trans (read_genuine M X t tFront tBack))
        cases incompatible
    · by_cases tFront : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X t).initial
      · obtain ⟨b, name⟩ := initial_of_unit M X t tFront
        have tReads : render M X t = shortRender M X b := (congrArg (render M X) name).trans (render_short M X b)
        have shorter := (congrArg (readReduced M X) tReads).trans (read_short M X b)
        have incompatible := shorter.symm.trans ((congrArg (readReduced M X) same.symm).trans (read_genuine M X s sFront sBack))
        cases incompatible
      · have both := (read_genuine M X s sFront sBack).symm.trans
          ((congrArg (readReduced M X) same).trans (read_genuine M X t tFront tBack))
        exact .inl (chart_mono M X (Option.some.inj both))
  · rintro (rfl | ⟨a, b, rfl, rfl, values⟩)
    · rfl
    · exact (render_tail M X a).trans ((congrArg ((RepresentableWeight.forwardGraph M X).component Y).apply values).trans
        (render_tail M X b).symm)

/-- Even when the initial unit disappears, the whole moving chart
    is faithful at names where the backward column genuinely survives. -/
theorem faithful_of_genuine_back {Y : C.Obj} {n : Nat} {s t : Name M X Y n}
    (back : ¬ (chart M X s).roof.back.IsUnit) (same : render M X s = render M X t) : s = t := by
  rcases (render_collision M X s t).mp same with direct | ⟨a, _, name, _, _⟩
  · exact direct
  · exact False.elim (back (name.symm ▸ unit_of_tail M X a))


private abbrev charts (_ : PUnit.{u+1}) := cospanBar M X
private abbrev routes (_ : PUnit.{u+1}) := toHammock M X

/-- The actual simplicial diagram of all reduced words reached by a
    moving three-column name. -/
abbrev image := SignatureSimplicialDiagramChartImages.image (charts := charts M X) (routes M X)
abbrev includeImage := SignatureSimplicialDiagramChartImages.includeImage (charts := charts M X) (routes M X)
abbrev intoImage := SignatureSimplicialDiagramChartImages.intoImage (routes M X) PUnit.unit

variable {H : Diagram.{u,u} C} (lift : Transformation (cospanBar M X) H)
  (graph : Transformation (homDiagram X) H)
  (tailReads : compose (includeIdentity M X) lift = compose (cutRead M X) graph)

include tailReads in
private theorem agrees : SignatureSimplicialDiagramChartImages.Agree (charts := charts M X) (routes M X) (fun _ => lift) := by
  intro Y n i j s t same
  rcases (render_collision M X s t).mp same with rfl | ⟨a, b, rfl, rfl, values⟩
  · rfl
  · have readA := congrArg (fun m => (m.component Y).apply a) tailReads
    have readB := congrArg (fun m => (m.component Y).apply b) tailReads
    exact readA.trans ((congrArg (graph.component Y).apply values).trans readB.symm)

/-- A strict moving cospan lift whose identity-tail face factors
    through the exact forward graph descends to the literal reduced
    image. There is no further choice of chart or representative. -/
def descend : Transformation (image M X) H :=
  SignatureSimplicialDiagramChartImages.glue (routes M X) (fun _ => lift) (agrees M X lift graph tailReads)

theorem descend_reads : compose (intoImage M X) (descend M X lift graph tailReads) = lift :=
  SignatureSimplicialDiagramChartImages.glue_reads (routes M X) (fun _ => lift) (agrees M X lift graph tailReads) PUnit.unit

/-- The descended map retains the same actual prescribed projection. -/
theorem descend_over {D : Diagram.{u,u} C} (move : Transformation H D)
    (base : Transformation (DerivedRoofEntrance.hammockDiagram M X) D)
    (reads : compose lift move = compose (toHammock M X) base) :
    compose (descend M X lift graph tailReads) move = compose (includeImage M X) base :=
  SignatureSimplicialDiagramChartImages.glue_over (routes M X) (fun _ => lift) (agrees M X lift graph tailReads)
    move base (fun _ => reads)

/-- An exact initial-identity prescription is preserved by the same
    descent, for the whole original short-roof diagram. -/
theorem descend_short (short : Transformation (MarkedRoofDiagram.markedRoofs M X) H)
    (reads : compose (includeInitialIdentity M X) lift = short) :
    compose (compose (includeInitialIdentity M X) (intoImage M X)) (descend M X lift graph tailReads) = short :=
  (congrArg (compose (includeInitialIdentity M X)) (descend_reads M X lift graph tailReads)).trans reads

end
end SyntacticCwF.Hammock.MovingCutCollisions
