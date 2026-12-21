import SyntacticCwFHammockMovingCutFixedShape

namespace SyntacticCwF.Hammock.MovingCutFixedCollisions

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialDiagramChartImages (intoImage)
open MovingCutDiagram (apexDomains cutDomains cospanBar toHammock includeIdentity includeInitialIdentity
  includeIdentity_hammock includeInitialIdentity_hammock cutIdentity cutIdentity_reads cutRead)
open MovingCutCollisions (TailCollision render_collision faithful_of_genuine_back)
open ForwardRoofCharts (Chart domain route extended includeExtended)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev MovingName (Y : C.Obj) (n : Nat) := Simplex (apexDomains M X) Y n
abbrev CutName (Y : C.Obj) (n : Nat) := Simplex (cutDomains M X) Y n
abbrev OldName (i : Chart M X) (Y : C.Obj) (n : Nat) := ((domain M X i).obj Y).grade n

/-- An old short chart is the corresponding constant-cut moving
    chart, with the full original roof name retained. -/
def embed (i : Chart M X) : Transformation (domain M X i) (cospanBar M X) :=
  match i with
  | .short => includeInitialIdentity M X
  | .prefixed _ f _ => MovingCutFixedShape.includeFixed M X f

/-- The old and moving charts render exactly the same reduced word. -/
theorem embed_reads (i : Chart M X) : compose (embed M X i) (toHammock M X) = route M X i := by
  cases i with
  | short => exact includeInitialIdentity_hammock M X
  | prefixed U f genuine => exact MovingCutFixedShape.route_reads M X f genuine

abbrev embedded {Y : C.Obj} {n : Nat} (i : Chart M X) (x : OldName M X i Y n) : MovingName M X Y n :=
  ((embed M X i).component Y).apply x

abbrev movingRender {Y : C.Obj} {n : Nat} (x : MovingName M X Y n) : Grade M n X Y :=
  ((toHammock M X).component Y).apply x

abbrev fixedRender {Y : C.Obj} {n : Nat} (i : Chart M X) (x : OldName M X i Y n) : Grade M n X Y :=
  ((route M X i).component Y).apply x

theorem embedded_render {Y : C.Obj} {n : Nat} (i : Chart M X) (x : OldName M X i Y n) :
    movingRender M X (embedded M X i x) = fixedRender M X i x :=
  congrArg (fun t : Transformation (domain M X i) (DerivedRoofEntrance.hammockDiagram M X) =>
    (t.component Y).apply x) (embed_reads M X i)

/-- Complete cross-chart collision classification. The only reduction
    that can erase a distinction is the actual backward identity. -/
theorem cross_collision {Y : C.Obj} {n : Nat} (i : Chart M X)
    (moving : MovingName M X Y n) (old : OldName M X i Y n) :
    movingRender M X moving = fixedRender M X i old ↔
      moving = embedded M X i old ∨ TailCollision M X moving (embedded M X i old) := by
  rw [← embedded_render M X i old]
  exact render_collision M X moving (embedded M X i old)

private theorem genuine_right {Y : C.Obj} {n : Nat} {a b : MovingName M X Y n}
    (back : ¬ (MovingCutCollisions.chart M X b).roof.back.IsUnit)
    (same : movingRender M X a = movingRender M X b) : a = b :=
  (faithful_of_genuine_back M X back same.symm).symm

/-- A surviving old backward column determines the entire moving
    name, even when the old initial column is the literal identity. -/
theorem cross_genuine {Y : C.Obj} {n : Nat} (i : Chart M X)
    (moving : MovingName M X Y n) (old : OldName M X i Y n)
    (back : ¬ (MovingCutCollisions.chart M X (embedded M X i old)).roof.back.IsUnit) :
    movingRender M X moving = fixedRender M X i old ↔ moving = embedded M X i old :=
  ⟨fun same => genuine_right M X back (same.trans (embedded_render M X i old).symm),
    fun eq => (congrArg (movingRender M X) eq).trans (embedded_render M X i old)⟩

theorem prefixed_back {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (genuine : ¬ Edge.IsUnit (M := M) (d := .forward) f)
    (old : Simplex (MarkedRoofDiagram.domains M U) Y n) :
    (MovingCutCollisions.chart M X (embedded M X (.prefixed U f genuine) old)).roof.back.IsUnit ↔
      (MarkedRoofDiagram.chartRoof M U old).back.IsUnit :=
  Iff.of_eq (congrArg (fun r => r.roof.back.IsUnit) (MovingCutFixedShape.chart_reads M X f old))

/-- The short chart's forward identity is literal, including its
    constant cut, all vertical refinements and the original roof. -/
theorem short_chart {Y : C.Obj} {n : Nat} (old : Simplex (MarkedRoofDiagram.domains M X) Y n) :
    MovingCutCollisions.chart M X (embedded M X .short old) =
      (⟨Column.constant M n X, Column.identity (Column.constant M n X), MarkedRoofDiagram.chartRoof M X old⟩ :
        ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) := by
  have front : (MovingCutCollisions.chart M X (embedded M X .short old)).initial =
      Column.identity (Column.constant M n X) := Column.hom_ext fun _ => rfl
  exact congrArg (fun f : Column.Hom (Column.constant M n X) (Column.constant M n X) =>
    (⟨Column.constant M n X, f, MarkedRoofDiagram.chartRoof M X old⟩ :
      ForwardPrefixedRoofs.Shape (Column.marking M n) (Column.constant M n X) (Column.constant M n Y))) front

abbrev tailName {Y : C.Obj} {n : Nat} (t : CutName M X Y n) : MovingName M X Y n :=
  ((includeIdentity M X).component Y).apply t

abbrev tailValue {Y : C.Obj} {n : Nat} (t : CutName M X Y n) : C.Hom X Y :=
  ((cutRead M X).component Y).apply t

private abbrev forwardRender {Y : C.Obj} {n : Nat} (f : C.Hom X Y) : Grade M n X Y :=
  ((RepresentableWeight.forwardGraph M X).component Y).apply f

private theorem tail_render {Y : C.Obj} {n : Nat} (a : CutName M X Y n) :
    movingRender M X (tailName M X a) = forwardRender M X (tailValue M X a) :=
  congrArg (fun t => (t.component Y).apply a) (includeIdentity_hammock M X)

private theorem forward_mono {Y : C.Obj} {n : Nat} :
    Function.Injective (forwardRender M X (Y := Y) (n := n)) := by
  intro f g same
  let label := (MarkedRoofDiagram.graph M X).component Y
  have reads (h : C.Hom X Y) :
      ((MarkedRoofDiagram.toHammock M X).component Y).apply (label.apply (n := n) h) =
        forwardRender M X h :=
    congrArg (fun t => (t.component Y).apply (n := n) h) (MarkedRoofDiagram.toHammock_graph M X)
  have exactNames := MarkedRoofDiagram.toHammock_mono M X Y n
    ((reads f).trans (same.trans (reads g).symm))
  injection exactNames with _ exactArrow

/-- A reduced forward word recovers the exact cut composite and
    forces the moving word into the true tail-unit chart. -/
theorem cross_forward {Y : C.Obj} {n : Nat} (x : MovingName M X Y n) (f : C.Hom X Y) :
    movingRender M X x = forwardRender M X f ↔
      ∃ tail : CutName M X Y n, x = tailName M X tail ∧ tailValue M X tail = f := by
  constructor
  · intro same
    let canonical : CutName M X Y n := ((cutIdentity M X).component Y).apply f
    have value : tailValue M X canonical = f :=
      congrArg (fun m => (m.component Y).apply (n := n) f) (cutIdentity_reads M X)
    have reads := (tail_render M X canonical).trans (congrArg (forwardRender M X) value)
    rcases (render_collision M X x (tailName M X canonical)).mp (same.trans reads.symm) with direct | rest
    · exact ⟨canonical, direct, value⟩
    · obtain ⟨t, _, eq, _, _⟩ := rest
      exact ⟨t, eq, forward_mono M X ((tail_render M X t).symm.trans ((congrArg (movingRender M X) eq).symm.trans same))⟩
  · rintro ⟨t, rfl, value⟩
    exact (tail_render M X t).trans (congrArg (forwardRender M X) value)

/-- When a fixed short roof loses its backward denominator, the
    moving name reads exactly the original two-arrow composite. -/
theorem prefixed_unit_back {U Y : C.Obj} {n : Nat} (f : C.Hom X U)
    (genuine : ¬ Edge.IsUnit (M := M) (d := .forward) f)
    (moving : MovingName M X Y n) (old : Simplex (MarkedRoofDiagram.domains M U) Y n)
    (unit : (MarkedRoofDiagram.chartRoof M U old).back.IsUnit) :
    movingRender M X moving = fixedRender M X (.prefixed U f genuine) old ↔
      ∃ (g : C.Hom U Y) (t : CutName M X Y n),
        old = ((MarkedRoofDiagram.graph M U).component Y).apply (n := n) g ∧
          moving = tailName M X t ∧ tailValue M X t = C.thenDo f g := by
  obtain ⟨g, name⟩ := MarkedRoofDiagram.isGraphOfUnitBack M U old unit
  have preserves (g : C.Hom U Y) :
      fixedRender M X (.prefixed U f genuine) (((MarkedRoofDiagram.graph M U).component Y).apply (n := n) g) =
        forwardRender M X (C.thenDo f g) := by
    let canonical : CutName M X Y n := ((MovingCutFixedShape.cutSummand M X f).component Y).apply g
    have same : embedded M X (.prefixed U f genuine) (((MarkedRoofDiagram.graph M U).component Y).apply (n := n) g) =
        tailName M X canonical :=
      congrArg (fun m => (m.component Y).apply (n := n) g) (MovingCutFixedShape.overlap_identity M X f)
    exact (embedded_render M X _ _).symm.trans
      ((congrArg (movingRender M X) same).trans (tail_render M X canonical))
  constructor
  · intro same
    have forward : movingRender M X moving = forwardRender M X (C.thenDo f g) :=
      same.trans ((congrArg (fixedRender M X (.prefixed U f genuine)) name).trans (preserves g))
    obtain ⟨t, eq, value⟩ := (cross_forward M X moving (C.thenDo f g)).mp forward
    exact ⟨g, t, name, eq, value⟩
  · rintro ⟨h, t, read, eq, value⟩
    exact ((cross_forward M X moving (C.thenDo f h)).mpr ⟨t, eq, value⟩).trans
      ((congrArg (fixedRender M X (.prefixed U f genuine)) read).trans (preserves h)).symm

/-- In the short chart, deletion of the backward identity reads the
    same original forward graph, with the entire moving tail retained. -/
theorem short_unit_back {Y : C.Obj} {n : Nat} (moving : MovingName M X Y n)
    (old : Simplex (MarkedRoofDiagram.domains M X) Y n)
    (unit : (MarkedRoofDiagram.chartRoof M X old).back.IsUnit) :
    movingRender M X moving = fixedRender M X .short old ↔
      ∃ (g : C.Hom X Y) (t : CutName M X Y n),
        old = ((MarkedRoofDiagram.graph M X).component Y).apply (n := n) g ∧
          moving = tailName M X t ∧ tailValue M X t = g := by
  obtain ⟨g, name⟩ := MarkedRoofDiagram.isGraphOfUnitBack M X old unit
  have graph (f : C.Hom X Y) :
      fixedRender M X .short (((MarkedRoofDiagram.graph M X).component Y).apply (n := n) f) =
        forwardRender M X f :=
    congrArg (fun t => (t.component Y).apply (n := n) f) (MarkedRoofDiagram.toHammock_graph M X)
  constructor
  · intro same
    have forward := same.trans ((congrArg (fixedRender M X .short) name).trans (graph g))
    obtain ⟨tail, eq, value⟩ := (cross_forward M X moving g).mp forward
    exact ⟨g, tail, name, eq, value⟩
  · rintro ⟨f, tail, name, eq, value⟩
    exact ((cross_forward M X moving f).mpr ⟨tail, eq, value⟩).trans
      ((congrArg (fixedRender M X .short) name).trans (graph f)).symm

/-- The entire old short and fixed-prefix image sits inside the
    actual moving reduced image, keeping each original reduced word. -/
def oldIntoMoving : Transformation (extended M X) (MovingCutCollisions.image M X) where
  component _ := ⟨fun x => ⟨x.val, by
    obtain ⟨i, old, exactWord⟩ := x.property
    exact ⟨PUnit.unit, embedded M X i old, (embedded_render M X i old).trans exactWord⟩⟩,
    fun _ _ => Subtype.ext rfl⟩
  natural _ := Simplicial.Map.ext fun _ => Subtype.ext rfl

theorem oldIntoMoving_over :
    compose (oldIntoMoving M X) (MovingCutCollisions.includeImage M X) = includeExtended M X := rfl

theorem oldIntoMoving_reads (i : Chart M X) :
    compose (intoImage (route M X) i) (oldIntoMoving M X) =
      compose (embed M X i) (MovingCutCollisions.intoImage M X) :=
  transformation_ext fun _ => Simplicial.Map.ext fun old => Subtype.ext (embedded_render M X i old).symm

private theorem imageMaps_eq {H : Diagram.{u,u} C} (first next : Transformation (extended M X) H)
    (same : ∀ i : Chart M X, compose (intoImage (route M X) i) first = compose (intoImage (route M X) i) next) :
    first = next := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  obtain ⟨i, old, reads⟩ := x.property
  have readsImage : ((intoImage (route M X) i).component Y).apply old = x := Subtype.ext reads
  exact (congrArg (first.component Y).apply readsImage).symm.trans
    ((congrArg (fun m : Transformation (domain M X i) H => (m.component Y).apply old) (same i)).trans
      (congrArg (next.component Y).apply readsImage))

section Descent

open SignatureSimplicialRepresentableBar renaming representable → homDiagram

variable {H : Diagram.{u,u} C} (lift : Transformation (cospanBar M X) H)
  (graph : Transformation (homDiagram X) H)
  (tailReads : compose (includeIdentity M X) lift = compose (cutRead M X) graph)
  (old : Transformation (extended M X) H)
  (onFixed : ∀ i : Chart M X, compose (embed M X i) lift = compose (intoImage (route M X) i) old)

include graph tailReads onFixed in
/-- A lifted moving name and a lifted old fixed name agree whenever
    their original reduced words collide. -/
theorem lift_agrees_of_collision {Y : C.Obj} {n : Nat} (i : Chart M X)
    (moving : MovingName M X Y n) (fixed : OldName M X i Y n)
    (same : movingRender M X moving = fixedRender M X i fixed) :
    (lift.component Y).apply moving = ((compose (intoImage (route M X) i) old).component Y).apply fixed := by
  let chosen := MovingCutCollisions.descend M X lift graph tailReads
  have retained (x : MovingName M X Y n) :
      (chosen.component Y).apply ((MovingCutCollisions.intoImage M X).component Y |>.apply x) =
        (lift.component Y).apply x :=
    congrArg (fun t : Transformation (cospanBar M X) H => (t.component Y).apply x)
      (MovingCutCollisions.descend_reads M X lift graph tailReads)
  have imageCoincides :
      ((MovingCutCollisions.intoImage M X).component Y).apply moving =
        ((MovingCutCollisions.intoImage M X).component Y).apply (embedded M X i fixed) :=
    Subtype.ext (same.trans (embedded_render M X i fixed).symm)
  exact (retained moving).symm.trans
    ((congrArg (chosen.component Y).apply imageCoincides).trans
      ((retained (embedded M X i fixed)).trans
        (congrArg (fun t : Transformation (domain M X i) H => (t.component Y).apply fixed) (onFixed i))))

include onFixed in
/-- Descent on the actual moving image preserves the existing strict
    lift on the entire old image whenever the named original
    constant cuts agree. -/
theorem descend_preserves_old :
    compose (oldIntoMoving M X) (MovingCutCollisions.descend M X lift graph tailReads) = old := by
  apply imageMaps_eq M X
  intro i
  let chosen := MovingCutCollisions.descend M X lift graph tailReads
  have name := congrArg (fun t => compose t chosen) (oldIntoMoving_reads M X i)
  have read := congrArg (compose (embed M X i)) (MovingCutCollisions.descend_reads M X lift graph tailReads)
  exact name.trans (read.trans (onFixed i))

/-- The original graph summand in the old image passes through
    the short chart. -/
def oldGraph : Transformation (homDiagram X) (extended M X) :=
  compose (MarkedRoofDiagram.graph M X) (intoImage (route M X) .short)

variable
  (oldGraphReads : compose (oldGraph M X) old = graph)
  (onSurviving : ∀ (Y : C.Obj) {n : Nat} (i : Chart M X) (x : OldName M X i Y n),
    ¬ (MovingCutCollisions.chart M X (embedded M X i x)).roof.back.IsUnit →
      (lift.component Y).apply (embedded M X i x) =
        ((compose (intoImage (route M X) i) old).component Y).apply x)

include onSurviving oldGraphReads tailReads in
/-- A fixed-cut agreement needs checking only when the old backward
    column survives. The actual deleted-back overlaps follow from
    the single prescribed forward graph. -/
theorem onFixed_of_surviving (i : Chart M X) :
    compose (embed M X i) lift = compose (intoImage (route M X) i) old := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  classical
  by_cases back : (MovingCutCollisions.chart M X (embedded M X i x)).roof.back.IsUnit
  · obtain ⟨tail, reads⟩ := MovingCutCollisions.tail_of_unit M X (embedded M X i x) back
    let value := tailValue M X tail
    have liftRead : (lift.component Y).apply (embedded M X i x) = (graph.component Y).apply value :=
      (congrArg (lift.component Y).apply reads).trans
        (congrArg (fun m : Transformation (MovingCutDiagram.cutBar M X) H =>
          (m.component Y).apply tail) tailReads)
    have oldRead : ((intoImage (route M X) i).component Y).apply x =
        ((oldGraph M X).component Y).apply value := by
      apply Subtype.ext
      have output := (embedded_render M X i x).symm.trans
        ((congrArg (movingRender M X) reads).trans (tail_render M X tail))
      exact output.trans (congrArg (fun m => (m.component Y).apply (n := n) value)
        (MarkedRoofDiagram.toHammock_graph M X)).symm
    exact liftRead.trans
      (((congrArg (old.component Y).apply oldRead).trans
        (congrArg (fun m : Transformation (homDiagram X) H => (m.component Y).apply (n := n) value) oldGraphReads)).symm)
  · exact onSurviving Y i x back

include onSurviving oldGraphReads in
theorem descend_preserves_surviving :
    compose (oldIntoMoving M X) (MovingCutCollisions.descend M X lift graph tailReads) = old :=
  descend_preserves_old M X lift graph tailReads old
    (onFixed_of_surviving M X lift graph tailReads old oldGraphReads onSurviving)

end Descent

end
end SyntacticCwF.Hammock.MovingCutFixedCollisions
