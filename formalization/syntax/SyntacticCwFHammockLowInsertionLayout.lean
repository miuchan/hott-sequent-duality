import SyntacticCwFHammockLowPositiveInsertion
import SyntacticCwFHammockLowShortLayout

namespace SyntacticCwF.Hammock.LowCompression.InsertionLayout

open IdentitySeam (Short)
open LongLayout (Vertex Leg)
open FixedShapes (Diagram Move)

universe u
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

variable {C : SortCategory.{u,u}} {M : Marking C} {k l : Nat} {X Y : C.Obj}

theorem short_backward (i : Fin (k+l+2)) : ShortLayout.signs k l i = .backward ↔ i.val = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ShortLayout.signs]
  · exact iff_of_false (by simp [ShortLayout.signs]) (by simp)

private theorem old_initial (i : Fin (k+1)) :
    PositiveInsertion.oldVertex k l (Vertex.initial i : Vertex k l).index = ShortLayout.initialVertex k l i := by
  apply Fin.ext
  have bound := i.isLt
  have stays : i.val+1 ≤ k+2 := by omega
  simp [PositiveInsertion.oldVertex, Vertex.index, ShortLayout.initialVertex, stays]

private theorem old_tip :
    PositiveInsertion.oldVertex k l (Vertex.tip : Vertex k l).index = ShortLayout.suffixVertex k l 0 := by
  apply Fin.ext
  simp [PositiveInsertion.oldVertex, Vertex.index, ShortLayout.suffixVertex]

private theorem old_suffix (j : Fin (l+1)) :
    PositiveInsertion.oldVertex k l (Vertex.suffix j : Vertex k l).index = ShortLayout.suffixVertex k l j := by
  apply Fin.ext
  have moves : ¬ k+3+j.val ≤ k+2 := by omega
  simp only [PositiveInsertion.oldVertex, Vertex.index, moves, ite_false, ShortLayout.suffixVertex,
    Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
  omega

private theorem old_left_edge (kept : (Leg.left : Leg k l).index.val ≠ k+2) :
    PositiveInsertion.oldEdge k l (Leg.left : Leg k l).index kept = 0 := by
  apply Fin.ext
  simp [PositiveInsertion.oldEdge, Leg.index]

private theorem old_initial_edge (i : Fin k) (kept : (Leg.initial i : Leg k l).index.val ≠ k+2) :
    PositiveInsertion.oldEdge k l (Leg.initial i : Leg k l).index kept = ShortLayout.initialEdge k l i := by
  apply Fin.ext
  have bound := i.isLt
  have stays : i.val+1 < k+2 := by omega
  simp [PositiveInsertion.oldEdge, Leg.index, ShortLayout.initialEdge, stays]

private theorem old_last_edge (kept : (Leg.last : Leg k l).index.val ≠ k+2) :
    PositiveInsertion.oldEdge k l (Leg.last : Leg k l).index kept = ShortLayout.joinEdge k l := by
  apply Fin.ext
  have stays : k+1 < k+2 := by omega
  simp [PositiveInsertion.oldEdge, Leg.index, ShortLayout.joinEdge, stays]

private theorem old_suffix_edge (j : Fin l) (kept : (Leg.suffix j : Leg k l).index.val ≠ k+2) :
    PositiveInsertion.oldEdge k l (Leg.suffix j : Leg k l).index kept = ShortLayout.suffixEdge k l j := by
  apply Fin.ext
  have moves : ¬ k+3+j.val < k+2 := by omega
  simp only [PositiveInsertion.oldEdge, Leg.index, moves, ite_false, ShortLayout.suffixEdge,
    Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
  omega

private theorem edge_at_heq {d : Short M k l X Y} {i j : Fin (k+l+2)} (same : i = j) :
    HEq ((ShortLayout.toDiagram d).edge i) ((ShortLayout.toDiagram d).edge j) := by
  cases same
  rfl

private theorem id_heq {A B : C.Obj} (same : A = B) :
    HEq (Edge.identity M .backward A) (Edge.identity M .backward B) := by
  cases same
  rfl

/-- Choosing the original numbered seam duplicates precisely the
    suffix's original first vertex, and every other vertex is copied. -/
theorem insert_vertex (r : Short M k l X Y) (tag : Vertex k l) :
    (PositiveInsertion.insert short_backward (ShortLayout.toDiagram r)).vertex tag.index =
      LongLayout.rowVertex r.insert tag := by
  change (ShortLayout.toDiagram r).vertex (PositiveInsertion.oldVertex k l tag.index) = _
  cases tag with
  | source =>
    change (ShortLayout.toDiagram r).vertex (PositiveInsertion.oldVertex k l 0) = X
    rw [PositiveInsertion.oldVertex_zero]
    exact (ShortLayout.toDiagram r).start
  | initial i =>
    rw [old_initial]
    exact ShortLayout.toDiagram_initial r i
  | tip =>
    rw [old_tip]
    exact ShortLayout.toDiagram_suffix r 0
  | suffix i =>
    rw [old_suffix]
    exact ShortLayout.toDiagram_suffix r i

/-- On the literal numbered edges the two insertions preserve every
    retained edge and insert precisely the original marked identity. -/
theorem insert_edge (r : Short M k l X Y) (tag : Leg k l) :
    HEq ((PositiveInsertion.insert short_backward (ShortLayout.toDiagram r)).edge tag.index)
      (LongLayout.rowLeg r.insert tag) := by
  cases tag with
  | left =>
    let kept : (Leg.left : Leg k l).index.val ≠ k+2 := by change 0 ≠ k+2; omega
    exact (PositiveInsertion.retained_edge short_backward (ShortLayout.toDiagram r) _ kept).trans
      ((edge_at_heq (d := r) (old_left_edge kept)).trans (ShortLayout.toDiagram_left r))
  | initial i =>
    let kept : (Leg.initial i : Leg k l).index.val ≠ k+2 := by have := i.isLt; change i.val+1 ≠ k+2; omega
    exact (PositiveInsertion.retained_edge short_backward (ShortLayout.toDiagram r) _ kept).trans
      ((edge_at_heq (d := r) (old_initial_edge i kept)).trans (ShortLayout.toDiagram_initial_edge r i))
  | last =>
    let kept : (Leg.last : Leg k l).index.val ≠ k+2 := by change k+1 ≠ k+2; omega
    exact (PositiveInsertion.retained_edge short_backward (ShortLayout.toDiagram r) _ kept).trans
      ((edge_at_heq (d := r) (old_last_edge kept)).trans (ShortLayout.toDiagram_join r))
  | backward =>
    have source := (Leg.backward : Leg k l).source_index
    have base : (ShortLayout.toDiagram r).vertex (PositiveInsertion.oldVertex k l (Leg.backward : Leg k l).index.castSucc) =
        r.suffix.obj 0 :=
      (congrArg (fun i => (ShortLayout.toDiagram r).vertex (PositiveInsertion.oldVertex k l i)) source.symm).trans
        (insert_vertex r .tip)
    exact (PositiveInsertion.seam_edge short_backward (ShortLayout.toDiagram r) _ rfl).trans (id_heq base)
  | suffix i =>
    let kept : (Leg.suffix i : Leg k l).index.val ≠ k+2 := by change k+3+i.val ≠ k+2; omega
    exact (PositiveInsertion.retained_edge short_backward (ShortLayout.toDiagram r) _ kept).trans
      ((edge_at_heq (d := r) (old_suffix_edge i kept)).trans (ShortLayout.toDiagram_suffix_edge r i))

/-- The literal raw split insertion and Low's row insertion are the
    same actual fixed-shape diagram, with no reduction. -/
theorem insert_diagram (r : Short M k l X Y) :
    PositiveInsertion.insert short_backward (ShortLayout.toDiagram r) = LongLayout.draw r.insert := by
  let a := PositiveInsertion.insert short_backward (ShortLayout.toDiagram r)
  let b := LongLayout.draw r.insert
  have vertices : a.vertex = b.vertex := by
    funext i
    let tag := Vertex.decode i
    have indexEq : tag.index = i := Vertex.index_decode i
    exact (congrArg a.vertex indexEq.symm).trans
      ((insert_vertex r tag).trans ((LongLayout.draw_vertex r.insert tag).symm.trans (congrArg b.vertex indexEq)))
  refine FixedShapes.Diagram.ext (first := a) (next := b) vertices ?_
  intro i
  let tag := Leg.decode i
  have indexEq : tag.index = i := Leg.index_decode i
  have edge_heq (d : LongLayout.Fixed M k l X Y) {p q : Fin (k+l+3)} (same : p = q) :
      HEq (d.edge p) (d.edge q) := by cases same; rfl
  exact (edge_heq a indexEq.symm).trans
    ((insert_edge r tag).trans ((LongLayout.draw_edge_at r.insert tag).symm.trans (edge_heq b indexEq)))


private theorem short_value_heq {first next : Short M k l X Y}
    (move : (Short.category M k l X Y).Hom first next)
    {i j : Fin (k+l+3)} (same : i = j) :
    HEq ((ShortLayout.toMove move).value i) ((ShortLayout.toMove move).value j) := by
  cases same
  rfl

/-- Literal insertion also copies the required original vertical
    component at each vertex, including the duplicated seam. -/
theorem insert_move_vertex {first next : Short M k l X Y} (move : (Short.category M k l X Y).Hom first next)
    (tag : Vertex k l) :
    HEq ((PositiveInsertion.insertMove short_backward (ShortLayout.toMove move)).value tag.index)
      (LongLayout.rowValue move tag) := by
  change HEq ((ShortLayout.toMove move).value (PositiveInsertion.oldVertex k l tag.index)) _
  cases tag with
  | source => exact (short_value_heq move (PositiveInsertion.oldVertex_zero k l)).trans (ShortLayout.toMove_zero move)
  | initial i => exact (short_value_heq move (old_initial i)).trans (ShortLayout.toMove_initial move i)
  | tip =>
    exact (short_value_heq move old_tip).trans
      ((ShortLayout.toMove_suffix move 0).trans (heq_of_eq (Short.seamMove move).symm))
  | suffix i => exact (short_value_heq move (old_suffix i)).trans (ShortLayout.toMove_suffix move i)

/-- The Low insertion agrees strictly with the literal numbered
    insertion functor, not only after drawing or reducing its words. -/
theorem insertion_commutes (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    (ShortLayout.toFixed M k l X Y).comp (PositiveInsertion.insertion short_backward) =
      (Short.insertion M k l X Y).comp (LongLayout.toFixed M k l X Y) := by
  let L := (ShortLayout.toFixed M k l X Y).comp (PositiveInsertion.insertion short_backward)
  let R := (Short.insertion M k l X Y).comp (LongLayout.toFixed M k l X Y)
  refine Functor.ext_pointwise (first := L) (next := R) insert_diagram ?_
  intro first next move
  apply FixedShapes.Move.heq (insert_diagram first) (insert_diagram next)
  intro i
  let tag := Vertex.decode i
  have named := Vertex.index_decode i
  have value_heq {a b : LongLayout.Fixed M k l X Y} (move : FixedShapes.Move a b)
      {p q : Fin (k+l+4)} (same : p = q) : HEq (move.value p) (move.value q) := by
    cases same
    rfl
  exact (value_heq (L.map move) named.symm).trans
    ((insert_move_vertex move tag).trans
      ((LongLayout.drawMove_at move tag).symm.trans (value_heq (R.map move) named)))

end SyntacticCwF.Hammock.LowCompression.InsertionLayout
