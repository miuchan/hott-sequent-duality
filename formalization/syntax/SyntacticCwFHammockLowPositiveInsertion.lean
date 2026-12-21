import SyntacticCwFHammockLowLongLayout

namespace SyntacticCwF.Hammock.LowCompression.PositiveInsertion

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open FixedShapes (Diagram Move Square)

universe u
variable {C : SortCategory.{u,u}} {M : Marking C} {k l : Nat} {X Y : C.Obj}

/-- The raw split is after edge `k+1`: the new backward identity
    occupies edge `k+2` and duplicates the old seam vertex. -/
def oldVertex (k l : Nat) (i : Fin (k+l+4)) : Fin (k+l+3) :=
  ⟨if i.val ≤ k+2 then i.val else i.val-1, by
    have bound := i.isLt
    split <;> omega⟩

/-- The original numbered edge for every non-inserted position. -/
def oldEdge (k l : Nat) (i : Fin (k+l+3)) (_notInserted : i.val ≠ k+2) : Fin (k+l+2) :=
  ⟨if i.val < k+2 then i.val else i.val-1, by
    have bound := i.isLt
    split <;> omega⟩

theorem oldVertex_source (i : Fin (k+l+3)) (notInserted : i.val ≠ k+2) :
    oldVertex k l i.castSucc = (oldEdge k l i notInserted).castSucc := by
  apply Fin.ext
  by_cases earlier : i.val < k+2
  · have previous : i.val ≤ k+2 := by omega
    simp [oldVertex, oldEdge, earlier, previous]
  · have later : ¬ i.val ≤ k+2 := by omega
    simp [oldVertex, oldEdge, earlier, later]

theorem oldVertex_target (i : Fin (k+l+3)) (notInserted : i.val ≠ k+2) :
    oldVertex k l i.succ = (oldEdge k l i notInserted).succ := by
  apply Fin.ext
  by_cases earlier : i.val < k+2
  · have previous : i.val+1 ≤ k+2 := by omega
    simp [oldVertex, oldEdge, earlier, previous]
  · have later : ¬ i.val+1 ≤ k+2 := by omega
    simp only [oldVertex, Fin.val_succ, later, ite_false, oldEdge, earlier]
    omega

theorem inserted_vertices (i : Fin (k+l+3)) (inserted : i.val = k+2) :
    oldVertex k l i.castSucc = oldVertex k l i.succ := by
  apply Fin.ext
  have earlier : i.val ≤ k+2 := by omega
  have later : ¬ i.val+1 ≤ k+2 := by omega
  simp [oldVertex, earlier, later]

@[simp] theorem oldVertex_zero (k l : Nat) : oldVertex k l 0 = 0 := by
  apply Fin.ext
  simp [oldVertex]

@[simp] theorem oldVertex_finish (k l : Nat) : oldVertex k l (Fin.last (k+l+3)) = Fin.last (k+l+2) := by
  apply Fin.ext
  have later : ¬ k+l+3 ≤ k+2 := by omega
  simp [oldVertex, later, Fin.last]

variable {shortSigns : Fin (k+l+2) → Direction}
  (shortBackward : ∀ j, shortSigns j = .backward ↔ j.val = 0)

include shortBackward in
private theorem retained_sign (i : Fin (k+l+3)) (notInserted : i.val ≠ k+2) :
    shortSigns (oldEdge k l i notInserted) = LongLayout.signs k l i := by
  have zero : (oldEdge k l i notInserted).val = 0 ↔ i.val = 0 := by
    refine ⟨?_, ?_⟩ <;> intro eq
    · simp only [oldEdge] at eq
      split at eq <;> omega
    · simp [oldEdge, eq]
  have short := (shortBackward (oldEdge k l i notInserted)).trans zero
  have long := LongLayout.signs_backward i
  by_cases isZero : i.val = 0
  · exact (short.mpr isZero).trans (long.mpr (Or.inl isZero)).symm
  · have one : shortSigns (oldEdge k l i notInserted) = .forward := by
      cases h : shortSigns (oldEdge k l i notInserted)
      · rfl
      · exact (isZero (short.mp h)).elim
    have two : LongLayout.signs k l i = .forward := by
      cases h : LongLayout.signs k l i
      · rfl
      · exact ((long.mp h).elim isZero notInserted).elim
    exact one.trans two.symm

private def transportEdge {A B A' B' : C.Obj} {d e : Direction} (signEq : d = e)
    (start : A = A') (finish : B = B') (edge : Edge M d A B) : Edge M e A' B' := by
  cases signEq
  cases start
  cases finish
  exact edge

private theorem transportEdge_heq {A B A' B' : C.Obj} {d e : Direction} (signEq : d = e)
    (start : A = A') (finish : B = B') (edge : Edge M d A B) :
    HEq (transportEdge signEq start finish edge) edge := by
  cases signEq
  cases start
  cases finish
  rfl

private theorem transportSquare {A B A' B' T U T' U' : C.Obj} {d e : Direction}
    {left₁ : C.Hom A A'} {right₁ : C.Hom B B'}
    (as : A = T) (bs : B = U) (atEnd : A' = T') (bt : B' = U')
    (signEq : d = e) {first : Edge M d A B} {next : Edge M d A' B'}
    {left₂ : C.Hom T T'} {right₂ : C.Hom U U'}
    (left : HEq left₁ left₂) (right : HEq right₁ right₂)
    (square : FixedShapes.Square M left₁ right₁ first next) :
    FixedShapes.Square M left₂ right₂
      (transportEdge signEq as bs first) (transportEdge signEq atEnd bt next) := by
  cases signEq
  cases as
  cases bs
  cases atEnd
  cases bt
  cases left
  cases right
  exact square

private def insertedEdge (a : FixedShapes.Diagram M shortSigns X Y) (i : Fin (k+l+3)) :
    Edge M (LongLayout.signs k l i) (a.vertex (oldVertex k l i.castSucc)) (a.vertex (oldVertex k l i.succ)) :=
  if inserted : i.val = k+2 then
    transportEdge ((LongLayout.signs_backward i).mpr (Or.inr inserted)).symm rfl
      (congrArg a.vertex (inserted_vertices i inserted))
      (Edge.identity M .backward (a.vertex (oldVertex k l i.castSucc)))
  else
    transportEdge (retained_sign shortBackward i inserted)
      (congrArg a.vertex (oldVertex_source i inserted).symm)
      (congrArg a.vertex (oldVertex_target i inserted).symm) (a.edge (oldEdge k l i inserted))

/-- Actual raw insertion, at the indicated finite split, of one
    literal identity backward edge. All other edges are transported
    original edges, with no reduction or replacement. -/
def insert (a : FixedShapes.Diagram M shortSigns X Y) :
    FixedShapes.Diagram M (LongLayout.signs k l) X Y where
  vertex i := a.vertex (oldVertex k l i)
  start := (congrArg a.vertex (oldVertex_zero k l)).trans a.start
  finish := (congrArg a.vertex (oldVertex_finish k l)).trans a.finish
  edge := insertedEdge shortBackward a

theorem retained_edge (a : FixedShapes.Diagram M shortSigns X Y) (i : Fin (k+l+3))
    (retained : i.val ≠ k+2) : HEq ((insert shortBackward a).edge i) (a.edge (oldEdge k l i retained)) := by
  change HEq (insertedEdge shortBackward a i) _
  rw [insertedEdge, dite_eq_right retained]
  exact transportEdge_heq _ _ _ _

theorem seam_edge (a : FixedShapes.Diagram M shortSigns X Y) (i : Fin (k+l+3))
    (inserted : i.val = k+2) :
    HEq ((insert shortBackward a).edge i) (Edge.identity M .backward (a.vertex (oldVertex k l i.castSucc))) := by
  change HEq (insertedEdge shortBackward a i) _
  rw [insertedEdge, dite_eq_left inserted]
  exact transportEdge_heq _ _ _ _

private theorem value_heq {a b : FixedShapes.Diagram M shortSigns X Y} (move : FixedShapes.Move a b)
    {i j : Fin (k+l+3)} (same : i = j) : HEq (move.value i) (move.value j) := by
  cases same
  rfl

private theorem identity_square {A B A' B' : C.Obj} {d : Direction} (signEq : .backward = d)
    (source : A = B) (target : A' = B') {first : C.Hom A A'} {next : C.Hom B B'}
    (same : HEq first next) :
    FixedShapes.Square M first next
      (transportEdge signEq rfl source (Edge.identity M .backward A))
      (transportEdge signEq rfl target (Edge.identity M .backward A')) := by
  cases signEq
  cases source
  cases target
  cases same
  exact (C.then_id first).trans (C.id_then first).symm

/-- Each vertical ladder is duplicated at the same original seam
    entry. Its new square is the strict square between identities. -/
def insertMove {a b : FixedShapes.Diagram M shortSigns X Y} (move : FixedShapes.Move a b) :
    FixedShapes.Move (insert shortBackward a) (insert shortBackward b) where
  value i := move.value (oldVertex k l i)
  marked i := move.marked (oldVertex k l i)
  start := (value_heq move (oldVertex_zero k l)).trans move.start
  finish := (value_heq move (oldVertex_finish k l)).trans move.finish
  squares i := by
    change FixedShapes.Square M _ _ (insertedEdge shortBackward a i) (insertedEdge shortBackward b i)
    by_cases yes : i.val = k+2
    · rw [insertedEdge, insertedEdge, dite_eq_left yes, dite_eq_left yes]
      exact identity_square ((LongLayout.signs_backward i).mpr (Or.inr yes)).symm
        (congrArg a.vertex (inserted_vertices i yes)) (congrArg b.vertex (inserted_vertices i yes))
        (value_heq move (inserted_vertices i yes))
    · rw [insertedEdge, insertedEdge, dite_eq_right yes, dite_eq_right yes]
      exact transportSquare (congrArg a.vertex (oldVertex_source i yes).symm)
        (congrArg a.vertex (oldVertex_target i yes).symm) (congrArg b.vertex (oldVertex_source i yes).symm)
        (congrArg b.vertex (oldVertex_target i yes).symm) (retained_sign shortBackward i yes)
        (value_heq move (oldVertex_source i yes).symm) (value_heq move (oldVertex_target i yes).symm)
        (move.squares (oldEdge k l i yes))

/-- The literal DK insertion functor on the raw numbered shapes. -/
def insertion : Functor (FixedShapes.category M shortSigns X Y) (FixedShapes.category M (LongLayout.signs k l) X Y) where
  obj := insert shortBackward
  map := insertMove shortBackward
  map_id _ := FixedShapes.Move.ext fun _ => rfl
  map_comp _ _ := FixedShapes.Move.ext fun _ => rfl

end SyntacticCwF.Hammock.LowCompression.PositiveInsertion
