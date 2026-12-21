import SyntacticCwFHammockColumns

namespace SyntacticCwF.Hammock.FixedShapes

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u
variable {C : SortCategory.{u,u}} (M : Marking C) {k : Nat} (sign : Fin k → Direction) (X Y : C.Obj)

local infixr:70 " ≫ " => C.thenDo

/-- A zigzag of one fixed finite sign word, with the original
    specified endpoints. Consecutive equal signs and units are allowed. -/
structure Diagram where
  vertex : Fin (k+1) → C.Obj
  start : vertex 0 = X
  finish : vertex (Fin.last k) = Y
  edge (i : Fin k) : Edge M (sign i) (vertex i.castSucc) (vertex i.succ)

/-- The signed square commutes in the direction of the original
    horizontal arrows. The two vertical arrows point down in either case. -/
def Square {A B A' B' : C.Obj} (left : C.Hom A A') (right : C.Hom B B') :
    ∀ {d}, Edge M d A B → Edge M d A' B' → Prop
  | .forward, first, next => left ≫ next = first ≫ right
  | .backward, first, next => right ≫ next.val = first.val ≫ left

variable {M sign X Y}

/-- Vertical ladders have marked apex arrows, identity endpoint
    arrows, and the actual signed commuting squares. -/
structure Move (first next : Diagram M sign X Y) where
  value (i : Fin (k+1)) : C.Hom (first.vertex i) (next.vertex i)
  marked i : M.weak (value i)
  start : HEq (value 0) (C.id X)
  finish : HEq (value (Fin.last k)) (C.id Y)
  squares i : Square M (value i.castSucc) (value i.succ) (first.edge i) (next.edge i)

namespace Diagram

theorem ext {first next : Diagram M sign X Y}
    (vertices : first.vertex = next.vertex) (edges : ∀ i, HEq (first.edge i) (next.edge i)) :
    first = next := by
  cases first
  cases next
  cases vertices
  have equal := funext fun i => eq_of_heq (edges i)
  cases equal
  rfl

end Diagram

namespace Move

theorem ext {first next : Diagram M sign X Y} {a b : Move first next}
    (same : ∀ i, a.value i = b.value i) : a = b := by
  cases a
  cases b
  have equal := funext same
  cases equal
  rfl

theorem heq {first next first' next' : Diagram M sign X Y}
    {a : Move first next} {b : Move first' next'}
    (sources : first = first') (targets : next = next') (same : ∀ i, HEq (a.value i) (b.value i)) :
    HEq a b := by
  cases sources
  cases targets
  exact heq_of_eq (ext fun i => eq_of_heq (same i))

end Move

private theorem id_heq {A B : C.Obj} (same : A = B) : HEq (C.id A) (C.id B) := by
  cases same
  rfl

private theorem comp_id {A B T E : C.Obj} (a : A = E) (b : B = E) (c : T = E) {f : C.Hom A B} {g : C.Hom B T}
    (first : HEq f (C.id E)) (next : HEq g (C.id E)) : HEq (f ≫ g) (C.id E) := by
  cases a
  cases b
  cases c
  cases eq_of_heq first
  cases eq_of_heq next
  exact heq_of_eq (C.id_then _)

private theorem square_id {A B : C.Obj} {d : Direction} (edge : Edge M d A B) :
    Square M (C.id A) (C.id B) edge edge := by
  cases d with
  | forward => exact (C.id_then edge).trans (C.then_id edge).symm
  | backward => exact (C.id_then edge.val).trans (C.then_id edge.val).symm

private theorem paste {A B U D E F : C.Obj}
    {a : C.Hom A B} {b : C.Hom B U} {i : C.Hom D E} {j : C.Hom E F}
    {p : C.Hom A D} {q : C.Hom B E} {r : C.Hom U F}
    (first : a ≫ q = p ≫ i) (next : b ≫ r = q ≫ j) :
    (a ≫ b) ≫ r = p ≫ (i ≫ j) :=
  (C.assoc a b r).trans ((congrArg (C.thenDo a) next).trans
    ((C.assoc a q j).symm.trans ((congrArg (fun k => k ≫ j) first).trans (C.assoc p i j))))

private theorem square_comp {A B U D E F : C.Obj} {d : Direction}
    {p : Edge M d A D} {q : Edge M d B E} {r : Edge M d U F}
    {a : C.Hom A B} {b : C.Hom B U} {i : C.Hom D E} {j : C.Hom E F}
    (first : Square M a i p q) (next : Square M b j q r) :
    Square M (a ≫ b) (i ≫ j) p r := by
  cases d <;> exact paste first next

/-- The category of fixed-shape zigzags and their actual marked
    ladders, with identity arrows at the two exterior vertices. -/
def category (M : Marking C) (sign : Fin k → Direction) (X Y : C.Obj) : SortCategory.{u,u} where
  Obj := Diagram M sign X Y
  Hom := Move
  id first :=
    ⟨fun i => C.id (first.vertex i), fun i => M.identity (first.vertex i),
      id_heq first.start, id_heq first.finish, fun i => square_id (first.edge i)⟩
  thenDo {first next last} a b :=
    ⟨fun i => a.value i ≫ b.value i, fun i => M.compose (a.marked i) (b.marked i),
      comp_id first.start next.start last.start a.start b.start,
      comp_id first.finish next.finish last.finish a.finish b.finish,
      fun i => square_comp (a.squares i) (b.squares i)⟩
  id_then a := Move.ext fun i => C.id_then (a.value i)
  then_id a := Move.ext fun i => C.then_id (a.value i)
  assoc a b c := Move.ext fun i => C.assoc (a.value i) (b.value i) (c.value i)

/-- Each numbered vertex has its original evaluation functor, whose
    action on a ladder is exactly the marked arrow at that position. -/
def vertexFunctor (M : Marking C) (sign : Fin k → Direction) (X Y : C.Obj) (i : Fin (k+1)) :
    Functor (category M sign X Y) C where
  obj diagram := diagram.vertex i
  map move := move.value i
  map_id _ := rfl
  map_comp _ _ := rfl


/-- Transport fixed shapes along a functor that preserves the
    original marked arrows. The numbered vertices are unchanged. -/
def mapDiagram {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow))
    (diagram : Diagram M sign X Y) : Diagram N sign (F.obj X) (F.obj Y) where
  vertex i := F.obj (diagram.vertex i)
  start := congrArg F.obj diagram.start
  finish := congrArg F.obj diagram.finish
  edge i := Edge.map M N F preserves (diagram.edge i)

section Columns

variable {m n : Nat}

/-- Evaluate a marked column diagram at an actual ordinal row. -/
def rowFunctor (M : Marking C) (r : Fin (n+1)) : Functor (Column.category M n) C where
  obj column := column.diagram.obj r
  map arrow := arrow.component r
  map_id _ := rfl
  map_comp _ _ := rfl

theorem rowFunctor_marked (r : Fin (n+1)) {A B : Column M n} (arrow : Column.Hom A B)
    (marked : (Column.marking M n).weak arrow) : M.weak ((rowFunctor M r).map arrow) :=
  marked r

private def makeEdge {d : Direction} {A B : Column M n}
    (edges : ∀ r : Fin (n+1), Edge M d (A.diagram.obj r) (B.diagram.obj r))
    (squares : ∀ {r t} (vertical : (Nerve.ordinal n).Hom r t),
      Square M (A.diagram.map vertical) (B.diagram.map vertical) (edges r) (edges t)) :
    Edge (Column.marking M n) d A B := by
  cases d with
  | forward => exact ⟨edges, fun vertical => squares vertical⟩
  | backward => exact ⟨⟨fun r => (edges r).val, fun vertical => squares vertical⟩, fun r => (edges r).property⟩

private theorem makeEdge_row {d : Direction} {A B : Column M n}
    (edges : ∀ r : Fin (n+1), Edge M d (A.diagram.obj r) (B.diagram.obj r))
    (squares : ∀ {r t} (vertical : (Nerve.ordinal n).Hom r t),
      Square M (A.diagram.map vertical) (B.diagram.map vertical) (edges r) (edges t))
    (r : Fin (n+1)) :
    Edge.map (Column.marking M n) M (rowFunctor M r) (rowFunctor_marked r) (makeEdge edges squares) = edges r := by
  cases d <;> rfl

private theorem row_square {d : Direction} {A B : Column M n} (arrow : Edge (Column.marking M n) d A B)
    {r t : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom r t) :
    Square M (A.diagram.map vertical) (B.diagram.map vertical)
      (Edge.map (Column.marking M n) M (rowFunctor M r) (rowFunctor_marked r) arrow)
      (Edge.map (Column.marking M n) M (rowFunctor M t) (rowFunctor_marked t) arrow) := by
  cases d with
  | forward => exact arrow.natural vertical
  | backward => exact arrow.val.natural vertical

/-- The numbered vertex of an actual fixed-shape simplex is the
    corresponding marked column, with refinement components as arrows. -/
def columnAt (s : Nerve.Simplex (category M sign X Y) n) (i : Fin (k+1)) : Column M n :=
  ⟨s.comp (vertexFunctor M sign X Y i), fun vertical => (s.map vertical).marked i⟩

private theorem column_start (s : Nerve.Simplex (category M sign X Y) n) :
    columnAt s 0 = Column.constant M n X := by
  apply Column.ext
  refine Functor.ext_pointwise (first := (columnAt s 0).diagram) (next := (Column.constant M n X).diagram)
    (fun row => (s.obj row).start) ?_
  intro _ _ vertical
  exact (s.map vertical).start

private theorem column_finish (s : Nerve.Simplex (category M sign X Y) n) :
    columnAt s (Fin.last k) = Column.constant M n Y := by
  apply Column.ext
  refine Functor.ext_pointwise (first := (columnAt s (Fin.last k)).diagram) (next := (Column.constant M n Y).diagram)
    (fun row => (s.obj row).finish) ?_
  intro _ _ vertical
  exact (s.map vertical).finish

/-- Transpose the nerve of fixed-shape ladders into the actual
    signed diagram in a category of marked columns. -/
def transpose (s : Nerve.Simplex (category M sign X Y) n) :
    Diagram (Column.marking M n) sign (Column.constant M n X) (Column.constant M n Y) where
  vertex := columnAt s
  start := column_start s
  finish := column_finish s
  edge i := makeEdge (fun row => (s.obj row).edge i) (fun vertical => (s.map vertical).squares i)

/-- A transposed edge at a row reads the original fixed-shape horizontal arrow. -/
theorem transpose_edge_row (s : Nerve.Simplex (category M sign X Y) n) (i : Fin k) (r : Fin (n+1)) :
    Edge.map (Column.marking M n) M (rowFunctor M r) (rowFunctor_marked r) ((transpose s).edge i) =
      (s.obj r).edge i :=
  makeEdge_row (A := columnAt s i.castSucc) (B := columnAt s i.succ)
    (fun row => (s.obj row).edge i) (fun vertical => (s.map vertical).squares i) r

private theorem vertical_heq {A B : Column M n} (same : A = B)
    {r t : Fin (n+1)} (vertical : (Nerve.ordinal n).Hom r t) :
    HEq (A.diagram.map vertical) (B.diagram.map vertical) := by
  cases same
  rfl

/-- Reverse the transpose, reading rows and all exact vertical
    ladder components of the original diagram of columns. -/
def read (diagram : Diagram (Column.marking M n) sign (Column.constant M n X) (Column.constant M n Y)) :
    Nerve.Simplex (category M sign X Y) n where
  obj r := mapDiagram M (rowFunctor M r) (rowFunctor_marked r) diagram
  map vertical :=
    ⟨fun i => (diagram.vertex i).diagram.map vertical, fun i => (diagram.vertex i).marked vertical,
      vertical_heq diagram.start vertical, vertical_heq diagram.finish vertical,
      fun i => row_square (diagram.edge i) vertical⟩
  map_id r := Move.ext fun i => (diagram.vertex i).diagram.map_id r
  map_comp a b := Move.ext fun i => (diagram.vertex i).diagram.map_comp a b

theorem read_transpose (s : Nerve.Simplex (category M sign X Y) n) : read (transpose s) = s := by
  have rows (r : Fin (n+1)) : (read (transpose s)).obj r = s.obj r := by
    refine Diagram.ext (first := (read (transpose s)).obj r) (next := s.obj r) rfl ?_
    intro i
    exact heq_of_eq (makeEdge_row (A := columnAt s i.castSucc) (B := columnAt s i.succ)
      (fun row => (s.obj row).edge i) (fun vertical => (s.map vertical).squares i) r)
  refine Functor.ext_pointwise (first := read (transpose s)) (next := s) rows ?_
  intro r t vertical
  exact Move.heq (rows r) (rows t) (fun _ => HEq.rfl)

theorem columns_edge_heq {d : Direction} {A B A' B' : Column M n}
    (start : A = A') (finish : B = B')
    {first : Edge (Column.marking M n) d A B} {next : Edge (Column.marking M n) d A' B'}
    (same : ∀ r, HEq (Edge.map (Column.marking M n) M (rowFunctor M r) (rowFunctor_marked r) first)
      (Edge.map (Column.marking M n) M (rowFunctor M r) (rowFunctor_marked r) next)) :
    HEq first next := by
  cases start
  cases finish
  cases d with
  | forward => exact heq_of_eq (Column.hom_ext fun r => eq_of_heq (same r))
  | backward =>
    apply heq_of_eq
    apply Subtype.ext
    apply Column.hom_ext
    intro r
    have equal := eq_of_heq (same r)
    exact congrArg Subtype.val equal

theorem transpose_read (diagram : Diagram (Column.marking M n) sign (Column.constant M n X) (Column.constant M n Y)) :
    transpose (read diagram) = diagram := by
  have columns (i : Fin (k+1)) : columnAt (read diagram) i = diagram.vertex i := by
    apply Column.ext
    exact Functor.ext_pointwise (first := (columnAt (read diagram) i).diagram) (next := (diagram.vertex i).diagram)
      (fun _ => rfl) (fun _ => HEq.rfl)
  apply Diagram.ext (funext columns)
  intro i
  apply columns_edge_heq (columns i.castSucc) (columns i.succ)
  intro r
  exact heq_of_eq (makeEdge_row (fun r => ((read diagram).obj r).edge i)
    (fun vertical => ((read diagram).map vertical).squares i) r)

private theorem makeEdge_restrict {d : Direction} {A B : Column M n} (shape : Nerve.OrdinalMap m n)
    (edges : ∀ r : Fin (n+1), Edge M d (A.diagram.obj r) (B.diagram.obj r))
    (squares : ∀ {r t} (vertical : (Nerve.ordinal n).Hom r t),
      Square M (A.diagram.map vertical) (B.diagram.map vertical) (edges r) (edges t)) :
    Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) (makeEdge edges squares) =
      makeEdge (A := A.restrict shape) (B := B.restrict shape) (fun r => edges (shape.value r))
        (fun vertical => squares (shape.functor.map vertical)) := by
  cases d <;> rfl

theorem transpose_restrict (s : Nerve.Simplex (category M sign X Y) n) (shape : Nerve.OrdinalMap m n) :
    transpose (Nerve.restrict s shape) =
      mapDiagram (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) (transpose s) := by
  refine Diagram.ext (first := transpose (Nerve.restrict s shape))
    (next := mapDiagram (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked) (transpose s)) rfl ?_
  intro i
  exact heq_of_eq (makeEdge_restrict (A := columnAt s i.castSucc) (B := columnAt s i.succ)
    shape (fun row => (s.obj row).edge i) (fun vertical => (s.map vertical).squares i)).symm

end Columns


section Words

/-- The original signs of an unreduced word, in order and including
    identity arrows. -/
def wordSigns : {A B : C.Obj} → Word M A B → List Direction
  | _, _, .nil _ => []
  | _, _, .cons direction _ tail => direction :: wordSigns tail

/-- Serialize a numbered edge array before reidentifying its endpoints. -/
def arrayWord : {k : Nat} → (vertices : Fin (k+1) → C.Obj) → (signs : Fin k → Direction) →
    ((i : Fin k) → Edge M (signs i) (vertices i.castSucc) (vertices i.succ)) →
    Word M (vertices 0) (vertices (Fin.last k))
  | 0, vertices, _, _ => .nil (vertices 0)
  | _+1, vertices, signs, edges =>
    .cons (signs 0) (edges 0)
      (arrayWord (fun i => vertices i.succ) (fun i => signs i.succ) (fun i => edges i.succ))

theorem arrayWord_signs : ∀ {k} (vertices : Fin (k+1) → C.Obj) (signs : Fin k → Direction)
    (edges : (i : Fin k) → Edge M (signs i) (vertices i.castSucc) (vertices i.succ)),
    wordSigns (arrayWord vertices signs edges) = List.ofFn signs
  | 0, _, _, _ => List.ofFn_zero.symm
  | _+1, vertices, signs, edges =>
    (congrArg (List.cons (signs 0)) (arrayWord_signs (fun i => vertices i.succ) (fun i => signs i.succ)
      (fun i => edges i.succ))).trans List.ofFn_succ.symm

private def relabel {A B A' B' : C.Obj} (start : A = A') (finish : B = B') (word : Word M A B) : Word M A' B' := by
  cases start
  cases finish
  exact word

/-- Serialize a fixed sign diagram as the original unreduced Word,
    retaining its literal named endpoints. -/
def toWord (diagram : Diagram M sign X Y) : Word M X Y :=
  relabel diagram.start diagram.finish (arrayWord diagram.vertex sign diagram.edge)

theorem toWord_signs (diagram : Diagram M sign X Y) : wordSigns (toWord diagram) = List.ofFn sign := by
  obtain ⟨vertices, start, finish, edges⟩ := diagram
  subst X
  subst Y
  exact arrayWord_signs vertices sign edges

private theorem arrayWord_map {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow)) :
    ∀ {k} (vertices : Fin (k+1) → C.Obj) (signs : Fin k → Direction)
      (edges : (i : Fin k) → Edge M (signs i) (vertices i.castSucc) (vertices i.succ)),
      (arrayWord vertices signs edges).map N F preserves =
        arrayWord (fun i => F.obj (vertices i)) signs (fun i => Edge.map M N F preserves (edges i))
  | 0, _, _, _ => rfl
  | _+1, vertices, signs, edges =>
    congrArg (Word.cons (signs 0) (Edge.map M N F preserves (edges 0)))
      (arrayWord_map N F preserves (fun i => vertices i.succ) (fun i => signs i.succ) (fun i => edges i.succ))

theorem toWord_map {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
    (preserves : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow))
    (diagram : Diagram M sign X Y) :
    (toWord diagram).map N F preserves = toWord (mapDiagram N F preserves diagram) := by
  obtain ⟨vertices, start, finish, edges⟩ := diagram
  subst X
  subst Y
  exact arrayWord_map N F preserves vertices sign edges

/-- The all-degree word of a strict fixed-shape ladder simplex. -/
def nerveWord {n : Nat} (s : Nerve.Simplex (category M sign X Y) n) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  toWord (transpose s)

theorem nerveWord_signs {n : Nat} (s : Nerve.Simplex (category M sign X Y) n) :
    wordSigns (nerveWord s) = List.ofFn sign :=
  toWord_signs (transpose s)

/-- Routing a fixed-shape ladder into its whole word commutes with
    every ordinal operator, including degeneracies. -/
theorem nerveWord_restrict {m n : Nat} (s : Nerve.Simplex (category M sign X Y) n) (shape : Nerve.OrdinalMap m n) :
    (nerveWord s).map (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ marked => Column.restrict_marked shape marked) =
      nerveWord (Nerve.restrict s shape) :=
  (toWord_map (Column.marking M m) (Column.restrictFunctor M shape)
    (fun _ marked => Column.restrict_marked shape marked) (transpose s)).trans
    (congrArg toWord (transpose_restrict s shape).symm)


/-- Recover the numbered sign at each position of an existing word. -/
def wordDirection : {A B : C.Obj} → (word : Word M A B) → Fin word.length → Direction
  | _, _, .nil _ => Fin.elim0
  | _, _, .cons direction _ tail => Fin.cases direction (wordDirection tail)

/-- Recover the original successive vertices of an existing word. -/
def wordVertex : {A B : C.Obj} → (word : Word M A B) → Fin (word.length + 1) → C.Obj
  | _, _, .nil X => fun _ => X
  | A, _, .cons _ _ tail => Fin.cases A (wordVertex tail)

theorem wordVertex_start {A B : C.Obj} (word : Word M A B) : wordVertex word 0 = A := by
  cases word <;> rfl

theorem wordVertex_finish {A B : C.Obj} (word : Word M A B) : wordVertex word (Fin.last word.length) = B := by
  induction word with
  | nil => rfl
  | cons _ _ _ ih => exact ih

private def relabelEdge {A B A' B' : C.Obj} {direction : Direction}
    (start : A = A') (finish : B = B') (edge : Edge M direction A B) : Edge M direction A' B' := by
  cases start
  cases finish
  exact edge

/-- Recover the exact signed edge between the two numbered original
    vertices. The only transports identify the named endpoint objects. -/
def wordEdge : {A B : C.Obj} → (word : Word M A B) → (i : Fin word.length) →
    Edge M (wordDirection word i) (wordVertex word i.castSucc) (wordVertex word i.succ)
  | _, _, .nil _ => fun i => (Nat.not_lt_zero i.val i.isLt).elim
  | _, _, .cons _ edge tail =>
    Fin.cases (relabelEdge rfl (wordVertex_start tail).symm edge) (wordEdge tail)

def ofWord {A B : C.Obj} (word : Word M A B) : Diagram M (wordDirection word) A B :=
  ⟨wordVertex word, wordVertex_start word, wordVertex_finish word, wordEdge word⟩

private theorem relabel_cons {A B B' D D' : C.Obj} {d : Direction}
    (head : Edge M d A B) (tail : Word M B' D) (start : B' = B) (finish : D = D') :
    relabel rfl finish (.cons d (relabelEdge rfl start.symm head) tail) =
      .cons d head (relabel start finish tail) := by
  cases start
  cases finish
  rfl

/-- Reading out a word's numbered data and then serializing them
    returns the original word before any reduction. -/
theorem toWord_ofWord {A B : C.Obj} (word : Word M A B) : toWord (ofWord word) = word := by
  induction word with
  | nil => rfl
  | cons direction head tail ih =>
    exact (relabel_cons head (arrayWord (wordVertex tail) (wordDirection tail) (wordEdge tail))
      (wordVertex_start tail) (wordVertex_finish tail)).trans (congrArg (Word.cons direction head) ih)

end Words

end SyntacticCwF.Hammock.FixedShapes
