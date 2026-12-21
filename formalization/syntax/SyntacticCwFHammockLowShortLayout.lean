import SyntacticCwFHammockLowIdentitySeam
import SyntacticCwFHammockForwardArrays

namespace SyntacticCwF.Hammock.LowCompression.ShortLayout

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open FixedShapes (Diagram Move Square)
open IdentitySeam (Short)

universe u v
variable {C : SortCategory.{u,u}} {M : Marking C} {k l : Nat} {X Y : C.Obj}

/-- The first edge goes backward and all later edges go forward. -/
def signs (k l : Nat) : Fin (k+l+2) → Direction := Fin.cases .backward (fun _ => .forward)

private theorem vertexBound (k l : Nat) : (k+1)+(l+1) = k+l+2 := by omega
private theorem edgeBound (k l : Nat) : (k+1)+l = k+l+1 := by omega

def initialVertex (k l : Nat) (i : Fin (k+1)) : Fin (k+l+3) :=
  ((i.castAdd (l+1)).cast (vertexBound k l)).succ

def suffixVertex (k l : Nat) (i : Fin (l+1)) : Fin (k+l+3) :=
  ((Fin.natAdd (k+1) i).cast (vertexBound k l)).succ

def initialEdge (k l : Nat) (i : Fin k) : Fin (k+l+2) :=
  ((i.castSucc.castAdd l).cast (edgeBound k l)).succ

def joinEdge (k l : Nat) : Fin (k+l+2) :=
  (((Fin.last k).castAdd l).cast (edgeBound k l)).succ

def suffixEdge (k l : Nat) (i : Fin l) : Fin (k+l+2) :=
  ((Fin.natAdd (k+1) i).cast (edgeBound k l)).succ

private theorem suffix_finish (k l : Nat) : suffixVertex k l (Fin.last l) = Fin.last (k+l+2) := by
  apply Fin.ext
  change k + 1 + l + 1 = k + l + 2
  omega

private def vertexCases {P : Fin (k+l+3) → Sort v} (zero : P 0)
    (initial : ∀ i, P (initialVertex k l i)) (suffix : ∀ i, P (suffixVertex k l i)) : ∀ i, P i :=
  Fin.cases zero fun i => Fin.addCases (motive := fun j => P (j.cast (vertexBound k l)).succ)
    initial suffix (i.cast (vertexBound k l).symm)

private theorem vertexCases_initial {P : Fin (k+l+3) → Sort v} {zero : P 0}
    {initial : ∀ i, P (initialVertex k l i)} {suffix : ∀ i, P (suffixVertex k l i)} (i : Fin (k+1)) :
    vertexCases zero initial suffix (initialVertex k l i) = initial i := by
  change Fin.addCases (motive := fun j => P (j.cast (vertexBound k l)).succ) initial suffix (i.castAdd (l+1)) = initial i
  exact Fin.addCases_left i

private theorem vertexCases_suffix {P : Fin (k+l+3) → Sort v} {zero : P 0}
    {initial : ∀ i, P (initialVertex k l i)} {suffix : ∀ i, P (suffixVertex k l i)} (i : Fin (l+1)) :
    vertexCases zero initial suffix (suffixVertex k l i) = suffix i := by
  change Fin.addCases (motive := fun j => P (j.cast (vertexBound k l)).succ) initial suffix (Fin.natAdd (k+1) i) = suffix i
  exact Fin.addCases_right i

private def edgeCases {P : Fin (k+l+2) → Sort v} (zero : P 0) (initial : ∀ i, P (initialEdge k l i))
    (join : P (joinEdge k l)) (suffix : ∀ i, P (suffixEdge k l i)) : ∀ i, P i :=
  Fin.cases zero fun i => Fin.addCases (motive := fun j => P (j.cast (edgeBound k l)).succ)
    (Fin.lastCases (motive := fun j => P ((j.castAdd l).cast (edgeBound k l)).succ) join initial) suffix
    (i.cast (edgeBound k l).symm)

private theorem edgeCases_initial {P : Fin (k+l+2) → Sort v} {zero : P 0} {initial : ∀ i, P (initialEdge k l i)}
    {join : P (joinEdge k l)} {suffix : ∀ i, P (suffixEdge k l i)} (i : Fin k) :
    edgeCases zero initial join suffix (initialEdge k l i) = initial i := by
  change Fin.addCases (motive := fun j => P (j.cast (edgeBound k l)).succ)
    (Fin.lastCases (motive := fun j => P ((j.castAdd l).cast (edgeBound k l)).succ) join initial) suffix
    (i.castSucc.castAdd l) = initial i
  exact (Fin.addCases_left i.castSucc).trans (Fin.lastCases_castSucc i)

private theorem edgeCases_join {P : Fin (k+l+2) → Sort v} {zero : P 0} {initial : ∀ i, P (initialEdge k l i)}
    {join : P (joinEdge k l)} {suffix : ∀ i, P (suffixEdge k l i)} :
    edgeCases zero initial join suffix (joinEdge k l) = join := by
  change Fin.addCases (motive := fun j => P (j.cast (edgeBound k l)).succ)
    (Fin.lastCases (motive := fun j => P ((j.castAdd l).cast (edgeBound k l)).succ) join initial) suffix
    ((Fin.last k).castAdd l) = join
  exact (Fin.addCases_left (Fin.last k)).trans Fin.lastCases_last

private theorem edgeCases_suffix {P : Fin (k+l+2) → Sort v} {zero : P 0} {initial : ∀ i, P (initialEdge k l i)}
    {join : P (joinEdge k l)} {suffix : ∀ i, P (suffixEdge k l i)} (i : Fin l) :
    edgeCases zero initial join suffix (suffixEdge k l i) = suffix i := by
  change Fin.addCases (motive := fun j => P (j.cast (edgeBound k l)).succ)
    (Fin.lastCases (motive := fun j => P ((j.castAdd l).cast (edgeBound k l)).succ) join initial) suffix
    (Fin.natAdd (k+1) i) = suffix i
  exact Fin.addCases_right i

private def vertices (row : Short M k l X Y) : Fin (k+l+3) → C.Obj :=
  vertexCases X row.initial.obj row.suffix.obj

private theorem vertices_zero (row : Short M k l X Y) : vertices row 0 = X := rfl

private theorem vertices_initial (row : Short M k l X Y) (i : Fin (k+1)) :
    vertices row (initialVertex k l i) = row.initial.obj i :=
  vertexCases_initial (k := k) (l := l) (P := fun _ => C.Obj) (zero := X)
    (initial := row.initial.obj) (suffix := row.suffix.obj) i

private theorem vertices_suffix (row : Short M k l X Y) (i : Fin (l+1)) :
    vertices row (suffixVertex k l i) = row.suffix.obj i :=
  vertexCases_suffix (k := k) (l := l) (P := fun _ => C.Obj) (zero := X)
    (initial := row.initial.obj) (suffix := row.suffix.obj) i

private theorem suffixEdge_next (i : Fin l) : (suffixEdge k l i).succ = suffixVertex k l i.succ := by
  apply Fin.ext
  change (k+1+i.val)+1+1 = k+1+(i.val+1)+1
  omega

private def castEdge {first last first' last' : C.Obj} (a : first = first') (b : last = last')
    {direction : Direction} (edge : Edge M direction first last) : Edge M direction first' last' := by
  subst first'
  subst last'
  exact edge

private theorem castEdge_heq {first last first' last' : C.Obj} (a : first = first') (b : last = last')
    {direction : Direction} (edge : Edge M direction first last) : HEq (castEdge a b edge) edge := by
  subst first'
  subst last'
  rfl

private abbrev SlotEdge (row : Short M k l X Y) (i : Fin (k+l+2)) :=
  Edge M (signs k l i) (vertices row i.castSucc) (vertices row i.succ)

private def laidLeft (row : Short M k l X Y) : SlotEdge row 0 :=
  castEdge (vertices_zero row).symm (vertices_initial row 0).symm (direction := .backward) ⟨row.left, row.leftMarked⟩

private def laidInitial (row : Short M k l X Y) (i : Fin k) : SlotEdge row (initialEdge k l i) :=
  castEdge (vertices_initial row i.castSucc).symm (vertices_initial row i.succ).symm
    (direction := .forward) ((ForwardArrays.ofNerve row.initial).edge i)

private def laidJoin (row : Short M k l X Y) : SlotEdge row (joinEdge k l) :=
  castEdge (vertices_initial row (Fin.last k)).symm (vertices_suffix row 0).symm (direction := .forward) row.join

private def laidSuffix (row : Short M k l X Y) (i : Fin l) : SlotEdge row (suffixEdge k l i) :=
  castEdge (vertices_suffix row i.castSucc).symm
    (((congrArg (vertices row) (suffixEdge_next (k := k) i)).trans (vertices_suffix row i.succ)).symm)
    (direction := .forward) ((ForwardArrays.ofNerve row.suffix).edge i)

private def edges (row : Short M k l X Y) (i : Fin (k+l+2)) : SlotEdge row i :=
  edgeCases (P := SlotEdge row) (laidLeft row) (laidInitial row) (laidJoin row) (laidSuffix row) i

/-- The numbered original short zigzag, with its two forward strings and original joining arrow. -/
def toDiagram (row : Short M k l X Y) : Diagram M (signs k l) X Y where
  vertex := vertices row
  start := rfl
  finish := (congrArg (vertices row) (suffix_finish k l).symm).trans ((vertices_suffix row _).trans row.finish)
  edge := edges row

@[simp] theorem toDiagram_initial (row : Short M k l X Y) (i : Fin (k+1)) :
    (toDiagram row).vertex (initialVertex k l i) = row.initial.obj i :=
  vertices_initial row i

@[simp] theorem toDiagram_suffix (row : Short M k l X Y) (i : Fin (l+1)) :
    (toDiagram row).vertex (suffixVertex k l i) = row.suffix.obj i :=
  vertices_suffix row i

theorem toDiagram_left (row : Short M k l X Y) :
    HEq ((toDiagram row).edge 0) (⟨row.left, row.leftMarked⟩ : Edge M .backward X (row.initial.obj 0)) :=
  castEdge_heq (vertices_zero row).symm (vertices_initial row 0).symm _

theorem toDiagram_initial_edge (row : Short M k l X Y) (i : Fin k) :
    HEq ((toDiagram row).edge (initialEdge k l i)) ((ForwardArrays.ofNerve row.initial).edge i) := by
  have read : edges row (initialEdge k l i) = laidInitial row i :=
    edgeCases_initial (P := SlotEdge row) (zero := laidLeft row) (initial := laidInitial row)
      (join := laidJoin row) (suffix := laidSuffix row) i
  exact (heq_of_eq read).trans (castEdge_heq (M := M) _ _ (direction := .forward) _)

theorem toDiagram_join (row : Short M k l X Y) : HEq ((toDiagram row).edge (joinEdge k l)) row.join := by
  have read : edges row (joinEdge k l) = laidJoin row :=
    edgeCases_join (P := SlotEdge row) (zero := laidLeft row) (initial := laidInitial row)
      (join := laidJoin row) (suffix := laidSuffix row)
  exact (heq_of_eq read).trans (castEdge_heq (M := M) _ _ (direction := .forward) _)

theorem toDiagram_suffix_edge (row : Short M k l X Y) (i : Fin l) :
    HEq ((toDiagram row).edge (suffixEdge k l i)) ((ForwardArrays.ofNerve row.suffix).edge i) := by
  have read : edges row (suffixEdge k l i) = laidSuffix row i :=
    edgeCases_suffix (P := SlotEdge row) (zero := laidLeft row) (initial := laidInitial row)
      (join := laidJoin row) (suffix := laidSuffix row) i
  exact (heq_of_eq read).trans (castEdge_heq (M := M) _ _ (direction := .forward) _)

private def castHom {first last first' last' : C.Obj} (a : first = first') (b : last = last')
    (arrow : C.Hom first last) : C.Hom first' last' := by
  subst first'
  subst last'
  exact arrow

private theorem castHom_heq {first last first' last' : C.Obj} (a : first = first') (b : last = last')
    (arrow : C.Hom first last) : HEq (castHom a b arrow) arrow := by
  subst first'
  subst last'
  rfl

private theorem marked_heq {A B A' B' : C.Obj} (source : A = A') (target : B = B')
    {first : C.Hom A B} {next : C.Hom A' B'} (same : HEq first next) (marked : M.weak next) : M.weak first := by
  cases source
  cases target
  cases eq_of_heq same
  exact marked

private theorem square_heq {A B A' B' C₁ D₁ C₂ D₂ : C.Obj} {direction : Direction}
    (sa : A = A') (sb : B = B') (ta : C₁ = C₂) (tb : D₁ = D₂)
    {first : Edge M direction A B} {first' : Edge M direction A' B'}
    {next : Edge M direction C₁ D₁} {next' : Edge M direction C₂ D₂}
    {left : C.Hom A C₁} {left' : C.Hom A' C₂} {right : C.Hom B D₁} {right' : C.Hom B' D₂}
    (readsFirst : HEq first first') (readsNext : HEq next next') (readsLeft : HEq left left') (readsRight : HEq right right')
    (square : Square M left' right' first' next') : Square M left right first next := by
  cases sa
  cases sb
  cases ta
  cases tb
  cases eq_of_heq readsFirst
  cases eq_of_heq readsNext
  cases eq_of_heq readsLeft
  cases eq_of_heq readsRight
  exact square

private theorem indexed_heq {I : Type} {P : I → Sort v} (f : ∀ i, P i) {i j : I} (equal : i = j) : HEq (f i) (f j) := by
  cases equal
  rfl

variable {first next last : Short M k l X Y}

private abbrev ShortMove (first next : Short M k l X Y) := LowCompression.Row.Move first.insert next.insert

private def moveZero (first next : Short M k l X Y) : C.Hom (vertices first 0) (vertices next 0) :=
  castHom (vertices_zero first).symm (vertices_zero next).symm (C.id X)

private def moveInitial (move : ShortMove first next) (i : Fin (k+1)) :
    C.Hom (vertices first (initialVertex k l i)) (vertices next (initialVertex k l i)) :=
  castHom (vertices_initial first i).symm (vertices_initial next i).symm (move.initial.component i)

private def moveSuffix (move : ShortMove first next) (i : Fin (l+1)) :
    C.Hom (vertices first (suffixVertex k l i)) (vertices next (suffixVertex k l i)) :=
  castHom (vertices_suffix first i).symm (vertices_suffix next i).symm (move.suffix.component i)

private def values (move : ShortMove first next) (i : Fin (k+l+3)) : C.Hom (vertices first i) (vertices next i) :=
  vertexCases (P := fun j => C.Hom (vertices first j) (vertices next j))
    (moveZero first next) (moveInitial move) (moveSuffix move) i

private theorem values_zero (move : ShortMove first next) : HEq (values move 0) (C.id X) :=
  castHom_heq (vertices_zero first).symm (vertices_zero next).symm (C.id X)

private theorem values_initial (move : ShortMove first next) (i : Fin (k+1)) :
    HEq (values move (initialVertex k l i)) (move.initial.component i) := by
  have read : values move (initialVertex k l i) = moveInitial move i :=
    vertexCases_initial (P := fun j => C.Hom (vertices first j) (vertices next j))
      (zero := moveZero first next) (initial := moveInitial move) (suffix := moveSuffix move) i
  exact (heq_of_eq read).trans (castHom_heq _ _ _)

private theorem values_suffix (move : ShortMove first next) (i : Fin (l+1)) :
    HEq (values move (suffixVertex k l i)) (move.suffix.component i) := by
  have read : values move (suffixVertex k l i) = moveSuffix move i :=
    vertexCases_suffix (P := fun j => C.Hom (vertices first j) (vertices next j))
      (zero := moveZero first next) (initial := moveInitial move) (suffix := moveSuffix move) i
  exact (heq_of_eq read).trans (castHom_heq _ _ _)

/-- A short ladder uses its original marked components and adjacent commuting squares. -/
def toMove (move : ShortMove first next) : Move (toDiagram first) (toDiagram next) where
  value := values move
  marked := vertexCases
    (P := fun i => M.weak (values move i))
    (marked_heq (vertices_zero first) (vertices_zero next) (values_zero move) (M.identity X))
    (fun i => marked_heq (vertices_initial first i) (vertices_initial next i) (values_initial move i) (move.prefixMarked i))
    (fun i => marked_heq (vertices_suffix first i) (vertices_suffix next i) (values_suffix move i) (move.suffixMarked i))
  start := values_zero move
  finish := (indexed_heq (values move) (suffix_finish k l).symm).trans ((values_suffix move (Fin.last l)).trans move.finish)
  squares := edgeCases (P := fun i => Square M (values move i.castSucc) (values move i.succ)
    ((toDiagram first).edge i) ((toDiagram next).edge i))
    (square_heq (vertices_zero first) (vertices_initial first 0) (vertices_zero next) (vertices_initial next 0)
      (toDiagram_left first) (toDiagram_left next) (values_zero move) (values_initial move 0)
      ((move.left).trans (C.then_id first.left).symm))
    (fun i => square_heq (vertices_initial first i.castSucc) (vertices_initial first i.succ)
      (vertices_initial next i.castSucc) (vertices_initial next i.succ) (toDiagram_initial_edge first i) (toDiagram_initial_edge next i)
      (values_initial move i.castSucc) (values_initial move i.succ) (move.initial.natural ⟨Nat.le_succ i.val⟩).symm)
    (square_heq (vertices_initial first (Fin.last k)) (vertices_suffix first 0)
      (vertices_initial next (Fin.last k)) (vertices_suffix next 0) (toDiagram_join first) (toDiagram_join next)
      (values_initial move (Fin.last k)) (values_suffix move 0)
      (move.last.trans (congrArg (C.thenDo first.join) (Short.seamMove move))))
    (fun i => square_heq (vertices_suffix first i.castSucc)
      ((congrArg (vertices first) (suffixEdge_next i)).trans (vertices_suffix first i.succ)) (vertices_suffix next i.castSucc)
      ((congrArg (vertices next) (suffixEdge_next i)).trans (vertices_suffix next i.succ))
      (toDiagram_suffix_edge first i) (toDiagram_suffix_edge next i) (values_suffix move i.castSucc)
      ((indexed_heq (values move) (suffixEdge_next i)).trans (values_suffix move i.succ))
      (move.suffix.natural ⟨Nat.le_succ i.val⟩).symm)

theorem toMove_zero (move : ShortMove first next) : HEq ((toMove move).value 0) (C.id X) := values_zero move

theorem toMove_initial (move : ShortMove first next) (i : Fin (k+1)) :
    HEq ((toMove move).value (initialVertex k l i)) (move.initial.component i) := values_initial move i

theorem toMove_suffix (move : ShortMove first next) (i : Fin (l+1)) :
    HEq ((toMove move).value (suffixVertex k l i)) (move.suffix.component i) := values_suffix move i

private theorem id_heq {A B : C.Obj} (equal : A = B) : HEq (C.id A) (C.id B) := by
  cases equal
  rfl

private theorem thenDo_heq {A B D A' B' D' : C.Obj} (a : A = A') (b : B = B') (d : D = D')
    {f : C.Hom A B} {f' : C.Hom A' B'} {g : C.Hom B D} {g' : C.Hom B' D'}
    (first : HEq f f') (last : HEq g g') : HEq (C.thenDo f g) (C.thenDo f' g') := by
  cases a
  cases b
  cases d
  cases eq_of_heq first
  cases eq_of_heq last
  rfl

/-- The short-row category maps to the literal fixed sign shape. -/
def toFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (Short.category M k l X Y) (FixedShapes.category M (signs k l) X Y) where
  obj := toDiagram
  map := toMove
  map_id row := Move.ext <| vertexCases
    (P := fun i => (toMove ((Short.category M k l X Y).id row)).value i =
      ((FixedShapes.category M (signs k l) X Y).id (toDiagram row)).value i)
    (eq_of_heq ((values_zero ((Short.category M k l X Y).id row)).trans (id_heq (vertices_zero row).symm)))
    (fun i => eq_of_heq ((values_initial ((Short.category M k l X Y).id row) i).trans (id_heq (vertices_initial row i).symm)))
    (fun i => eq_of_heq ((values_suffix ((Short.category M k l X Y).id row) i).trans (id_heq (vertices_suffix row i).symm)))
  map_comp {first next last} f g := Move.ext <| vertexCases
    (P := fun i => (toMove ((Short.category M k l X Y).thenDo f g)).value i = C.thenDo ((toMove f).value i) ((toMove g).value i))
    (eq_of_heq ((values_zero ((Short.category M k l X Y).thenDo f g)).trans ((heq_of_eq (C.id_then (C.id X))).symm.trans
      (thenDo_heq (vertices_zero first).symm (vertices_zero next).symm (vertices_zero last).symm
        (values_zero f).symm (values_zero g).symm))))
    (fun i => eq_of_heq ((values_initial ((Short.category M k l X Y).thenDo f g) i).trans
      (thenDo_heq (vertices_initial first i).symm (vertices_initial next i).symm (vertices_initial last i).symm
        (values_initial f i).symm (values_initial g i).symm)))
    (fun i => eq_of_heq ((values_suffix ((Short.category M k l X Y).thenDo f g) i).trans
      (thenDo_heq (vertices_suffix first i).symm (vertices_suffix next i).symm (vertices_suffix last i).symm
        (values_suffix f i).symm (values_suffix g i).symm)))

private abbrev ShortDiagram (M : Marking C) (k l : Nat) (X Y : C.Obj) := Diagram M (signs k l) X Y

private def initialArray (diagram : ShortDiagram M k l X Y) : ForwardArrays.Array C k where
  vertex i := diagram.vertex (initialVertex k l i)
  edge i := diagram.edge (initialEdge k l i)

private def suffixArray (diagram : ShortDiagram M k l X Y) : ForwardArrays.Array C l where
  vertex i := diagram.vertex (suffixVertex k l i)
  edge i := castHom rfl (congrArg diagram.vertex (suffixEdge_next (k := k) i)) (diagram.edge (suffixEdge k l i))

private def readLeft (diagram : ShortDiagram M k l X Y) : C.Hom ((initialArray diagram).vertex 0) X :=
  castHom rfl diagram.start (diagram.edge 0).val

private theorem readLeft_heq (diagram : ShortDiagram M k l X Y) :
    HEq (readLeft diagram) (diagram.edge 0).val := castHom_heq rfl diagram.start _

/-- Recover both original forward strings from their adjacent arrows, including the
original left arrow and the joining forward arrow. -/
def fromDiagram (diagram : ShortDiagram M k l X Y) : Short M k l X Y where
  initial := (initialArray diagram).toNerve
  left := readLeft diagram
  leftMarked := marked_heq rfl diagram.start.symm (readLeft_heq diagram) (diagram.edge 0).property
  suffix := (suffixArray diagram).toNerve
  finish := (congrArg diagram.vertex (suffix_finish k l)).trans diagram.finish
  join := diagram.edge (joinEdge k l)

private theorem array_ext {n : Nat} {a b : ForwardArrays.Array C n} (objects : a.vertex = b.vertex)
    (arrows : ∀ i, HEq (a.edge i) (b.edge i)) : a = b := by
  cases a
  cases b
  cases objects
  have equal := funext fun i => eq_of_heq (arrows i)
  cases equal
  rfl

private theorem array_edge_heq {n : Nat} {first next : ForwardArrays.Array C n} (same : first = next) (i : Fin n) :
    HEq (first.edge i) (next.edge i) := by
  cases same
  rfl

private theorem backward_values_heq {A B A' B' : C.Obj} (source : A = A') (target : B = B')
    {first : Edge M .backward A B} {next : Edge M .backward A' B'} (reads : HEq first next) : HEq first.val next.val := by
  cases source
  cases target
  cases eq_of_heq reads
  rfl

private theorem backward_edge_heq {A B A' B' : C.Obj} (source : A = A') (target : B = B')
    {first : Edge M .backward A B} {next : Edge M .backward A' B'} (reads : HEq first.val next.val) : HEq first next := by
  cases source
  cases target
  exact heq_of_eq (Subtype.ext (eq_of_heq reads))

private theorem short_ext {first next : Short M k l X Y} (initial : first.initial = next.initial)
    (suffix : first.suffix = next.suffix) (left : HEq first.left next.left) (join : HEq first.join next.join) : first = next := by
  cases first
  cases next
  cases initial
  cases suffix
  cases eq_of_heq left
  cases eq_of_heq join
  rfl

@[simp] theorem fromDiagram_toDiagram (row : Short M k l X Y) : fromDiagram (toDiagram row) = row := by
  have initial : initialArray (toDiagram row) = ForwardArrays.ofNerve row.initial :=
    array_ext (funext (toDiagram_initial row)) (toDiagram_initial_edge row)
  have suffix : suffixArray (toDiagram row) = ForwardArrays.ofNerve row.suffix := by
    apply array_ext (funext (toDiagram_suffix row))
    intro i
    exact (castHom_heq rfl (congrArg (toDiagram row).vertex (suffixEdge_next i)) ((toDiagram row).edge (suffixEdge k l i))).trans
      (toDiagram_suffix_edge row i)
  have left := (readLeft_heq (toDiagram row)).trans (backward_values_heq (toDiagram row).start
    (toDiagram_initial row 0) (toDiagram_left row))
  exact short_ext ((congrArg ForwardArrays.Array.toNerve initial).trans (ForwardArrays.toNerve_ofNerve row.initial))
    ((congrArg ForwardArrays.Array.toNerve suffix).trans (ForwardArrays.toNerve_ofNerve row.suffix)) left (toDiagram_join row)

@[simp] theorem toDiagram_fromDiagram (diagram : ShortDiagram M k l X Y) : toDiagram (fromDiagram diagram) = diagram := by
  have vertexEq : (toDiagram (fromDiagram diagram)).vertex = diagram.vertex := by
    funext i
    exact vertexCases (P := fun j => (toDiagram (fromDiagram diagram)).vertex j = diagram.vertex j)
      diagram.start.symm (toDiagram_initial (fromDiagram diagram)) (toDiagram_suffix (fromDiagram diagram)) i
  refine Diagram.ext vertexEq fun i => edgeCases
    (P := fun j => HEq ((toDiagram (fromDiagram diagram)).edge j) (diagram.edge j)) ?_ ?_ ?_ ?_ i
  · apply backward_edge_heq (congrFun vertexEq 0) (congrFun vertexEq (0 : Fin (k+l+2)).succ)
    exact (backward_values_heq (toDiagram (fromDiagram diagram)).start (toDiagram_initial (fromDiagram diagram) 0)
      (toDiagram_left (fromDiagram diagram))).trans (readLeft_heq diagram)
  · intro j
    exact (toDiagram_initial_edge (fromDiagram diagram) j).trans
      (array_edge_heq (ForwardArrays.ofNerve_toNerve (initialArray diagram)) j)
  · exact toDiagram_join (fromDiagram diagram)
  · intro j
    exact (toDiagram_suffix_edge (fromDiagram diagram) j).trans
      ((array_edge_heq (ForwardArrays.ofNerve_toNerve (suffixArray diagram)) j).trans
        (castHom_heq rfl (congrArg diagram.vertex (suffixEdge_next j)) (diagram.edge (suffixEdge k l j))))

variable {firstDiagram nextDiagram : ShortDiagram M k l X Y}

private def initialAdjacent (move : Move firstDiagram nextDiagram) :
    ForwardArrays.AdjacentMap (initialArray firstDiagram) (initialArray nextDiagram) where
  component i := move.value (initialVertex k l i)
  square i := (move.squares (initialEdge k l i)).symm

private def suffixAdjacent (move : Move firstDiagram nextDiagram) :
    ForwardArrays.AdjacentMap (suffixArray firstDiagram) (suffixArray nextDiagram) where
  component i := move.value (suffixVertex k l i)
  square i := by
    have source := congrArg firstDiagram.vertex (suffixEdge_next (k := k) i)
    have target := congrArg nextDiagram.vertex (suffixEdge_next (k := k) i)
    have reads : Square M (d := .forward)
        (move.value (suffixVertex k l i.castSucc)) (move.value (suffixVertex k l i.succ))
        ((suffixArray firstDiagram).edge i) ((suffixArray nextDiagram).edge i) :=
      square_heq rfl source.symm rfl target.symm
        (castHom_heq rfl source (firstDiagram.edge (suffixEdge k l i)))
        (castHom_heq rfl target (nextDiagram.edge (suffixEdge k l i))) HEq.rfl
        (indexed_heq move.value (suffixEdge_next (k := k) i).symm) (move.squares (suffixEdge k l i))
    exact reads.symm

private theorem fromMove_left (move : Move firstDiagram nextDiagram) :
    C.thenDo (move.value (initialVertex k l 0)) (readLeft nextDiagram) = readLeft firstDiagram := by
  have left : Square M (d := .backward) (C.id X) (move.value (initialVertex k l 0))
      (⟨readLeft firstDiagram, (fromDiagram firstDiagram).leftMarked⟩ : Edge M .backward X ((initialArray firstDiagram).vertex 0))
      (⟨readLeft nextDiagram, (fromDiagram nextDiagram).leftMarked⟩ : Edge M .backward X ((initialArray nextDiagram).vertex 0)) :=
    square_heq firstDiagram.start.symm rfl nextDiagram.start.symm rfl
      (backward_edge_heq (first := ⟨readLeft firstDiagram, (fromDiagram firstDiagram).leftMarked⟩)
        firstDiagram.start.symm rfl (readLeft_heq firstDiagram))
      (backward_edge_heq (first := ⟨readLeft nextDiagram, (fromDiagram nextDiagram).leftMarked⟩)
        nextDiagram.start.symm rfl (readLeft_heq nextDiagram)) move.start.symm HEq.rfl (move.squares 0)
  exact left.trans (C.then_id _)

/-- Read a fixed-shape ladder as the short ladder, using its suffix entry for the seam
component and recovering both natural transformations from their adjacent squares. -/
def fromMove (move : Move firstDiagram nextDiagram) : ShortMove (fromDiagram firstDiagram) (fromDiagram nextDiagram) where
  initial := (initialAdjacent move).toTransformation
  prefixMarked i := move.marked (initialVertex k l i)
  tip := move.value (suffixVertex k l 0)
  tipMarked := move.marked (suffixVertex k l 0)
  suffix := (suffixAdjacent move).toTransformation
  suffixMarked i := move.marked (suffixVertex k l i)
  finish := (indexed_heq move.value (suffix_finish k l)).trans move.finish
  left := fromMove_left move
  last := move.squares (joinEdge k l)
  backward := (C.then_id _).trans (C.id_then _).symm

/-- The reverse layout reads each numbered vertex and each signed square. -/
def fromFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    Functor (FixedShapes.category M (signs k l) X Y) (Short.category M k l X Y) where
  obj := fromDiagram
  map := fromMove
  map_id _ := LowCompression.Row.Move.ext (fun _ => rfl) rfl (fun _ => rfl)
  map_comp _ _ := LowCompression.Row.Move.ext (fun _ => rfl) rfl (fun _ => rfl)

private theorem shortMove_heq {a b a' b' : Short M k l X Y} {first : ShortMove a b} {next : ShortMove a' b'}
    (sources : a = a') (targets : b = b') (initial : ∀ i, HEq (first.initial.component i) (next.initial.component i))
    (suffix : ∀ i, HEq (first.suffix.component i) (next.suffix.component i)) : HEq first next := by
  cases sources
  cases targets
  apply heq_of_eq
  exact LowCompression.Row.Move.ext (fun i => eq_of_heq (initial i))
    ((Short.seamMove first).trans ((eq_of_heq (suffix 0)).trans (Short.seamMove next).symm)) (fun i => eq_of_heq (suffix i))

/-- Reading and then drawing the literal short diagram preserves every ladder component. -/
theorem fromFixed_toFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    (fromFixed M k l X Y).comp (toFixed M k l X Y) = Nerve.identity (FixedShapes.category M (signs k l) X Y) := by
  apply Functor.ext_pointwise toDiagram_fromDiagram
  intro first next move
  apply Move.heq (toDiagram_fromDiagram first) (toDiagram_fromDiagram next)
  exact vertexCases (P := fun i => HEq ((toMove (fromMove move)).value i) (move.value i))
    ((toMove_zero (fromMove move)).trans move.start.symm)
    (fun i => toMove_initial (fromMove move) i) (fun i => toMove_suffix (fromMove move) i)

/-- Drawing and then reading preserves the original short ladder, including the seam
component identified by its strict backward square. -/
theorem toFixed_fromFixed (M : Marking C) (k l : Nat) (X Y : C.Obj) :
    (toFixed M k l X Y).comp (fromFixed M k l X Y) = Nerve.identity (Short.category M k l X Y) := by
  apply Functor.ext_pointwise fromDiagram_toDiagram
  intro first next move
  apply shortMove_heq (fromDiagram_toDiagram first) (fromDiagram_toDiagram next)
  · exact toMove_initial move
  · exact toMove_suffix move

end SyntacticCwF.Hammock.LowCompression.ShortLayout
