import SyntacticCwFHammockLowCompression
import SyntacticCwFHammockFixedShapes

namespace SyntacticCwF.Hammock.FixedShapeTail

open FixedShapes (Square)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {n : Nat} (sign : Fin n → Direction) (Y : C.Obj)

local infixr:70 " ≫ " => C.thenDo

/-- The actual finite signed continuation, with moving first vertex
    and prescribed final endpoint. -/
structure Diagram where
  vertex : Fin (n+1) → C.Obj
  finish : vertex (Fin.last n) = Y
  edge (i : Fin n) : Edge M (sign i) (vertex i.castSucc) (vertex i.succ)

variable {M sign Y}

/-- Every vertical arrow is marked. Only the prescribed final vertex
    has an identity requirement. -/
structure Move (first next : Diagram M sign Y) where
  value (i : Fin (n+1)) : C.Hom (first.vertex i) (next.vertex i)
  marked i : M.weak (value i)
  finish : HEq (value (Fin.last n)) (C.id Y)
  squares i : Square M (value i.castSucc) (value i.succ) (first.edge i) (next.edge i)

namespace Move

theorem ext {first next : Diagram M sign Y} {a b : Move first next}
    (same : ∀ i, a.value i = b.value i) : a = b := by
  cases a
  cases b
  cases funext same
  rfl

private theorem id_heq {A B : C.Obj} (same : A = B) : HEq (C.id A) (C.id B) := by
  cases same
  rfl

private theorem identitySquare {A B : C.Obj} {direction : Direction} (edge : Edge M direction A B) :
    Square M (C.id A) (C.id B) edge edge := by
  cases direction with
  | forward => exact (C.id_then edge).trans (C.then_id edge).symm
  | backward => exact (C.id_then edge.val).trans (C.then_id edge.val).symm

def identity (point : Diagram M sign Y) : Move point point where
  value i := C.id (point.vertex i)
  marked i := M.identity (point.vertex i)
  finish := id_heq point.finish
  squares i := identitySquare (point.edge i)

private theorem composeSquare {A B D E F G : C.Obj} {direction : Direction}
    {p : Edge M direction A E} {q : Edge M direction B F} {r : Edge M direction D G}
    {a : C.Hom A B} {b : C.Hom B D} {c : C.Hom E F} {d : C.Hom F G}
    (first : Square M a c p q) (next : Square M b d q r) :
    Square M (a ≫ b) (c ≫ d) p r := by
  cases direction <;> exact LowCompression.Row.paste first next

private theorem finishComposite {A B D Y : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    (a : A = Y) (b : B = Y) (d : D = Y) (first : HEq f (C.id Y)) (next : HEq g (C.id Y)) :
    HEq (f ≫ g) (C.id Y) := by
  cases a
  cases b
  cases d
  cases eq_of_heq first
  cases eq_of_heq next
  exact heq_of_eq (C.id_then _)

def thenDo {first next last : Diagram M sign Y} (f : Move first next) (g : Move next last) :
    Move first last where
  value i := f.value i ≫ g.value i
  marked i := M.compose (f.marked i) (g.marked i)
  finish := finishComposite first.finish next.finish last.finish f.finish g.finish
  squares i := composeSquare (f.squares i) (g.squares i)

end Move

variable (M sign Y)

def category : SortCategory.{u,u} where
  Obj := Diagram M sign Y
  Hom := Move
  id := Move.identity
  thenDo := Move.thenDo
  id_then f := Move.ext fun i => C.id_then (f.value i)
  then_id f := Move.ext fun i => C.then_id (f.value i)
  assoc f g h := Move.ext fun i => C.assoc (f.value i) (g.value i) (h.value i)

/-- The original start of the tail on objects, and its actual marked
    common ladder component on morphisms. -/
def start : Functor (category M sign Y) C where
  obj tail := tail.vertex 0
  map move := move.value 0
  map_id _ := rfl
  map_comp _ _ := rfl

theorem start_marked {first next : (category M sign Y).Obj} (move : (category M sign Y).Hom first next) :
    M.weak ((start M sign Y).map move) :=
  move.marked 0

/-- Fixing the start gives the original fixed-sign diagram. -/
def fixedObject (tail : Diagram M sign Y) : FixedShapes.Diagram M sign (tail.vertex 0) Y :=
  ⟨tail.vertex, rfl, tail.finish, tail.edge⟩

/-- Forget only the requirement that the original starting component
    be the identity. Its original marked arrow remains visible. -/
def ofFixed (X : C.Obj) : Functor (FixedShapes.category M sign X Y) (category M sign Y) where
  obj point := ⟨point.vertex, point.finish, point.edge⟩
  map move := ⟨move.value, move.marked, move.finish, move.squares⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end SyntacticCwF.Hammock.FixedShapeTail
