import SyntacticCwFHammockUnrestrictedArrowSquares
import CubicalSignatureOperationalHypercovers
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.MovingRoofs

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (HypercoverSystem)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open Reversals (WeakArrow)

universe u
noncomputable section

variable {C : SortCategory.{u,u}}
local infixr:70 " ≫ " => C.thenDo

structure Roof (M : Marking C) where
  leftEnd : C.Obj
  rightEnd : C.Obj
  apex : C.Obj
  left : C.Hom apex leftEnd
  right : C.Hom apex rightEnd
  marked : M.weak left

structure Move {M : Marking C} (first next : Roof M) where
  left : C.Hom first.leftEnd next.leftEnd
  right : C.Hom first.rightEnd next.rightEnd
  apex : C.Hom first.apex next.apex
  readsLeft : apex ≫ next.left = first.left ≫ left
  readsRight : apex ≫ next.right = first.right ≫ right

theorem Move.ext {M : Marking C} {first next : Roof M} {a b : Move first next}
    (left : a.left = b.left) (right : a.right = b.right) (apex : a.apex = b.apex) : a = b := by
  cases a
  cases b
  cases left
  cases right
  cases apex
  rfl

theorem paste {A B D E F G : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    {x : C.Hom A E} {y : C.Hom B F} {z : C.Hom D G}
    {u : C.Hom E F} {v : C.Hom F G}
    (first : f ≫ y = x ≫ u) (next : g ≫ z = y ≫ v) : (f ≫ g) ≫ z = x ≫ (u ≫ v) :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo f) next).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ v) first).trans (C.assoc _ _ _))))

/-- Coarse or stronger denominators with moving exterior objects.
    Every side square retains its original strict equality. -/
def category (M : Marking C) : SortCategory.{u,u} where
  Obj := Roof M
  Hom := Move
  id a := ⟨C.id a.leftEnd, C.id a.rightEnd, C.id a.apex, (C.id_then _).trans (C.then_id _).symm,
    (C.id_then _).trans (C.then_id _).symm⟩
  thenDo f g := ⟨f.left ≫ g.left, f.right ≫ g.right, f.apex ≫ g.apex,
    paste f.readsLeft g.readsLeft, paste f.readsRight g.readsRight⟩
  id_then _ := Move.ext (C.id_then _) (C.id_then _) (C.id_then _)
  then_id _ := Move.ext (C.then_id _) (C.then_id _) (C.then_id _)
  assoc _ _ _ := Move.ext (C.assoc _ _ _) (C.assoc _ _ _) (C.assoc _ _ _)

variable (V M : Marking C) (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)

def widen : Functor (category V) (category M) where
  obj f := ⟨f.leftEnd, f.rightEnd, f.apex, f.left, f.right, keeps f.left f.marked⟩
  map f := ⟨f.left, f.right, f.apex, f.readsLeft, f.readsRight⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev arrows := UnrestrictedArrowSquares.category M

def denominator : Functor (category M) (arrows M) where
  obj a := ⟨a.apex, a.leftEnd, a.left, a.marked⟩
  map s := ⟨s.apex, s.left, s.readsLeft.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A chosen strong reversal of every coarse arrow, coherent along
    unrestricted strict side squares. -/
structure Replacement where
  selected : Functor (arrows M) C
  cover : Transformation selected (UnrestrictedArrowSquares.target M)
  exit : Transformation selected (UnrestrictedArrowSquares.source M)
  graph : Transformation (UnrestrictedArrowSquares.source M) selected
  coverMarked : ∀ f, V.weak (cover.component f)
  exitMarked : ∀ f, V.weak (exit.component f)
  graph_cover : ∀ f, graph.component f ≫ cover.component f = f.value
  graph_exit : ∀ f, graph.component f ≫ exit.component f = C.id f.source

variable (data : Replacement V M)

/-- Replace only the denominator, combining the original right leg
    with the exact chosen return to its old apex. -/
def normalize : Functor (category M) (category V) where
  obj r :=
    let f := (denominator M).obj r
    ⟨r.leftEnd, r.rightEnd, data.selected.obj f, data.cover.component f,
      data.exit.component f ≫ r.right, data.coverMarked f⟩
  map {r r'} s := ⟨s.left, s.right, data.selected.map ((denominator M).map s),
    data.cover.natural ((denominator M).map s),
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r'.right) (data.exit.natural ((denominator M).map s))).trans
        ((C.assoc _ _ _).trans ((congrArg (C.thenDo (data.exit.component ((denominator M).obj r))) s.readsRight).trans
          (C.assoc _ _ _).symm)))⟩
  map_id r := Move.ext rfl rfl (data.selected.map_id ((denominator M).obj r))
  map_comp f g := Move.ext rfl rfl (data.selected.map_comp ((denominator M).map f) ((denominator M).map g))

theorem normalize_back (r : Roof M) :
    ((normalize V M data).obj r).right = data.exit.component ((denominator M).obj r) ≫ r.right := rfl

/-- The exact graph square of the selected replacement is natural.
    Its exterior comparison arrows are identities. -/
def unit : Transformation (RoofNerves.Nerve.identity (category M))
    ((normalize V M data).comp (widen V M keeps)) where
  component r := ⟨C.id _, C.id _, data.graph.component ((denominator M).obj r),
    (data.graph_cover ((denominator M).obj r)).trans (C.then_id _).symm,
    (C.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r.right) (data.graph_exit ((denominator M).obj r))).trans
        ((C.id_then _).trans (C.then_id _).symm))⟩
  natural h := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm) (data.graph.natural ((denominator M).map h))

/-- The same graph, when both denominators are already strong, is
    a strict refinement in the strong moving roof category. -/
def unitStrong : Transformation (RoofNerves.Nerve.identity (category V))
    ((widen V M keeps).comp (normalize V M data)) where
  component r :=
    let s := (unit V M keeps data).component ((widen V M keeps).obj r)
    ⟨s.left, s.right, s.apex, s.readsLeft, s.readsRight⟩
  natural h := Move.ext ((C.then_id _).trans (C.id_then _).symm)
    ((C.then_id _).trans (C.id_then _).symm)
    (data.graph.natural ((denominator M).map ((widen V M keeps).map h)))

end
end SyntacticCwF.Hammock.MovingRoofs
