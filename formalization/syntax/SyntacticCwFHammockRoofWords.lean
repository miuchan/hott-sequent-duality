import SyntacticCwFHammockColumns
import CubicalSignatureOperationalHypercovers

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}} (M : Marking C)
  (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) {X Y : C.Obj}

/-- The written apex functor of the strict roof category. Each
    horizontal endpoint remains fixed as the apex varies. -/
def apexFunctor (X Y : C.Obj) : Functor (Cocycle.category (D := C) V X Y) C where
  obj roof := roof.apex
  map move := move.value
  map_id _ := rfl
  map_comp _ _ := rfl

variable (refinementMarked : ∀ {first next : Cocycle (D := C) V X Y},
    (move : Cocycle.Refinement V first next) → M.weak move.value)
  {m n : Nat}

/-- The middle column is the actual ordinated chain of roof apices
    and refinement values. -/
def apexColumn (s : Nerve.Simplex (Cocycle.category V X Y) n) : Column M n :=
  ⟨s.comp (apexFunctor V X Y), fun step => refinementMarked (s.map step)⟩

theorem apexColumn_object (s : Nerve.Simplex (Cocycle.category V X Y) n) (i : Fin (n+1)) :
    (apexColumn M V refinementMarked s).diagram.obj i = (s.obj i).apex := rfl

theorem apexColumn_arrow (s : Nerve.Simplex (Cocycle.category V X Y) n)
    {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    (apexColumn M V refinementMarked s).diagram.map step = (s.map step).value := rfl

/-- The backward transformation consists of exactly the original
    denominator arrows, with naturality given by their strict triangles. -/
def leftLeg (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    Column.Hom (apexColumn M V refinementMarked s) (Column.constant M n X) where
  component i := (s.obj i).left
  natural {i _} step := (s.map step).left.trans (C.then_id (s.obj i).left).symm

/-- The forward transformation consists of the original right legs,
    with naturality given by the other strict triangle at each refinement. -/
def rightLeg (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    Column.Hom (apexColumn M V refinementMarked s) (Column.constant M n Y) where
  component i := (s.obj i).right
  natural {i _} step := (s.map step).right.trans (C.then_id (s.obj i).right).symm

theorem leftLeg_component (s : Nerve.Simplex (Cocycle.category V X Y) n) (i : Fin (n+1)) :
    (leftLeg M V refinementMarked s).component i = (s.obj i).left := rfl

theorem rightLeg_component (s : Nerve.Simplex (Cocycle.category V X Y) n) (i : Fin (n+1)) :
    (rightLeg M V refinementMarked s).component i = (s.obj i).right := rfl

variable (denominatorMarked : ∀ {A B : C.Obj} (f : C.Hom A B), V f → M.weak f)

include denominatorMarked in
theorem leftLeg_marked (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    (Column.marking M n).weak (leftLeg M V refinementMarked s) :=
  fun i => denominatorMarked (s.obj i).left (s.obj i).cover

/-- The actual two-column word: a marked backward leg, the original
    apex column, and the original forward leg. -/
def word (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  .cons .backward ⟨leftLeg M V refinementMarked s, leftLeg_marked M V refinementMarked denominatorMarked s⟩
    (.cons .forward (rightLeg M V refinementMarked s) (Word.nil (M := Column.marking M n) (Column.constant M n Y)))

theorem apexColumn_restrict (s : Nerve.Simplex (Cocycle.category V X Y) n) (shape : Nerve.OrdinalMap m n) :
    (apexColumn M V refinementMarked s).restrict shape = apexColumn M V refinementMarked (Nerve.restrict s shape) :=
  rfl

/-- Routing commutes literally with every ordinal map. In particular
    restrictions of the unreduced word involve no width reduction. -/
theorem word_restrict (s : Nerve.Simplex (Cocycle.category V X Y) n) (shape : Nerve.OrdinalMap m n) :
    (word M V refinementMarked denominatorMarked s).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ marked => Column.restrict_marked shape marked) =
      word M V refinementMarked denominatorMarked (Nerve.restrict s shape) :=
  rfl

/-- Read the typed two-column data as a strict roof simplex, including
    the original denominator certificate on each row. -/
def read (middle : Column M n) (left : Column.Hom middle (Column.constant M n X))
    (right : Column.Hom middle (Column.constant M n Y)) (covered : ∀ i, V (left.component i)) :
    Nerve.Simplex (Cocycle.category V X Y) n where
  obj i := ⟨middle.diagram.obj i, left.component i, right.component i, covered i⟩
  map {i _} step :=
    ⟨middle.diagram.map step, (left.natural step).trans (C.then_id (left.component i)),
      (right.natural step).trans (C.then_id (right.component i))⟩
  map_id i := Cocycle.Refinement.ext V (middle.diagram.map_id i)
  map_comp a b := Cocycle.Refinement.ext V (middle.diagram.map_comp a b)

/-- Reading the original apex and the two named legs returns the
    entire original simplex, including every strict refinement. -/
theorem read_word (s : Nerve.Simplex (Cocycle.category V X Y) n) :
    read M V (apexColumn M V refinementMarked s) (leftLeg M V refinementMarked s)
      (rightLeg M V refinementMarked s) (fun i => (s.obj i).cover) = s := rfl

/-- The actual row evaluation is a marked functor on the column
    category. It reads a routed word as its original roof at that row. -/
def row (M : Marking C) {n : Nat} (i : Fin (n+1)) : Functor (Column.category M n) C where
  obj middle := middle.diagram.obj i
  map arrow := arrow.component i
  map_id _ := rfl
  map_comp _ _ := rfl

theorem row_marked (M : Marking C) {n : Nat} (i : Fin (n+1)) {A B : Column M n}
    (arrow : Column.Hom A B) (weak : (Column.marking M n).weak arrow) : M.weak ((row M i).map arrow) :=
  weak i

theorem word_row (s : Nerve.Simplex (Cocycle.category V X Y) n) (i : Fin (n+1)) :
    (word M V refinementMarked denominatorMarked s).map M (row M i) (row_marked M i) =
      .cons .backward ⟨(s.obj i).left, denominatorMarked (s.obj i).left (s.obj i).cover⟩
        (.cons .forward (s.obj i).right (.nil Y)) :=
  rfl

end SyntacticCwF.Hammock.RoofWords
