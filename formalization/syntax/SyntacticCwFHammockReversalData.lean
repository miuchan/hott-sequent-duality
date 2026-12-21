import SyntacticCwFCartesianCommaRealization
import SyntacticCwFHammockWords

namespace SyntacticCwF.Hammock.Reversals

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C)
local infixr:70 " ≫ " => C.thenDo

structure WeakArrow where
  source : C.Obj
  target : C.Obj
  value : C.Hom source target
  weak : M.weak value

namespace WeakArrow

variable {M}

structure Square (first next : WeakArrow M) where
  source : C.Hom first.source next.source
  target : C.Hom first.target next.target
  sourceWeak : M.weak source
  targetWeak : M.weak target
  commutes : first.value ≫ target = source ≫ next.value

private theorem Square.ext {first next : WeakArrow M} {a b : Square first next}
    (source : a.source = b.source) (target : a.target = b.target) : a = b := by
  cases a
  cases b
  cases source
  cases target
  rfl

private def identity (arrow : WeakArrow M) : Square arrow arrow where
  source := C.id arrow.source
  target := C.id arrow.target
  sourceWeak := M.identity _
  targetWeak := M.identity _
  commutes := (C.then_id _).trans (C.id_then _).symm

private def thenDo {first next last : WeakArrow M} (a : Square first next) (b : Square next last) :
    Square first last where
  source := a.source ≫ b.source
  target := a.target ≫ b.target
  sourceWeak := M.compose a.sourceWeak b.sourceWeak
  targetWeak := M.compose a.targetWeak b.targetWeak
  commutes := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ b.target) a.commutes).trans
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo a.source) b.commutes).trans (C.assoc _ _ _).symm)))

def category (M : Marking C) : SortCategory.{u,u} where
  Obj := WeakArrow M
  Hom := Square
  id := identity
  thenDo := thenDo
  id_then f := Square.ext (C.id_then f.source) (C.id_then f.target)
  then_id f := Square.ext (C.then_id f.source) (C.then_id f.target)
  assoc f g h := Square.ext (C.assoc f.source g.source h.source) (C.assoc f.target g.target h.target)

end WeakArrow

variable {M} {V : ∀ {A B : C.Obj}, C.Hom A B → Prop}
variable {good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop}

structure Reversal (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop)
    (arrow : WeakArrow M) where
  apex : C.Obj
  cover : C.Hom apex arrow.target
  coverIn : V cover
  exit : C.Hom apex arrow.source
  functional : good cover exit
  unit : C.Hom arrow.source apex
  unitWeak : M.weak unit
  coverRead : unit ≫ cover = arrow.value
  exitRead : unit ≫ exit = C.id arrow.source

structure FibreMove {arrow : WeakArrow M} (first next : Reversal V good arrow) where
  apex : C.Hom first.apex next.apex
  cover : apex ≫ next.cover = first.cover
  exit : apex ≫ next.exit = first.exit
  unit : first.unit ≫ apex = next.unit

theorem FibreMove.ext {arrow : WeakArrow M} {first next : Reversal V good arrow} {a b : FibreMove first next}
    (apex : a.apex = b.apex) : a = b := by
  cases a
  cases b
  cases apex
  rfl

def fibre (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop) (arrow : WeakArrow M) : SortCategory.{u,u} where
  Obj := Reversal V good arrow
  Hom := FibreMove
  id _ := ⟨C.id _, C.id_then _, C.id_then _, C.then_id _⟩
  thenDo a b := ⟨a.apex ≫ b.apex,
    (C.assoc _ _ _).trans ((congrArg (C.thenDo a.apex) b.cover).trans a.cover),
    (C.assoc _ _ _).trans ((congrArg (C.thenDo a.apex) b.exit).trans a.exit),
    (C.assoc _ _ _).symm.trans ((congrArg (· ≫ b.apex) a.unit).trans b.unit)⟩
  id_then f := FibreMove.ext (C.id_then f.apex)
  then_id f := FibreMove.ext (C.then_id f.apex)
  assoc f g h := FibreMove.ext (C.assoc f.apex g.apex h.apex)

structure Object (M : Marking C) (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop) where
  arrow : WeakArrow M
  reversal : Reversal V good arrow

/-- A strict map of actual reversals, over the original weak square. -/
structure Move (first next : Object M V good) where
  square : WeakArrow.Square first.arrow next.arrow
  apex : C.Hom first.reversal.apex next.reversal.apex
  cover : apex ≫ next.reversal.cover = first.reversal.cover ≫ square.target
  exit : apex ≫ next.reversal.exit = first.reversal.exit ≫ square.source
  unit : first.reversal.unit ≫ apex = square.source ≫ next.reversal.unit

theorem Move.ext {first next : Object M V good} {a b : Move first next}
    (square : a.square = b.square) (apex : a.apex = b.apex) : a = b := by
  cases a
  cases b
  cases square
  cases apex
  rfl

private theorem paste {A B G D E F : C.Obj}
    {a : C.Hom A B} {b : C.Hom B G} {c : C.Hom D E} {d : C.Hom E F}
    {p : C.Hom A D} {q : C.Hom B E} {r : C.Hom G F}
    (first : a ≫ q = p ≫ c) (next : b ≫ r = q ≫ d) : (a ≫ b) ≫ r = p ≫ c ≫ d :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo a) next).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ d) first).trans (C.assoc _ _ _))))

def category (M : Marking C) (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop) : SortCategory.{u,u} where
  Obj := Object M V good
  Hom := Move
  id first := ⟨(WeakArrow.category M).id first.arrow, C.id first.reversal.apex,
    (C.id_then _).trans (C.then_id _).symm, (C.id_then _).trans (C.then_id _).symm,
    (C.then_id _).trans (C.id_then _).symm⟩
  thenDo f g := ⟨(WeakArrow.category M).thenDo f.square g.square, f.apex ≫ g.apex, paste f.cover g.cover,
    paste f.exit g.exit, (paste f.unit.symm g.unit.symm).symm⟩
  id_then f := Move.ext ((WeakArrow.category M).id_then f.square) (C.id_then f.apex)
  then_id f := Move.ext ((WeakArrow.category M).then_id f.square) (C.then_id f.apex)
  assoc f g h := Move.ext ((WeakArrow.category M).assoc f.square g.square h.square) (C.assoc f.apex g.apex h.apex)

def includeFibre (arrow : WeakArrow M) : Functor (fibre V good arrow) (category M V good) where
  obj d := ⟨arrow, d⟩
  map f := ⟨(WeakArrow.category M).id arrow, f.apex, f.cover.trans (C.then_id _).symm,
    f.exit.trans (C.then_id _).symm, f.unit.trans (C.id_then _).symm⟩
  map_id _ := rfl
  map_comp _ _ := Move.ext ((WeakArrow.category M).id_then _).symm rfl

/-- A chosen pullback of the functional reversal. The only lifting
    problem used here has its source in the true strict fibre over
    the original weak arrow. Its arrow and uniqueness are exact. -/
structure CartesianAlong {a b : WeakArrow M} (square : WeakArrow.Square a b) (target : Reversal V good b) where
  pull : Reversal V good a
  comparison : C.Hom pull.apex target.apex
  cover : comparison ≫ target.cover = pull.cover ≫ square.target
  exit : comparison ≫ target.exit = pull.exit ≫ square.source
  unit : pull.unit ≫ comparison = square.source ≫ target.unit
  lift {source : Reversal V good a} (h : C.Hom source.apex target.apex) :
    h ≫ target.cover = source.cover ≫ square.target →
    h ≫ target.exit = source.exit ≫ square.source →
    source.unit ≫ h = square.source ≫ target.unit →
    FibreMove source pull
  lift_factors {source : Reversal V good a} (h : C.Hom source.apex target.apex) (a b c) :
    (lift h a b c).apex ≫ comparison = h
  lift_unique {source : Reversal V good a} (h : C.Hom source.apex target.apex) (a b c)
    (other : FibreMove source pull) : other.apex ≫ comparison = h → other = lift h a b c

/-- Geometric input for the cofinality calculation. Both supplied
    properties concern the original dependent reversal category. -/
structure ReversalSystem (M : Marking C) (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop) where
  contracts (arrow : WeakArrow M) : Contraction (fibre V good arrow)
  cartesian {first next : WeakArrow M} (square : WeakArrow.Square first next) (target : Reversal V good next) :
    CartesianAlong square target

end SyntacticCwF.Hammock.Reversals
