import SyntacticCwFHoTTJudgmentalFunctionalRoofCofinality

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction)
open WeakRoofReplacement (WeakRoof FunctionalRoof)

local infixr:70 " ≫ " => Judgmental.comp
private abbrev D := Judgmental.category

/-- An original weak substitution with both endpoint contexts. -/
structure WeakArrow where
  source : TelescopeContext
  target : TelescopeContext
  value : Arrow source target
  weak : Weak value

namespace WeakArrow

variable {first next last : WeakArrow}

/-- A commuting square whose two vertical maps are weak. -/
structure Square (first next : WeakArrow) where
  source : Arrow first.source next.source
  target : Arrow first.target next.target
  sourceWeak : Weak source
  targetWeak : Weak target
  commutes : first.value ≫ target = source ≫ next.value

theorem Square.ext {left right : Square first next}
    (source : left.source = right.source) (target : left.target = right.target) : left = right := by
  cases left
  cases right
  cases source
  cases target
  rfl

def identity (arrow : WeakArrow) : Square arrow arrow where
  source := D.id arrow.source
  target := D.id arrow.target
  sourceWeak := actualContextualPathObjects.weak_of_iso ⟨D.id _, D.id_then _, D.id_then _⟩
  targetWeak := actualContextualPathObjects.weak_of_iso ⟨D.id _, D.id_then _, D.id_then _⟩
  commutes := (D.then_id arrow.value).trans (D.id_then arrow.value).symm

def thenDo (left : Square first next) (right : Square next last) : Square first last where
  source := left.source ≫ right.source
  target := left.target ≫ right.target
  sourceWeak := (weak_two_of_three left.source right.source).1 left.sourceWeak right.sourceWeak
  targetWeak := (weak_two_of_three left.target right.target).1 left.targetWeak right.targetWeak
  commutes := by
    calc
      _ = (first.value ≫ left.target) ≫ right.target := (D.assoc first.value left.target right.target).symm
      _ = (left.source ≫ next.value) ≫ right.target := congrArg (fun f => f ≫ right.target) left.commutes
      _ = left.source ≫ next.value ≫ right.target := D.assoc left.source next.value right.target
      _ = left.source ≫ right.source ≫ last.value := congrArg (comp left.source) right.commutes
      _ = _ := (D.assoc left.source right.source last.value).symm

def category : SortCategory where
  Obj := WeakArrow
  Hom := Square
  id := identity
  thenDo := thenDo
  id_then f := Square.ext (D.id_then f.source) (D.id_then f.target)
  then_id f := Square.ext (D.then_id f.source) (D.then_id f.target)
  assoc f g h := Square.ext (D.assoc f.source g.source h.source) (D.assoc f.target g.target h.target)

/-- The leftward arrow as a weak roof with an identity right leg. -/
def seed (arrow : WeakArrow) : WeakRoof arrow.target arrow.source :=
  ⟨arrow.source, arrow.value, D.id arrow.source, arrow.weak⟩

/-- The strict category of functional reversals over the given arrow. -/
noncomputable abbrev fibre (arrow : WeakArrow) : SortCategory :=
  WeakRoofReplacement.FunctionalComma.comma arrow.seed

noncomputable abbrev Reversal (arrow : WeakArrow) := (arrow.fibre).Obj

noncomputable abbrev Reversal.roof {arrow : WeakArrow} (reversed : arrow.Reversal) :
    FunctionalRoof arrow.target arrow.source := reversed.model

noncomputable abbrev Reversal.unit {arrow : WeakArrow} (reversed : arrow.Reversal) :
    Arrow arrow.source reversed.roof.val.apex := reversed.route.value

theorem Reversal.left_unit {arrow : WeakArrow} (reversed : arrow.Reversal) :
    reversed.unit ≫ reversed.roof.val.left = arrow.value := reversed.route.left

theorem Reversal.right_unit {arrow : WeakArrow} (reversed : arrow.Reversal) :
    reversed.unit ≫ reversed.roof.val.right = D.id arrow.source := reversed.route.right

theorem Reversal.unit_weak {arrow : WeakArrow} (reversed : arrow.Reversal) : Weak reversed.unit :=
  WeakRoofReplacement.refinement_weak reversed.route

/-- The centre is the actual functional replacement of the seed. -/
noncomputable def fibreContraction (arrow : WeakArrow) : Contraction arrow.fibre :=
  WeakRoofReplacement.FunctionalComma.contraction arrow.seed

end WeakArrow

/-- Low's decorated weak arrow retains a functional reversal and its
    route from the original leftward substitution. -/
structure Object where
  arrow : WeakArrow
  reversed : arrow.Reversal

namespace Object

variable {first next last : Object}

structure Move (first next : Object) where
  square : WeakArrow.Square first.arrow next.arrow
  middle : Arrow first.reversed.roof.val.apex next.reversed.roof.val.apex
  left : middle ≫ next.reversed.roof.val.left = first.reversed.roof.val.left ≫ square.target
  right : middle ≫ next.reversed.roof.val.right = first.reversed.roof.val.right ≫ square.source
  unit : first.reversed.unit ≫ middle = square.source ≫ next.reversed.unit

theorem Move.ext {f g : Move first next} (square : f.square = g.square) (middle : f.middle = g.middle) : f = g := by
  cases f
  cases g
  cases square
  cases middle
  rfl

theorem Move.middle_weak (move : Move first next) : Weak move.middle :=
  (weak_two_of_three move.middle next.reversed.roof.val.left).2.2 next.reversed.roof.val.cover
    (move.left.symm ▸ (weak_two_of_three first.reversed.roof.val.left move.square.target).1
      first.reversed.roof.val.cover move.square.targetWeak)

noncomputable def identity (object : Object) : Move object object where
  square := WeakArrow.identity object.arrow
  middle := D.id object.reversed.roof.val.apex
  left := (D.id_then _).trans (D.then_id _).symm
  right := (D.id_then _).trans (D.then_id _).symm
  unit := (D.then_id _).trans (D.id_then _).symm

noncomputable def thenDo (f : Move first next) (g : Move next last) : Move first last where
  square := WeakArrow.thenDo f.square g.square
  middle := f.middle ≫ g.middle
  left := (D.assoc f.middle g.middle last.reversed.roof.val.left).trans
    ((congrArg (comp f.middle) g.left).trans
      ((D.assoc f.middle next.reversed.roof.val.left g.square.target).symm.trans
        ((congrArg (fun a => a ≫ g.square.target) f.left).trans
          (D.assoc first.reversed.roof.val.left f.square.target g.square.target))))
  right := (D.assoc f.middle g.middle last.reversed.roof.val.right).trans
    ((congrArg (comp f.middle) g.right).trans
      ((D.assoc f.middle next.reversed.roof.val.right g.square.source).symm.trans
        ((congrArg (fun a => a ≫ g.square.source) f.right).trans
          (D.assoc first.reversed.roof.val.right f.square.source g.square.source))))
  unit := (D.assoc first.reversed.unit f.middle g.middle).symm.trans
    ((congrArg (fun a => a ≫ g.middle) f.unit).trans
      ((D.assoc f.square.source next.reversed.unit g.middle).trans
        ((congrArg (comp f.square.source) g.unit).trans
          (D.assoc f.square.source g.square.source last.reversed.unit).symm)))

end Object

noncomputable def category : SortCategory where
  Obj := Object
  Hom := Object.Move
  id := Object.identity
  thenDo := Object.thenDo
  id_then f := Object.Move.ext (WeakArrow.category.id_then f.square) (D.id_then f.middle)
  then_id f := Object.Move.ext (WeakArrow.category.then_id f.square) (D.then_id f.middle)
  assoc f g h := Object.Move.ext (WeakArrow.category.assoc f.square g.square h.square) (D.assoc f.middle g.middle h.middle)

/-- Forget the chosen reversal, retaining the original weak square. -/
noncomputable def forget : Functor category WeakArrow.category where
  obj := Object.arrow
  map f := f.square
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The strict fibre includes via identity maps at the two endpoints. -/
noncomputable def includeFibre (arrow : WeakArrow) : Functor arrow.fibre category where
  obj reversed := ⟨arrow, reversed⟩
  map f :=
    { square := WeakArrow.identity arrow
      middle := f.val.value
      left := f.val.left.trans (D.then_id _).symm
      right := f.val.right.trans (D.then_id _).symm
      unit := (congrArg (fun a => a.value) f.property).trans (D.id_then _).symm }
  map_id _ := rfl
  map_comp _ _ := Object.Move.ext (WeakArrow.Square.ext (D.id_then _).symm (D.id_then _).symm) rfl

end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals
