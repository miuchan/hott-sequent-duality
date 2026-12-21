import SyntacticCwFHammockReversalData

namespace SyntacticCwF.Hammock.UnrestrictedArrowSquares

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open Reversals (WeakArrow)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C)
local infixr:70 " ≫ " => C.thenDo

/-- Only the displayed arrow is marked. The two side maps of a
    strict square remain arbitrary original arrows. -/
structure Square (first next : WeakArrow M) where
  source : C.Hom first.source next.source
  target : C.Hom first.target next.target
  commutes : first.value ≫ target = source ≫ next.value

theorem Square.ext {first next : WeakArrow M} {a b : Square M first next}
    (source : a.source = b.source) (target : a.target = b.target) : a = b := by
  cases a
  cases b
  cases source
  cases target
  rfl

def category : SortCategory.{u,u} where
  Obj := WeakArrow M
  Hom := Square M
  id a := ⟨C.id a.source, C.id a.target, (C.then_id _).trans (C.id_then _).symm⟩
  thenDo a b := ⟨a.source ≫ b.source, a.target ≫ b.target,
    (C.assoc _ _ _).symm.trans ((congrArg (· ≫ b.target) a.commutes).trans
      ((C.assoc _ _ _).trans ((congrArg (C.thenDo a.source) b.commutes).trans (C.assoc _ _ _).symm)))⟩
  id_then f := Square.ext M (C.id_then f.source) (C.id_then f.target)
  then_id f := Square.ext M (C.then_id f.source) (C.then_id f.target)
  assoc f g h := Square.ext M (C.assoc f.source g.source h.source) (C.assoc f.target g.target h.target)

def source : Functor (category M) C where
  obj f := f.source
  map f := f.source
  map_id _ := rfl
  map_comp _ _ := rfl

def target : Functor (category M) C where
  obj f := f.target
  map f := f.target
  map_id _ := rfl
  map_comp _ _ := rfl

def arrow : Transformation (source M) (target M) where
  component f := f.value
  natural s := s.commutes.symm

/-- The old weak-square category embeds by retaining each actual
    side map and forgetting only its weak certificate. -/
def includeWeak : Functor (WeakArrow.category M) (category M) where
  obj f := f
  map s := ⟨s.source, s.target, s.commutes⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end SyntacticCwF.Hammock.UnrestrictedArrowSquares
