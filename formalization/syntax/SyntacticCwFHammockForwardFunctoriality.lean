import SyntacticCwFHammockSuccessorRealization
import SyntacticCwFHammockWeakInverses

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

private theorem forwardConsHEq {C : SortCategory.{u,u}} (M : Marking C) {n : Nat}
    {A B A' B' : Column M n} (source : A = A') (target : B = B')
    {f : Column.Hom A B} {g : Column.Hom A' B'} (same : HEq f g) :
    HEq (Word.cons (M := Column.marking M n) (X := A) (Y := B) .forward f (Word.nil (M := Column.marking M n) B))
      (Word.cons (M := Column.marking M n) (X := A') (Y := B') .forward g
        (Word.nil (M := Column.marking M n) B')) := by
  cases source
  cases target
  cases eq_of_heq same
  rfl

/-- A marked functor carries the entire constant forward hammock to
    the forward hammock of the original mapped arrow. -/
theorem mapMappingSpace_forward {C D : SortCategory.{u,u}} (M : Marking C) (N : Marking D)
    (F : Functor C D) (keeps : ∀ {X Y}, (f : C.Hom X Y) → M.weak f → N.weak (F.map f))
    {X Y : C.Obj} (f : C.Hom X Y) :
    (forward M f).thenMap (mapMappingSpace N F keeps X Y) = forward N (F.map f) := by
  apply Simplicial.Map.ext
  intro n _
  have source := Column.map_constant N F keeps n X
  have target := Column.map_constant N F keeps n Y
  have head : HEq ((Column.mapFunctor N F keeps n).map (Column.constantHom M n f))
      (Column.constantHom N n (F.map f)) :=
    Column.hom_heq source target (fun _ => HEq.rfl)
  have words : LengthFiltration.mappedWord M N F keeps X Y (forwardWord M n f) = forwardWord N n (F.map f) :=
    eq_of_heq ((LengthFiltration.mappedWord_heq M N F keeps X Y (forwardWord M n f)).trans
      (forwardConsHEq N source target head))
  exact (LengthFiltration.mapped_reduce M N F keeps X Y (forwardWord M n f)).trans (congrArg Word.reduce words)

end SyntacticCwF.Hammock
