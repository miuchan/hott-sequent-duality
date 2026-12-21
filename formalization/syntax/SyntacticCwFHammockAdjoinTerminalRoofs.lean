import SyntacticCwFHammockAdjoinTerminal
import SyntacticCwFHammockSaturatedRoofs

namespace SyntacticCwF.Hammock.AdjoinTerminal

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} (V : Marking C) (X Y : C.Obj)

private abbrev before := Cocycle.category V.weak X Y
private abbrev after := Cocycle.category (marking V).weak (some X) (some Y)

/-- Include the original roof, keeping its entire apex, both legs and strict refinements. -/
abbrev includeRoofs : Functor (before V X Y) (after V X Y) :=
  RoofWords.mapRoof (includeOld C) V.weak (marking V).weak (includesMarked V) X Y

private def oldRoof (roof : (after V X Y).Obj) : (before V X Y).Obj :=
  match roof with
  | ⟨some a, left, right, cover⟩ => ⟨a, left, right, cover⟩
  | ⟨none, left, _, _⟩ => left.elim

private def oldRefinement {a b : (after V X Y).Obj} (move : (after V X Y).Hom a b) :
    (before V X Y).Hom (oldRoof V X Y a) (oldRoof V X Y b) := by
  cases a with
  | mk source left right marked =>
    cases source
    · exact left.elim
    · cases b with
      | mk target nextLeft nextRight nextMarked =>
        cases target
        · exact nextLeft.elim
        · exact ⟨move.value, move.left, move.right⟩

private def readRoofs : Functor (after V X Y) (before V X Y) where
  obj := oldRoof V X Y
  map := oldRefinement V X Y
  map_id roof := by
    rcases roof with ⟨_ | _, left, _, _⟩
    · exact left.elim
    · rfl
  map_comp {a b c} first next := by
    rcases a with ⟨_ | _, left, _, _⟩
    · exact left.elim
    · rcases b with ⟨_ | _, left, _, _⟩
      · exact left.elim
      · rcases c with ⟨_ | _, left, _, _⟩
        · exact left.elim
        · rfl

private theorem roofRead : (includeRoofs V X Y).comp (readRoofs V X Y) = Nerve.identity _ := rfl

private theorem roofWrite : (readRoofs V X Y).comp (includeRoofs V X Y) = Nerve.identity _ := by
  refine Functor.ext_pointwise ?_ ?_
  · rintro ⟨_ | _, left, _, _⟩
    · exact left.elim
    · rfl
  · rintro ⟨_ | _, left, _, _⟩ ⟨_ | _, next, _, _⟩ move
    · exact left.elim
    · exact left.elim
    · exact next.elim
    · rfl

/-- The inclusion is an actual strict isomorphism of the original roof nerves. -/
def includeRoofsInverse : Inverse (E := Simplicial.category) (Simplicial.nerveMap (includeRoofs V X Y)) :=
  ⟨Simplicial.nerveMap (readRoofs V X Y),
    congrArg Simplicial.nerveMap (roofRead V X Y), congrArg Simplicial.nerveMap (roofWrite V X Y)⟩

variable (M : Marking C)
  (marked : ∀ {a b : C.Obj} (f : C.Hom a b), V.weak f → M.weak f)
  (refinements : ∀ {a b : (before V X Y).Obj} (f : (before V X Y).Hom a b), M.weak f.value)

include marked in
private theorem extendedMarked {a b : (category C).Obj} (f : (category C).Hom a b)
    (good : (marking V).weak f) : (marking M).weak f := by
  cases a <;> cases b
  · trivial
  · contradiction
  · contradiction
  · exact marked f good

include refinements in
private theorem extendedRefinements {a b : (after V X Y).Obj} (f : (after V X Y).Hom a b) :
    (marking M).weak f.value := by
  rcases a with ⟨_ | _, left, _, _⟩
  · exact left.elim
  · rcases b with ⟨_ | _, left, _, _⟩
    · exact left.elim
    · exact refinements (oldRefinement V X Y f)

abbrev oldEntrance := RoofWords.toHammock M V.weak (X := X) (Y := Y) refinements marked

abbrev extendedEntrance :=
  RoofWords.toHammock (marking M) (marking V).weak (X := some X) (Y := some Y)
    (extendedRefinements V X Y M refinements) (extendedMarked V M marked)

/-- The roof and hammock inclusions commute at all simplicial degrees. -/
theorem entrance_natural :
    (oldEntrance V X Y M marked refinements).thenMap (compare M X Y) =
      (Simplicial.nerveMap (includeRoofs V X Y)).thenMap (extendedEntrance V X Y M marked refinements) :=
  RoofWords.toHammock_natural (includeOld C) V.weak (marking V).weak (includesMarked V) X Y
    M (marking M) (includesMarked M) refinements (extendedRefinements V X Y M refinements)
    marked (extendedMarked V M marked)

/-- An all-degree roof-to-hammock comparison on the extension restricts
    to the same comparison at the old endpoints. -/
def transferEntrance {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (extended : Inverse (eval.functor.map (extendedEntrance V X Y M marked refinements))) :
    Inverse (eval.functor.map (oldEntrance V X Y M marked refinements)) :=
  InvertibleSquare.top ((eval.functor.map_comp _ _).symm.trans
    ((congrArg eval.functor.map (entrance_natural V X Y M marked refinements)).trans (eval.functor.map_comp _ _)))
    (mapInverse eval.functor (includeRoofsInverse V X Y)) (mapInverse eval.functor (compareInverse M X Y)) extended

end
end SyntacticCwF.Hammock.AdjoinTerminal
