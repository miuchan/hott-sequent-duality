import SyntacticCwFHammockMarkedRowsCofinality

namespace SyntacticCwF.Hammock.MarkedClassificationReplacement

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureMarkedDiagramRows (category restrict map map_restrict)
open MovingRoofs (Replacement)
open MarkedRowsCofinality (ActionAlongTarget)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

/-- The literal relative classification bisimplicial set. A row is
    the nerve of horizontal ordinal diagrams with pointwise marks on
    their natural transformations. -/
def classification : Bisimplicial.{u} where
  row n := Simplicial.nerve (category (Nerve.ordinal n) M)
  restrict shape := Simplicial.nerveMap (restrict _ M shape.functor)
  ident _ := rfl
  comp _ _ := rfl

variable (V : Marking C) (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)

/-- Widen only the original marks of vertical arrows, strictly in
    both ordinal directions of the actual classification diagram. -/
def comparison : Bisimplicial.Map (classification V) (classification M) where
  row n := Simplicial.nerveMap (map (Nerve.ordinal n) V M (Nerve.identity C) keeps)
  natural shape :=
    congrArg Simplicial.nerveMap ((map_restrict _ V M (Nerve.identity C) keeps shape.functor).symm)

variable (data : Replacement V M)
  (graphMark : ∀ f, M.weak (data.graph.component f))
  (actionMark : ActionAlongTarget V M data)

/-- Every vertical row of the same literal comparison is a realized
    equivalence. Its witness contracts the corresponding strict comma. -/
def rowInverse (n : Nat) :
    Inverse (nativeRealization.functor.map ((comparison M V keeps).row n)) :=
  MarkedRowsCofinality.realizedInverse V M keeps data graphMark actionMark (Nerve.ordinal n)

/-- The usual diagonal of the actual classification diagram also
    realizes to an equivalence, by its full row comparisons. -/
def diagonalInverse :
    Inverse (nativeRealization.functor.map (comparison M V keeps).diagonal) :=
  nativeRealization.rows (comparison M V keeps) (rowInverse M V keeps data graphMark actionMark)

end
end SyntacticCwF.Hammock.MarkedClassificationReplacement
