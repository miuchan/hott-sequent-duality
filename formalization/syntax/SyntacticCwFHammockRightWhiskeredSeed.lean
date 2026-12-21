import SyntacticCwFHammockCoarseTripleCommonSeed

namespace SyntacticCwF.Hammock.RightWhiskeredSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose detect)
open CoarseTripleSeed (Graph merged)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V M : Marking C) (covers : HypercoverSystem (D := C) V.weak)
  (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  {A D E : C.Obj} (f : C.Hom D A) (marked : M.weak f)
  (last : Cocycle V.weak D E)
local infixr:70 " ≫ " => C.thenDo

/-- Right-whisker the unnormalized coarse seed with the actual last
    strong roof. This uses its literal apex, so no base change of a
    coarse denominator is required. -/
def middle : Cocycle M.weak A E :=
  ⟨last.apex, last.left ≫ f, last.right, M.compose (keeps _ last.cover) marked⟩

/-- The ordinary seed from the old source has its strict graph into
    the right-whiskered coarse seed. -/
def middleGraph {h : C.Hom E D} (original : Graph h last) : Graph (h ≫ f) (middle V M keeps f marked last) :=
  ⟨original.value, (C.assoc _ _ _).symm.trans (congrArg (· ≫ f) original.left), original.right⟩

variable {first : Cocycle V.weak A D} (graph : Graph f first)

private theorem fits : (last.left ≫ graph.value) ≫ first.right = C.id last.apex ≫ last.left :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo last.left) graph.right).trans ((C.then_id _).trans (C.id_then _).symm))

/-- The exact graph of the first roof gives a map from the common
    coarse apex to the chosen strong pullback composite. -/
def refineApex : C.Hom last.apex (pair covers first last).apex := (pair covers first last).lift _ _ (fits V f last graph)

theorem refine_first : refineApex V covers f last graph ≫ (pair covers first last).left = last.left ≫ graph.value :=
  (pair covers first last).lift_left _ _ _

theorem refine_second : refineApex V covers f last graph ≫ (pair covers first last).right = C.id last.apex :=
  (pair covers first last).lift_right _ _ _

def widen (r : Cocycle V.weak A E) : Cocycle M.weak A E := ⟨r.apex, r.left, r.right, keeps _ r.cover⟩

/-- The resulting strict refinement preserves the two old legs of
    the coarse right-whiskered roof. -/
def intoComposite : Cocycle.Refinement M.weak (middle V M keeps f marked last) (widen V M keeps (compose covers first last)) where
  value := refineApex V covers f last graph
  left := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ first.left) (refine_first V covers f last graph)).trans
    ((C.assoc _ _ _).trans (congrArg (C.thenDo last.left) graph.left)))
  right := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ last.right) (refine_second V covers f last graph)).trans (C.id_then _))

/-- Following the old last graph into the common coarse apex and
    then refining gives exactly the original merged strong graph. -/
theorem reads_seed {h : C.Hom E D} (original : Graph h last) :
    original.value ≫ refineApex V covers f last graph = (merged covers graph original).value := by
  apply detect (pair covers first last)
  · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo original.value) (refine_first V covers f last graph)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ graph.value) original.left).trans
        (CoarseTripleSeed.merged_first covers graph original).symm)))
  · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo original.value) (refine_second V covers f last graph)).trans
      ((C.then_id _).trans (CoarseTripleSeed.merged_second covers graph original).symm))

end
end SyntacticCwF.Hammock.RightWhiskeredSeed
