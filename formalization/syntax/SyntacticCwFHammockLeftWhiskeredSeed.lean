import SyntacticCwFHammockRightWhiskeredSeed

namespace SyntacticCwF.Hammock.LeftWhiskeredSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose detect)
open CoarseTripleSeed (Graph merged)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V M : Marking C) (covers : HypercoverSystem (D := C) V.weak)
  (keeps : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  {A B E : C.Obj} (h : C.Hom E B) (first : Cocycle V.weak A B) (strongReturn : V.weak first.right)
local infixr:70 " ≫ " => C.thenDo

/-- Pull back the coarse datum along the actual strong return of
    the first reversal. The swapped orientation is deliberate. -/
abbrev raw := (covers.baseChange h first.right strongReturn).val

/-- The shared coarse roof needs only the coarse mark on its
    projection to the fixed first roof. -/
def middle (projectionMarked : M.weak (raw V covers h first strongReturn).right) : Cocycle M.weak A E :=
  ⟨(raw V covers h first strongReturn).apex, (raw V covers h first strongReturn).right ≫ first.left,
    (raw V covers h first strongReturn).left, M.compose projectionMarked (keeps _ first.cover)⟩

variable {f : C.Hom B A} (original : Graph f first)

private theorem seedFits : C.id E ≫ h = (h ≫ original.value) ≫ first.right :=
  (C.id_then _).trans ((C.assoc _ _ _).trans ((congrArg (C.thenDo h) original.right).trans (C.then_id _))).symm

/-- Lift the original folded source through the same swapped square,
    reading both the identity and the first old graph strictly. -/
def seedApex : C.Hom E (raw V covers h first strongReturn).apex :=
  (raw V covers h first strongReturn).lift (C.id _) (h ≫ original.value) (seedFits V h first original)

theorem seed_first : seedApex V covers h first strongReturn original ≫ (raw V covers h first strongReturn).left = C.id E :=
  (raw V covers h first strongReturn).lift_left _ _ _

theorem seed_second : seedApex V covers h first strongReturn original ≫ (raw V covers h first strongReturn).right = h ≫ original.value :=
  (raw V covers h first strongReturn).lift_right _ _ _

def middleGraph (projectionMarked : M.weak (raw V covers h first strongReturn).right) :
    Graph (h ≫ f) (middle V M covers keeps h first strongReturn projectionMarked) where
  value := seedApex V covers h first strongReturn original
  left := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ first.left) (seed_second V covers h first strongReturn original)).trans
    ((C.assoc _ _ _).trans (congrArg (C.thenDo h) original.left)))
  right := seed_first V covers h first strongReturn original

variable {last : Cocycle V.weak B E} (graph : Graph h last)

private theorem fits : (raw V covers h first strongReturn).right ≫ first.right =
    ((raw V covers h first strongReturn).left ≫ graph.value) ≫ last.left :=
  (raw V covers h first strongReturn).square.symm.trans ((C.assoc _ _ _).trans
    (congrArg (C.thenDo (raw V covers h first strongReturn).left) graph.left)).symm

def refineApex : C.Hom (raw V covers h first strongReturn).apex (pair covers first last).apex :=
  (pair covers first last).lift _ _ (fits V covers h first strongReturn graph)

theorem refine_first : refineApex V covers h first strongReturn graph ≫ (pair covers first last).left =
    (raw V covers h first strongReturn).right := (pair covers first last).lift_left _ _ _

theorem refine_second : refineApex V covers h first strongReturn graph ≫ (pair covers first last).right =
    (raw V covers h first strongReturn).left ≫ graph.value := (pair covers first last).lift_right _ _ _

/-- The two original outer legs remain exact when comparing the
    swapped pullback with the actual chosen strong composite roof. -/
def intoComposite (projectionMarked : M.weak (raw V covers h first strongReturn).right) :
    Cocycle.Refinement M.weak (middle V M covers keeps h first strongReturn projectionMarked)
      (RightWhiskeredSeed.widen V M keeps (compose covers first last)) where
  value := refineApex V covers h first strongReturn graph
  left := (C.assoc _ _ _).symm.trans (congrArg (· ≫ first.left) (refine_first V covers h first strongReturn graph))
  right := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ last.right) (refine_second V covers h first strongReturn graph)).trans
    ((C.assoc _ _ _).trans ((congrArg (C.thenDo (raw V covers h first strongReturn).left) graph.right).trans (C.then_id _))))

/-- Passing through the swapped coarse middle yields precisely the
    actual original chosen composite graph, before normalization. -/
theorem reads_seed : seedApex V covers h first strongReturn original ≫ refineApex V covers h first strongReturn graph =
    (merged covers original graph).value := by
  apply detect (pair covers first last)
  · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo (seedApex V covers h first strongReturn original))
      (refine_first V covers h first strongReturn graph)).trans
      ((seed_second V covers h first strongReturn original).trans (CoarseTripleSeed.merged_first covers original graph).symm))
  · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo (seedApex V covers h first strongReturn original))
      (refine_second V covers h first strongReturn graph)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ graph.value) (seed_first V covers h first strongReturn original)).trans
        ((C.id_then _).trans (CoarseTripleSeed.merged_second covers original graph).symm))))

end
end SyntacticCwF.Hammock.LeftWhiskeredSeed
