import SyntacticCwFHammockBackwardQuotientSweep
import SyntacticCwFHammockReductionResolution

namespace SyntacticCwF.Hammock.ReductionChoiceSweep

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory (Zigzag)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V : Marking C) (X Y : C.Obj)

private abbrev Resolve := ReductionResolution.resolution V X Y

/-- Retain a complete chain of original word reductions, varying in
    the other simplicial direction by the original ladder restrictions. -/
def chains (k : Nat) : Simplicial.{u} where
  grade n := ((Resolve V X Y).row n).grade k
  restrict shape s := ((Resolve V X Y).restrict shape).apply s
  ident s := congrArg (fun f : Simplicial.Map _ _ => f.apply s) ((Resolve V X Y).ident _)
  comp a b s := (congrArg (fun f : Simplicial.Map _ _ => f.apply s) ((Resolve V X Y).comp a b))

/-- Reading a chosen original word commutes strictly with exterior
    original ladder restrictions. -/
def read (k : Nat) (i : Fin (k+1)) : Simplicial.Map (chains V X Y k) (rawMappingSpace V X Y) where
  apply chain := chain.obj i
  natural _ _ := rfl

def reindex {l k : Nat} (shape : Nerve.OrdinalMap l k) : Simplicial.Map (chains V X Y k) (chains V X Y l) where
  apply := fun s => Nerve.restrict s shape
  natural _ _ := rfl

theorem read_reindex {l k : Nat} (shape : Nerve.OrdinalMap l k) (i : Fin (l+1)) :
    (reindex V X Y shape).thenMap (read V X Y l i) = read V X Y k (shape.value i) := rfl

def common (k : Nat) : Simplicial.Map (chains V X Y k) (mappingSpace V X Y) :=
  (read V X Y k 0).thenMap (normalization V X Y)

/-- Every word of a reduction chain reads the same literal reduced
    ladder, including when the chosen chain index changes. -/
theorem common_at (k : Nat) (i : Fin (k+1)) :
    common V X Y k = (read V X Y k i).thenMap (normalization V X Y) :=
  Simplicial.Map.ext fun chain => Word.reduce_eq_of_steps
    (chain.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal k).Hom 0 i)).down.down

theorem common_reindex {l k : Nat} (shape : Nerve.OrdinalMap l k) :
    (reindex V X Y shape).thenMap (common V X Y l) = common V X Y k :=
  (common_at V X Y k (shape.value 0)).symm

variable (W : Marking C) (wide : ∀ {a b} (f : C.Hom a b), W.weak f)
  (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (ForwardFactorSweep.squares V W).weak q →
      V.weak (F.selected.map q))

/-- Each chosen word of the actual finite chain is expanded through
    the reduced hammock of the originally marked-arrow category. -/
def candidate (k : Nat) (i : Fin (k+1)) :
    Simplicial.Map (chains V X Y k) (mappingSpace (MarkedHorizontalChart.all V) X Y) :=
  ((read V X Y k i).thenMap (BackwardQuotientSweep.project V X Y)).thenMap
    (BackwardQuotientSweep.toMarked V X Y W wide F keeps)

theorem candidate_reindex {l k : Nat} (shape : Nerve.OrdinalMap l k) (i : Fin (l+1)) :
    (reindex V X Y shape).thenMap (candidate V X Y W wide F keeps l i) =
      candidate V X Y W wide F keeps k (shape.value i) := rfl

/-- Every candidate has a specified simplicial path from the literal
    common normalization, inside the original reduced hammock. -/
def compare (k : Nat) (i : Fin (k+1)) : Simplicial.Homotopy (common V X Y k)
    ((candidate V X Y W wide F keeps k i).thenMap (MarkedHorizontalChart.inclusion V X Y)) :=
  (common_at V X Y k i).symm ▸
    SignatureSimplicialHomotopyCategory.Homotopy.precompose
      (BackwardQuotientSweep.markedHomotopy V X Y W wide F keeps)
      ((read V X Y k i).thenMap (BackwardQuotientSweep.project V X Y))

private theorem cast_value {A B : Simplicial.{u}} {f f' g : Simplicial.Map A B}
    (same : f = f') (h : Simplicial.Homotopy f g) {n : Nat} (x : A.grade n) (time : Nerve.OrdinalMap n 1) :
    ((same ▸ h : Simplicial.Homotopy f' g)).value x time = h.value x time := by
  cases same
  rfl

private theorem cast_target {A B : Simplicial.{u}} {f g g' : Simplicial.Map A B}
    (same : g = g') (h : Simplicial.Homotopy f g) {n : Nat} (x : A.grade n) (time : Nerve.OrdinalMap n 1) :
    ((same ▸ h : Simplicial.Homotopy f g')).value x time = h.value x time := by
  cases same
  rfl

/-- The actual time-dependent ladder depends on the original selected
    word of the chain, with its unchanged exterior context. -/
theorem compare_value (k : Nat) (i : Fin (k+1)) {n : Nat} (s : (chains V X Y k).grade n)
    (time : Nerve.OrdinalMap n 1) :
    (compare V X Y W wide F keeps k i).value s time =
      Word.reduce (WholeForwardSweep.timed V W wide F keeps time (s.obj i)) :=
  (cast_value (common_at V X Y k i).symm
    (SignatureSimplicialHomotopyCategory.Homotopy.precompose
      (BackwardQuotientSweep.markedHomotopy V X Y W wide F keeps)
      ((read V X Y k i).thenMap (BackwardQuotientSweep.project V X Y))) s time).trans
    (cast_target (BackwardQuotientSweep.enterMarked_reads V X Y W wide F keeps).symm
      (BackwardQuotientSweep.homotopy V X Y W wide F keeps)
      ((BackwardQuotientSweep.project V X Y).apply (s.obj i)) time)

/-- Restrict the chosen reduction chain in the second ordinal
    direction without changing any ladder of the actual homotopy. -/
theorem compare_reindex {l k : Nat} (shape : Nerve.OrdinalMap l k) (i : Fin (l+1))
    {n : Nat} (s : (chains V X Y k).grade n) (time : Nerve.OrdinalMap n 1) :
    (compare V X Y W wide F keeps l i).value ((reindex V X Y shape).apply s) time =
      (compare V X Y W wide F keeps k (shape.value i)).value s time :=
  (compare_value V X Y W wide F keeps l i _ time).trans
    (compare_value V X Y W wide F keeps k (shape.value i) s time).symm

/-- Any two choices in any finite reduction chain give a specified
    two-leg simplicial zigzag within the original reduced hammock,
    with their exact original word readbacks. -/
theorem candidate_zigzag (k : Nat) (i j : Fin (k+1)) :
    Zigzag ((candidate V X Y W wide F keeps k i).thenMap (MarkedHorizontalChart.inclusion V X Y))
      ((candidate V X Y W wide F keeps k j).thenMap (MarkedHorizontalChart.inclusion V X Y)) :=
  .trans (.backward (compare V X Y W wide F keeps k i)) (.forward (compare V X Y W wide F keeps k j))

end
end SyntacticCwF.Hammock.ReductionChoiceSweep
