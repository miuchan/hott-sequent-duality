import SyntacticCwFHammockRoofTripodCoherence
import SyntacticCwFHammockMovingRoofs

namespace SyntacticCwF.Hammock.CoarseTripleSeed

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose leftTripod rightTripod reassociate)
open RoofTripodCoherence (Reads chosen)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} {V : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
  {A B D E : C.Obj}
local infixr:70 " ≫ " => C.thenDo

/-- The strict graph of an original backward arrow into a chosen
    strong roof, retaining its denominator and identity return. -/
structure Graph (f : C.Hom B A) (r : Cocycle V A B) where
  value : C.Hom B r.apex
  left : value ≫ r.left = f
  right : value ≫ r.right = C.id B

variable (covers : HypercoverSystem (D := C) V)
  {p : Cocycle V A B} {q : Cocycle V B D} {r : Cocycle V D E}
  {f : C.Hom B A} {g : C.Hom D B} {h : C.Hom E D}
  (a : Graph f p) (b : Graph g q) (c : Graph h r)

private theorem fits : (g ≫ a.value) ≫ p.right = b.value ≫ q.left :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo g) a.right).trans ((C.then_id _).trans b.left.symm))

/-- Form the exact common seed into the actual chosen pullback of
    two strong reversals, without any further rechoice of roof. -/
def merged : Graph (g ≫ f) (compose covers p q) where
  value := (pair covers p q).lift (g ≫ a.value) b.value (fits a b)
  left := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ p.left) ((pair covers p q).lift_left _ _ _)).trans
    ((C.assoc _ _ _).trans (congrArg (C.thenDo g) a.left)))
  right := (C.assoc _ _ _).symm.trans ((congrArg (· ≫ q.right) ((pair covers p q).lift_right _ _ _)).trans b.right)

theorem merged_first : (merged covers a b).value ≫ (pair covers p q).left = g ≫ a.value :=
  (pair covers p q).lift_left _ _ _

theorem merged_second : (merged covers a b).value ≫ (pair covers p q).right = b.value :=
  (pair covers p q).lift_right _ _ _

abbrev leftGraph := merged covers (merged covers a b) c
abbrev rightGraph := merged covers a (merged covers b c)

/-- The shared strict three-way matching cone from the actual old
    source of the three coarse arrows. -/
def common : NatCubical.Glue.Sections.SignatureHypercoverSpanComposition.Tripod p q r E where
  first := h ≫ g ≫ a.value
  middle := h ≫ b.value
  last := c.value
  atFirst := (C.assoc _ _ _).trans ((congrArg (C.thenDo h) (fits a b)).trans (C.assoc _ _ _).symm)
  atLast := fits b c

/-- The left-parenthesized seed reads all three original graphs. -/
theorem left_reads : Reads (common a b c) (leftTripod covers p q r) (leftGraph covers a b c).value := by
  refine ⟨?_, ?_, merged_second covers (merged covers a b) c⟩
  · exact (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (pair covers p q).left) (merged_first covers (merged covers a b) c)).trans
      ((C.assoc _ _ _).trans (congrArg (C.thenDo h) (merged_first covers a b))))
  · exact (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (pair covers p q).right) (merged_first covers (merged covers a b) c)).trans
      ((C.assoc _ _ _).trans (congrArg (C.thenDo h) (merged_second covers a b))))

/-- The right-parenthesized seed gives the same complete original
    three-coordinate matching request. -/
theorem right_reads : Reads (common a b c) (rightTripod covers p q r) (rightGraph covers a b c).value := by
  refine ⟨(merged_first covers a (merged covers b c)).trans (C.assoc _ _ _), ?_, ?_⟩
  · exact (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (pair covers q r).left) (merged_second covers a (merged covers b c))).trans
      (merged_first covers b c))
  · exact (C.assoc _ _ _).symm.trans ((congrArg (· ≫ (pair covers q r).right) (merged_second covers a (merged covers b c))).trans
      (merged_second covers b c))

private theorem paste_read {X Y Z T : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} {p : C.Hom Z T}
    {row : C.Hom Y T} {target : C.Hom X T} (first : f ≫ row = target) (next : g ≫ p = row) : (f ≫ g) ≫ p = target :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo f) next).trans first)

/-- The exact chosen associator carries the old left seed graph to
    the old right seed graph, with all three apex coordinates and
    before any identification of roofs. -/
theorem reassociate_seed : (leftGraph covers a b c).value ≫ (reassociate covers p q r).value =
    (rightGraph covers a b c).value := by
  let loop := chosen p q r (RoofTripodCoherence.left covers p q r) (RoofTripodCoherence.right covers p q r)
  have left := left_reads covers a b c
  have actual : Reads (common a b c) (rightTripod covers p q r) ((leftGraph covers a b c).value ≫ (reassociate covers p q r).value) :=
    ⟨paste_read left.first loop.property.first, paste_read left.middle loop.property.middle, paste_read left.last loop.property.last⟩
  exact (RoofTripodCoherence.right covers p q r).unique (common a b c) actual (right_reads covers a b c)

/-- The two folded coarse arrows are literally equal at their
    original source and target. The roof graph returns stay fixed. -/
theorem coarse_associates : (h ≫ g) ≫ f = h ≫ (g ≫ f) := C.assoc _ _ _

section Selected

open MovingRoofs (Replacement)
open Reversals (WeakArrow)

variable (strong coarse : Marking C) (data : Replacement strong coarse)
  {A B : C.Obj} (f : C.Hom B A) (mark : coarse.weak f)

private abbrev arrow : WeakArrow coarse := ⟨B, A, f, mark⟩

/-- View a selected strong reversal as the actual ordinary cocycle
    with both exact strict legs. -/
def selectedRoof : Cocycle strong.weak A B :=
  ⟨data.selected.obj (arrow coarse f mark), data.cover.component (arrow coarse f mark),
    data.exit.component (arrow coarse f mark), data.coverMarked (arrow coarse f mark)⟩

/-- Its original strict graph is the actual one from the same
    unrestricted-square replacement. -/
def selectedGraph : Graph f (selectedRoof strong coarse data f mark) :=
  ⟨data.graph.component (arrow coarse f mark), data.graph_cover (arrow coarse f mark), data.graph_exit (arrow coarse f mark)⟩

end Selected
end
end SyntacticCwF.Hammock.CoarseTripleSeed
