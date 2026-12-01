import CubicalRussellUaFillCoherence
import CubicalMovingFillerPatch

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)
open SquareAxes

universe u v

namespace TwoWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {d : Nat} (input : TwoWallBox over d) (kan : Kan Cofibrations.original over)
variable (supplied : family.At ((d+1)+1))
variable (suppliedAt : over.apply supplied = context.restrict input.line CubeSub.weaken.lift)
variable (suppliedLower : family.restrict supplied (CubeSub.close false) = input.cap)
variable (suppliedWall : ∀ side, family.restrict supplied (CubeSub.close side).lift = input.walls side)

abbrev wholeBox := input.compareFillerBox kan supplied suppliedAt suppliedLower suppliedWall

/-- Use the chosen filling of the very same comparison box that
    computes the comparison of upper faces. -/
def wholeComparison : FillingImage (input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall).box where
  value := kan.cchmFilling.fill (input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall).box
    (input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall).allowed
  atParameter := kan.cchmFilling.atParameter _ _
  lower := kan.cchmFilling.lower _ _
  onSide := kan.cchmFilling.onSide _ _

theorem wholeComparison_upper :
    family.restrict (input.wholeComparison kan supplied suppliedAt suppliedLower suppliedWall).value (CubeSub.close true) =
      input.compareFiller kan supplied suppliedAt suppliedLower suppliedWall :=
  kan.cchmFilling.upper (input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall).box
    (input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall).allowed

theorem wholeComparison_comparisonFace (side : Bool) :
    family.restrict (input.wholeComparison kan supplied suppliedAt suppliedLower suppliedWall).value
      (CubeSub.close side : CubeSub ((d+1)+1) (d+1)).lift =
      if side then supplied else input.fill kan := by
  let boundary := input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall
  let closed : CubeSub ((d+1)+1) (d+1) := CubeSub.close side
  let active : (onK d side).holds closed := Extent.newest_close_active (d+1) side
  have visible : boundary.box.extent.holds closed := by
    cases side
    · exact Or.inl (Or.inl active)
    · exact Or.inl (Or.inr active)
  refine ((input.wholeComparison kan supplied suppliedAt suppliedLower suppliedWall).onSide closed visible).trans ?_
  refine (boundary.side_k side closed active visible).trans ?_
  change family.restrict (if side then supplied else input.fill kan)
    (((CubeSub.weaken : CubeSub (d+1) ((d+1)+1)).thenDo closed).lift) = _
  rw [show CubeSub.weaken.thenDo closed = CubeSub.identity from weaken_close (d+1) side]
  rw [cube_lift_identity, family.identity]

theorem wholeComparison_originalFace (side : Bool) :
    family.restrict (input.wholeComparison kan supplied suppliedAt suppliedLower suppliedWall).value
      (closeJ d side).lift = family.restrict (input.walls side) CubeSub.weaken.lift := by
  let boundary := input.wholeBox kan supplied suppliedAt suppliedLower suppliedWall
  let closed := closeJ d side
  let active : (onJ d side).holds closed := onJ_close d side
  have visible : boundary.box.extent.holds closed := by
    cases side
    · exact Or.inr (Or.inl active)
    · exact Or.inr (Or.inr active)
  refine ((input.wholeComparison kan supplied suppliedAt suppliedLower suppliedWall).onSide closed visible).trans ?_
  refine (boundary.side_j side closed active visible).trans ?_
  change family.restrict (family.restrict (input.walls side) CubeSub.weaken.lift)
    ((dropJ d).thenDo closed).lift = _
  rw [show (dropJ d).thenDo closed = CubeSub.identity from dropJ_close d side, cube_lift_identity, family.identity]

end TwoWallBox

namespace Russell.UaReindex

variable {d e f : Nat} (first : CubeSub d e) (next : CubeSub e f)
variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev pairPathFamily :=
  (pathOfCodes (finalA first next A) (finalB first next B)).displayed

private abbrev root := genericCube f
private abbrev parameterLine := (representable f).restrict (root (f := f)) CubeSub.weaken

private def lowerSection : Map (representable f) (pairPathFamily first next A B).total :=
  nameMap (context := (pairPathFamily first next A B).total)
    ⟨root (f := f), initialPath first next A B equivalence⟩

private def constantWall : (pairPathFamily first next A B).total.At (f+1) :=
  (pairPathFamily first next A B).total.restrict
    ((lowerSection first next A B equivalence).apply (root (f := f))) CubeSub.weaken

private theorem constantWall_at : (constantWall first next A B equivalence).1 = parameterLine (f := f) :=
  congrArg (fun (member : (pairPathFamily first next A B).total.At f) =>
    (representable f).restrict member.1 CubeSub.weaken)
    (nameMap_generic (context := (pairPathFamily first next A B).total)
      ⟨root (f := f), initialPath first next A B equivalence⟩)

def pairChosenBox : TwoWallBox (pairPathFamily first next A B).projection f where
  line := parameterLine (f := f)
  cap := (nearPath first next A B equivalence).value
  capAt := (nearPath first next A B equivalence).atLine.trans
    (congrArg (fun name => (representable f).restrict name CubeSub.weaken)
      (restrict_weaken_close (representable f) (root (f := f)) false).symm)
  walls side := if side then (farPath first next A B equivalence).value else constantWall first next A B equivalence
  wallAt side := by
    cases side
    · exact constantWall_at first next A B equivalence
    · exact (farPath first next A B equivalence).atLine
  wallLower side := by
    cases side
    · exact (restrict_weaken_close (pairPathFamily first next A B).total
        ((lowerSection first next A B equivalence).apply (root (f := f))) false).trans
          ((nearPath first next A B equivalence).endpoint false).symm
    · exact ((farPath first next A B equivalence).endpoint false).trans ((nearPath first next A B equivalence).endpoint true).symm

private noncomputable abbrev pairKan :=
  (fibrantPathOfCodes (finalA first next A) (finalB first next B)).kan

noncomputable def chosenPairBoundary : FourWallBox (pairPathFamily first next A B).projection f :=
  (pairChosenBox first next A B equivalence).wholeBox (pairKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)

/-- Whole selected filler of the existing pair-comparison box. -/
noncomputable def chosenPairWhole : FillingImage (chosenPairBoundary first next A B equivalence).box :=
  (pairChosenBox first next A B equivalence).wholeComparison (pairKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)

theorem chosenPairWhole_upper :
    (pairPathFamily first next A B).total.restrict (chosenPairWhole first next A B equivalence).value (CubeSub.close true) =
      compositionComparison first next A B equivalence :=
  (pairChosenBox first next A B equivalence).wholeComparison_upper (pairKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence)

theorem chosenPairWhole_carries_path :
    (pairPathFamily first next A B).total.restrict
      ((pairPathFamily first next A B).total.restrict (chosenPairWhole first next A B equivalence).value (CubeSub.close true))
      (swapFresh f) = (compositionHigherPath first next A B equivalence).value.2.value :=
  congrArg (fun member => (pairPathFamily first next A B).total.restrict member (swapFresh f))
    (chosenPairWhole_upper first next A B equivalence)

theorem chosenPairWhole_face (side : Bool) :
    (pairPathFamily first next A B).total.restrict (chosenPairWhole first next A B equivalence).value
      (CubeSub.close side : CubeSub ((f+1)+1) (f+1)).lift =
      if side then supplied first next A B equivalence
      else (pairChosenBox first next A B equivalence).fill (pairKan first next A B) :=
  (pairChosenBox first next A B equivalence).wholeComparison_comparisonFace (pairKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence) side

theorem chosenPairWhole_fixed (side : Bool) :
    (pairPathFamily first next A B).total.restrict (chosenPairWhole first next A B equivalence).value
      (closeJ f side).lift =
      (pairPathFamily first next A B).total.restrict ((pairChosenBox first next A B equivalence).walls side)
        CubeSub.weaken.lift :=
  (pairChosenBox first next A B equivalence).wholeComparison_originalFace (pairKan first next A B)
    (supplied first next A B equivalence) (supplied_at first next A B equivalence)
    (supplied_lower first next A B equivalence) (supplied_wall first next A B equivalence) side

private def renameFilling {family : Presheaf.{u}} {context : Presheaf.{v}}
    {over : Map family context} {n : Nat} {before after : Box over n}
    (same : before = after) (filler : FillingImage before) : FillingImage after := by
  subst after
  exact filler

private theorem renameFilling_value {family : Presheaf.{u}} {context : Presheaf.{v}}
    {over : Map family context} {n : Nat} {before after : Box over n}
    (same : before = after) (filler : FillingImage before) :
    (renameFilling same filler).value = filler.value := by
  subst after
  rfl

section Moving

variable (moving : Box (pairPathFamily first next A B).projection (((f+1)+1)+1))
variable (same : moving.pull (CubeSub.close false) = (chosenPairBoundary first next A B equivalence).box)
variable (opposite : FillingImage (moving.pull (CubeSub.close true)))
variable (allowed : Cofibrations.original.allows moving.extent)

private noncomputable def savedFace : FillingImage (moving.pull (CubeSub.close false)) :=
  renameFilling same.symm (chosenPairWhole first next A B equivalence)

/-- Prescribe the entire existing pair-comparison choice on the lower
    parameter face of an actual moving boundary. -/
noncomputable def carryChosenPair : FillingImage moving :=
  FillingImage.patchEndpoints moving (savedFace first next A B equivalence moving same) opposite
    (pairKan first next A B) allowed

theorem carryChosenPair_zero :
    (pairPathFamily first next A B).total.restrict
      (carryChosenPair first next A B equivalence moving same opposite allowed).value (CubeSub.close false).lift =
      (chosenPairWhole first next A B equivalence).value :=
  (FillingImage.patchEndpoints_end moving (savedFace first next A B equivalence moving same) opposite
    (pairKan first next A B) allowed false).trans
    (renameFilling_value same.symm (chosenPairWhole first next A B equivalence))

theorem carryChosenPair_one :
    (pairPathFamily first next A B).total.restrict
      (carryChosenPair first next A B equivalence moving same opposite allowed).value (CubeSub.close true).lift =
      opposite.value :=
  FillingImage.patchEndpoints_end moving (savedFace first next A B equivalence moving same) opposite (pairKan first next A B) allowed true

theorem carryChosenPair_existing_path :
    (pairPathFamily first next A B).total.restrict
      ((pairPathFamily first next A B).total.restrict
        ((pairPathFamily first next A B).total.restrict
          (carryChosenPair first next A B equivalence moving same opposite allowed).value (CubeSub.close false).lift)
        (CubeSub.close true))
      (swapFresh f) = (compositionHigherPath first next A B equivalence).value.2.value :=
  (congrArg (fun cube => (pairPathFamily first next A B).total.restrict
    ((pairPathFamily first next A B).total.restrict cube (CubeSub.close true)) (swapFresh f))
    (carryChosenPair_zero first next A B equivalence moving same opposite allowed)).trans
      (chosenPairWhole_carries_path first next A B equivalence)

end Moving

end Russell.UaReindex
end NatCubical.Glue.Sections
