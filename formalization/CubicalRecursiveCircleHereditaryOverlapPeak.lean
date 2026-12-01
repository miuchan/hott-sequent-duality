import CubicalRecursiveCircleScopedReflection

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile)

/-- Dropping rows of a strict box is sound when the retained rows
    cover the same extent. The original open overlap equations suffice
    for comparing a removed row with its surviving cover. -/
theorem strictRowThinning {chart : Profile d} {cap : Expr d} {rows kept : Rows d}
    (typed : SystemTyped (.hcomp cap rows))
    (retained : ∀ row ∈ kept.entries, row ∈ rows.entries)
    (covered : extentIncluded chart rows kept) :
    SystemTyped (.hcomp cap kept) ∧ SystemEq chart (.hcomp cap rows) (.hcomp cap kept) := by
  obtain ⟨⟨capTyped, sides⟩, overlaps⟩ := (systemTyped_hcomp_iff cap rows).mp typed
  constructor
  · apply (systemTyped_hcomp_iff _ _).mpr
    exact ⟨⟨capTyped, fun row member => sides row (retained row member)⟩,
      fun first inFirst next inNext => overlaps first (retained first inFirst) next (retained next inNext)⟩
  · have reverse : extentIncluded chart kept rows := by
      intro row member _
      exact ⟨row, retained row member, BoundSides.covers_append_right _ _⟩
    refine .hcomp (systemEq_refl chart _ capTyped) ⟨covered, reverse⟩ ?_
    intro first inFirst next inNext
    have scope := (BoundSides.covers_append_right chart first.1).append
      (show Covers next.1 next.1 from fun _ literal => literal)
    exact (overlaps first inFirst next (retained next inNext)).refine scope.lift

namespace HereditaryOverlapPeak

private def xZero : Profile 2 := [(0, false)]
private def yZero : Profile 2 := [(1, false)]
private def fine : Profile 2 := xZero ++ yZero

private def cap : Expr 2 := .hcomp (.atom .base) (.cons yZero (.atom .base) .empty)
private def line : Expr 3 := cap.reindex CubeSub.weaken

private def coarseRows : Rows 2 := .cons xZero line .empty
private def fineRows : Rows 2 := .cons xZero line (.cons fine line .empty)
def coarseBox : Expr 2 := .hcomp cap coarseRows
def fineBox : Expr 2 := .hcomp cap fineRows

def source : Expr 2 :=
  .hcomp fineBox (.cons [] (fineBox.reindex CubeSub.weaken)
    (.cons [] (coarseBox.reindex CubeSub.weaken) .empty))

def fineResult : Expr 2 := .hcomp cap (.cons xZero line (.cons fine (.atom .base) .empty))

private theorem sourceTyped : SystemTyped source := by unfold SystemTyped; decide +kernel
private theorem fineTyped : SystemTyped fineBox := by unfold SystemTyped; decide +kernel

private theorem toFine : RawContextStep [] source fineBox :=
  .full (wall := ([], fineBox.reindex CubeSub.weaken)) List.mem_cons_self (BoundSides.covers_empty _)

private theorem toCoarse : RawContextStep [] source coarseBox :=
  .full (wall := ([], coarseBox.reindex CubeSub.weaken))
    (List.mem_cons_of_mem _ List.mem_cons_self) (BoundSides.covers_empty _)

private theorem contractFine : RawContextStep [] fineBox fineResult := by
  refine .rows (.tail xZero (.line fine (.full
    (wall := (liftProfile yZero, .atom .base)) List.mem_cons_self ?_)))
  exact (BoundSides.coversB_iff _ _).mp rfl

private theorem normalOfNoChoices {term : Expr 2} (empty : rawContextCandidates [] term = []) :
    HereditaryNormal [] term := by
  intro next move
  have member := (mem_rawContextCandidates_iff _ _ _).mpr move
  rw [empty] at member
  exact nomatch member

private theorem fineNormal : HereditaryNormal [] fineResult := normalOfNoChoices (by decide +kernel)
private theorem coarseNormal : HereditaryNormal [] coarseBox := normalOfNoChoices (by decide +kernel)

theorem outputs_not_systemEq : ¬ SystemEq [] fineResult coarseBox := by
  intro same
  have test := (checkSystemEq_iff _ _ _).mpr same
  have rejected : checkSystemEq [] fineResult coarseBox = false := by decide +kernel
  rw [rejected] at test
  cases test

/-- The raw structural relation may fail reflexivity on a certified
    hereditary normal form: its fine and coarse representatives now
    have different heads on their common live chart. -/
theorem fineResult_not_reflexive :
    HereditaryTyped [] fineResult ∧ HereditaryNormal [] fineResult ∧ ¬ SystemEq [] fineResult fineResult := by
  have typed := systemTyped_toHereditary [] fineBox fineTyped
  refine ⟨(contractFine.hereditary typed).1, fineNormal, ?_⟩
  intro same
  have accepted := (checkSystemEq_iff _ _ _).mpr same
  have rejected : checkSystemEq [] fineResult fineResult = false := by decide +kernel
  rw [rejected] at accepted
  cases accepted

/-- Duplicating an open line on a finer, covered guard gives that copy
    additional computation. The two resulting hereditary normal forms
    disagree on the fine overlap. -/
theorem nonconfluent_modulo :
    ∃ (source left right : Expr 2),
      SystemTyped source ∧
      HereditaryPath [] source left ∧ HereditaryPath [] source right ∧
      HereditaryTyped [] left ∧ HereditaryTyped [] right ∧
      HereditaryNormal [] left ∧ HereditaryNormal [] right ∧
      ¬ ∃ leftResult rightResult, HereditaryPath [] left leftResult ∧
        HereditaryPath [] right rightResult ∧ SystemEq [] leftResult rightResult := by
  have leftPath : HereditaryPath [] source fineResult := .more toFine (.single contractFine)
  have rightPath : HereditaryPath [] source coarseBox := .single toCoarse
  have valid := systemTyped_toHereditary [] source sourceTyped
  refine ⟨source, fineResult, coarseBox, sourceTyped, leftPath, rightPath,
    (hereditaryPath_certificate leftPath valid).1, (hereditaryPath_certificate rightPath valid).1,
    fineNormal, coarseNormal, ?_⟩
  rintro ⟨leftResult, rightResult, leftReduces, rightReduces, eq⟩
  exact outputs_not_systemEq (leftReduces.eq_of_normal fineNormal ▸ rightReduces.eq_of_normal coarseNormal ▸ eq)

theorem deleteFine : SystemTyped coarseBox ∧ SystemEq [] fineBox coarseBox := by
  apply strictRowThinning fineTyped
  · intro row member
    have same : row = (xZero, line) := List.mem_singleton.mp member
    subst row
    exact List.mem_cons_self
  · intro row member _
    have cases : row = (xZero, line) ∨ row = (fine, line) := by
      simpa only [fineRows, Rows.entries, List.mem_cons, List.not_mem_nil, or_false] using member
    rcases cases with rfl | rfl
    · exact ⟨(xZero, line), List.mem_cons_self, BoundSides.covers_append_right _ _⟩
    · exact ⟨(xZero, line), List.mem_cons_self, (BoundSides.covers_append_right [] fine).trans
        (BoundSides.covers_append_left xZero yZero)⟩

/-- A sound thinning before normalization avoids this particular
    obstruction and makes the selected presentations literally agree. -/
theorem delete_before_normalizing :
    ∃ (withFine withoutFine : Expr 2),
      SystemTyped withFine ∧ SystemTyped withoutFine ∧
      SystemEq [] withFine withoutFine ∧ HereditaryEquation [] withFine withoutFine ∧
      hereditaryNormalForm [] withoutFine = withoutFine := by
  exact ⟨fineBox, coarseBox, fineTyped, deleteFine.1, deleteFine.2,
    .original (.root (.extensional fineTyped deleteFine.1 deleteFine.2)),
    (hereditaryNormalForm_spec [] coarseBox).1.eq_of_normal coarseNormal |>.symm⟩

#guard checkSystemTyped source
#guard checkSystemEq [] fineBox coarseBox
#guard !(checkSystemTyped fineResult)
#guard (rawContextCandidates [] fineResult).isEmpty
#guard (rawContextCandidates [] coarseBox).isEmpty
#guard !(checkSystemEq [] fineResult coarseBox)
#guard !(checkSystemEq [] fineResult fineResult)
#guard !(checkHereditaryJoin [] fineBox coarseBox)

/-- Restricting both actual lines to their common chart before comparing
    restores a certified equality of the two new normal presentations. -/
theorem outputs_agree_on_overlaps :
    HereditaryEquation [] fineResult coarseBox ∧ HereditaryEquation [] fineResult fineResult := by
  let expanded : Rows 2 := .cons xZero line (.cons fine (.atom .base) .empty)
  have valid := fineResult_not_reflexive.1
  have coarse := systemTyped_toHereditary [] coarseBox deleteFine.1
  refine ⟨?_, ?_⟩
  · exact checkHereditarySystems_sound valid coarse
      (show checkHereditarySystems [] cap cap expanded coarseRows = true from by decide +kernel)
  · exact checkHereditarySystems_sound valid valid
      (show checkHereditarySystems [] cap cap expanded expanded = true from by decide +kernel)

/-- The recursive test can see the common-chart computation through
    another dormant box, while the single-layer test cannot. -/
theorem scoped_comparison_handles_nested_peak :
    checkHereditarySystems [] fineResult coarseBox .empty .empty = false ∧
      checkScopedNormalEq [] (.hcomp fineResult .empty) (.hcomp coarseBox .empty) = true := by
  decide +kernel

theorem outputs_have_same_scoped_code :
    scopedCircleCode [] fineResult = scopedCircleCode [] coarseBox :=
  hereditary_branches_same_code sourceTyped (.more toFine (.single contractFine)) (.single toCoarse)

#guard checkScopedContextualEq [] fineBox coarseBox
#guard !(checkScopedContextualEq ([] : Profile 2) (.atom (.loop (.literal 0 true))) (.atom .base))

end HereditaryOverlapPeak

end NatCubical.DependentVectors.RecursiveCircle
