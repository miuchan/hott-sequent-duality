import CubicalRecursiveCircleHereditarySoundness

namespace NatCubical.DependentVectors.RecursiveCircle.InteriorPeak

open BoundSides (Covers CubeSub Profile liftProfile)
open SimpleFunctions (ChartImage)

private def box (cap : Expr d) (guard : Profile d) (side : Expr (d+1)) : Expr d :=
  .hcomp cap (.cons guard side .empty)

private def unitBox (guard : Profile d) : Expr d :=
  box (.atom .base) guard (.atom .base)

private def shell (guard : Profile d) : Expr d :=
  box (unitBox guard) guard (unitBox (liftProfile guard))

private def wall : Profile 1 := [(0, false)]
private def outer : Profile 2 := liftProfile wall
private def seam : Profile 2 := outer ++ [(0, false)]

private def leftCap : Expr 1 :=
  box (unitBox []) wall (unitBox outer)

private def rightCap : Expr 1 :=
  box (unitBox wall) [] (unitBox outer)

private def initialCap : Expr 1 :=
  box leftCap [] (leftCap.reindex CubeSub.weaken)

private def intermediateLineCap : Expr 2 :=
  box (unitBox seam) outer (unitBox (liftProfile seam))

private def initialLine : Expr 2 :=
  box intermediateLineCap seam (shell (liftProfile seam))

private def finalLine : Expr 2 := shell seam

private def source : Expr 1 := box initialCap wall initialLine
private def left : Expr 1 := box leftCap wall finalLine
private def right : Expr 1 := box rightCap wall finalLine

private theorem checkedSource : SystemTyped source := by unfold SystemTyped; decide +kernel
private theorem checkedLeft : SystemTyped left := by unfold SystemTyped; decide +kernel
private theorem checkedRight : SystemTyped right := by unfold SystemTyped; decide +kernel

private theorem capToLeft : RawSync [] initialCap leftCap := by
  exact .contract (.full (wall := ([], leftCap.reindex CubeSub.weaken)) List.mem_cons_self
    (BoundSides.covers_empty _))

private theorem reduceLeftCap : RawSync [] leftCap (unitBox wall) := by
  refine .hcomp (.contract (.full (wall := ([], .atom .base)) List.mem_cons_self (BoundSides.covers_empty _))) ?_
  refine .cons wall (.contract (.full (wall := (outer, .atom .base)) List.mem_cons_self ?_)) .empty
  exact (BoundSides.coversB_iff _ _).mp rfl

private theorem capToRight : RawSync [] initialCap rightCap := by
  have image : ChartImage (CubeSub.weaken : CubeSub 1 2) [] [] :=
    ⟨[], List.mem_cons_self, BoundSides.covers_empty _⟩
  have wallMove := reduceLeftCap.reindex CubeSub.weaken image
  exact .hcomp reduceLeftCap (.cons [] wallMove .empty)

private theorem lineToFinal : RawSync outer initialLine finalLine := by
  refine .hcomp (.contract (.full (wall := (outer, unitBox (liftProfile seam))) List.mem_cons_self ?_)) ?_
  · exact fun _ member => member
  · refine .cons seam (.contract (.full
      (wall := (liftProfile seam, unitBox (liftProfile (liftProfile seam)))) List.mem_cons_self ?_)) .empty
    exact (BoundSides.covers_append_right outer seam).lift

private theorem toLeft : ReanchoredInteriorStep [] source left := by
  show ReanchoredInteriorStep [] source (left.anchorDeep [])
  exact .box capToLeft (.cons wall lineToFinal .empty) (by decide) checkedSource checkedLeft

private theorem toRight : ReanchoredInteriorStep [] source right := by
  show ReanchoredInteriorStep [] source (right.anchorDeep [])
  exact .box capToRight (.cons wall lineToFinal .empty) (by decide) checkedSource checkedRight

private theorem normalOfNoChoices {term : Expr 1} (empty : reanchoredCandidates [] term = []) :
    ReanchoredNormal [] term := by
  intro next move
  have member := (mem_reanchoredCandidates_iff _ _ _).mpr move
  rw [empty] at member
  exact nomatch member

private theorem leftNormal : ReanchoredNormal [] left :=
  normalOfNoChoices (by decide +kernel)

private theorem rightNormal : ReanchoredNormal [] right :=
  normalOfNoChoices (by decide +kernel)

private theorem different : ¬ SystemEq [] left right := by
  intro same
  have comparison := (checkSystemEq_iff _ _ _).mpr same
  have rejected : checkSystemEq [] left right = false := by decide +kernel
  rw [rejected] at comparison
  cases comparison

/-- A one-dimensional dormant box with one live side has a genuine
    interior/interior peak. Both outputs are irreducible even with
    deep pruning and reanchoring, and their cap extents differ on the
    generic chart. All atoms in this example are base points. -/
theorem interior_not_confluent_modulo :
    ∃ (source left right : Expr 1),
      SystemTyped source ∧ source.anchorDeep [] = source ∧ source.pruneDeep [] = source ∧
      ReanchoredInteriorStep [] source left ∧ ReanchoredInteriorStep [] source right ∧
      ReanchoredNormal [] left ∧ ReanchoredNormal [] right ∧ ¬ ReanchoredJoin [] left right := by
  refine ⟨source, left, right, checkedSource, rfl, rfl, toLeft, toRight, leftNormal, rightNormal, ?_⟩
  rintro ⟨leftResult, rightResult, leftPath, rightPath, equal⟩
  exact different (leftPath.eq_of_normal leftNormal ▸ rightPath.eq_of_normal rightNormal ▸ equal)

#guard checkSystemTyped source
#guard source.anchorDeep [] == source
#guard source.pruneDeep [] == source
#guard (reanchoredCandidates [] left).isEmpty
#guard (reanchoredCandidates [] right).isEmpty
#guard !(checkSystemEq [] left right)
#guard !(checkReanchoredJoin [] source)

private def emptyShells (count : Nat) (term : Expr d) : Expr d :=
  match count with
  | 0 => term
  | n+1 => .hcomp (emptyShells n term) .empty

private theorem emptyShells_strict (count : Nat) (term : Expr d) :
    SystemTyped (emptyShells count term) ↔ SystemTyped term := by
  induction count with
  | zero => exact Iff.rfl
  | succ count ih =>
    change SystemTyped (.hcomp (emptyShells count term) .empty) ↔ SystemTyped term
    rw [systemTyped_hcomp_iff]
    constructor
    · intro well
      exact ih.mp well.1.1
    · intro well
      refine ⟨⟨ih.mpr well, ?_⟩, ?_⟩
      · intro _ empty
        exact nomatch empty
      · intro _ empty
        exact nomatch empty

private theorem emptyShells_path {first next : Expr d} {chart : Profile d}
    (count : Nat) (path : HereditaryPath chart first next) :
    HereditaryPath chart (emptyShells count first) (emptyShells count next) := by
  induction count with
  | zero => exact path
  | succ count ih =>
    exact ih.lift (Expr.hcomp · .empty) (fun move => .single (.cap move))

private theorem emptyShells_normal {term : Expr d} {chart : Profile d} (count : Nat)
    (normal : HereditaryNormal chart term) : HereditaryNormal chart (emptyShells count term) := by
  induction count with
  | zero => exact normal
  | succ count ih =>
    intro next move
    change RawContextStep chart (.hcomp (emptyShells count term) .empty) next at move
    cases move with
    | cap step => exact ih _ step
    | full member _ => exact nomatch member
    | rows change => cases change

private abbrev relaxedShared := hereditaryNormalForm [] left

private theorem readsSame : hereditaryNormalForm [] right = relaxedShared := by decide +kernel
private theorem sharedNotStrict : ¬ SystemTyped relaxedShared := by unfold SystemTyped; decide +kernel

/-- The earlier genuine open obstruction disappears at any enclosing
    depth, and the common readback really needs relative certificates. -/
theorem repair_at_arbitrary_depth (depth : Nat) :
    ∃ (first next common : Expr 1), SystemTyped first ∧ SystemTyped next ∧
      HereditaryPath [] first common ∧ HereditaryPath [] next common ∧
      HereditaryTyped [] common ∧ HereditaryNormal [] common ∧ ¬ SystemTyped common ∧
      ContextualEquation [] first next := by
  let a := emptyShells depth left
  let b := emptyShells depth right
  let normal := emptyShells depth relaxedShared
  have aTyped : SystemTyped a := (emptyShells_strict _ _).mpr checkedLeft
  have bTyped : SystemTyped b := (emptyShells_strict _ _).mpr checkedRight
  have first : HereditaryPath [] a normal := emptyShells_path depth (hereditaryNormalForm_spec [] left).1
  have next : HereditaryPath [] b normal := emptyShells_path depth (readsSame ▸ (hereditaryNormalForm_spec [] right).1)
  exact ⟨a, b, normal, aTyped, bTyped, first, next,
    (hereditaryPath_certificate first (systemTyped_toHereditary [] _ aTyped)).1,
    emptyShells_normal depth (hereditaryNormalForm_spec [] left).2,
    fun typed => sharedNotStrict ((emptyShells_strict _ _).mp typed),
    rawSyncJoin_contextual first.toRawSync next.toRawSync aTyped bTyped⟩

#guard hereditaryNormalForm [] left == hereditaryNormalForm [] right
#guard !(checkSystemTyped (hereditaryNormalForm [] left))

end NatCubical.DependentVectors.RecursiveCircle.InteriorPeak
