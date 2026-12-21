import CubicalSignatureNativeVerticalBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeVerticalAttachmentBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move first)
open SignatureNativePrefixVerticalPathTower (withClocks ClockBoundary includeGuard boundary signature)
open SignatureNativePathInputRule (Clock)
open SignatureNativeVerticalBaseChange (pull pullMove pullMove_comp clockIso clockMove clock_over guard_square boundary_square)
open SignatureNativePrefixCellAttachment (pushout over seed cell glue descend ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledAttachmentTower (rawSeed rawAttached rawCell seedLeg cellLeg)
open SignatureNativeCompiledVerticalTower (rule entry firstChart)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

section Raw

variable {A N : Context.{u}} (base : Map N A) (X : Object A)

abbrev originalStage := first (signature A) X
abbrev movedStage := first (signature N) (pull base X)

private abbrev guard := (includeGuard X).val
private abbrev attach := (boundary X).val
private abbrev oldInput := (withClocks Clock).obj X
private theorem fits : (attach X).thenMap X.project = (guard X).thenMap (oldInput X).project :=
  (boundary X).property.trans (includeGuard X).property.symm

private abbrev rawPull := SignatureNativePrefixCellAttachmentBaseChange.compare
  (guard X) (attach X) X.project (oldInput X).project (fits X) base

private abbrev rawGuardPull := SignatureNativePrefixCellAttachmentBaseChange.guardPull
  (guard X) (attach X) X.project (oldInput X).project (fits X) base

private abbrev rawBoundaryPull := SignatureNativePrefixCellAttachmentBaseChange.boundaryPull
  (attach X) X.project base

private def readGuard : Map (((attach X).thenMap X.project).pullback base)
    (pull base ((withClocks ClockBoundary).obj X)).total where
  apply point := ⟨point.val, (congrArg (fun map => map.apply point.val.2) (boundary X).property).symm.trans point.property⟩
  natural _ _ := rfl

/-- The inverse clock comparison, over the same pulled result. -/
def clockBack (Q : Context.{u}) : Move (pull base ((withClocks Q).obj X)) ((withClocks Q).obj (pull base X)) where
  val := (clockIso base Q X).backward
  property := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((clockIso base Q X).backward.apply point)) (clock_over base Q X)).symm.trans
      (congrArg (pull base ((withClocks Q).obj X)).project.apply ((clockIso base Q X).forward_backward point))

private theorem inverse_guard :
    (pullMove base (includeGuard X)).thenDo (clockBack base X Clock) =
      (clockBack base X ClockBoundary).thenDo (includeGuard (pull base X)) := rfl

private theorem inverse_boundary :
    (pullMove base (boundary X)) = (clockBack base X ClockBoundary).thenDo (boundary (pull base X)) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have mapped := congrArg (fun move => move.val.apply ((clockIso base ClockBoundary X).backward.apply point))
    (boundary_square base X)
  exact (congrArg (pullMove base (boundary X)).val.apply
    ((clockIso base ClockBoundary X).forward_backward point)).symm.trans mapped.symm

private theorem forward_agrees :
    (boundary (pull base X)).val.thenMap (pullMove base (originalStage X).inclusion).val =
      (includeGuard (pull base X)).val.thenMap ((clockMove base Clock X).val.thenMap
        (pullMove base (originalStage X).operation).val) := by
  calc
    _ = (clockMove base ClockBoundary X).val.thenMap
          (pullMove base ((boundary X).thenDo (originalStage X).inclusion)).val := by
      exact congrArg (fun move => move.val.thenMap (pullMove base (originalStage X).inclusion).val)
        (boundary_square base X)
    _ = (clockMove base ClockBoundary X).val.thenMap
          (pullMove base ((includeGuard X).thenDo (originalStage X).operation)).val :=
      congrArg (fun move => (clockMove base ClockBoundary X).val.thenMap (pullMove base move).val)
        (Subtype.ext (originalStage X).boundary_eq.symm)
    _ = _ :=
      congrArg (fun move => move.val.thenMap (pullMove base (originalStage X).operation).val)
        (guard_square base X).symm

/-- Base change carries the literal first attaching map to the first
    stage in the new result slice, preserving its original parameters. -/
def forward : Move (movedStage base X).after (pull base (originalStage X).after) where
  val := descend (includeGuard (pull base X)).val (boundary (pull base X)).val
    (pullMove base (originalStage X).inclusion).val
    ((clockMove base Clock X).val.thenMap (pullMove base (originalStage X).operation).val)
    (forward_agrees base X)
  property := ext (includeGuard (pull base X)).val (boundary (pull base X)).val rfl (clockMove base Clock X).property

private theorem backward_agrees :
    (rawBoundaryPull base X).thenMap (movedStage base X).inclusion.val =
      (rawGuardPull base X).thenMap ((clockBack base X Clock).val.thenMap (movedStage base X).operation.val) := by
  have square : (pullMove base (boundary X)).val.thenMap (movedStage base X).inclusion.val =
      (pullMove base (includeGuard X)).val.thenMap ((clockBack base X Clock).val.thenMap (movedStage base X).operation.val) := by
    calc
      _ = (clockBack base X ClockBoundary).val.thenMap
          ((boundary (pull base X)).val.thenMap (movedStage base X).inclusion.val) :=
        congrArg (fun move => move.val.thenMap (movedStage base X).inclusion.val) (inverse_boundary base X)
      _ = (clockBack base X ClockBoundary).val.thenMap
            ((includeGuard (pull base X)).val.thenMap (movedStage base X).operation.val) :=
        congrArg ((clockBack base X ClockBoundary).val.thenMap) (movedStage base X).boundary_eq.symm
      _ = _ := congrArg (fun move => move.val.thenMap (movedStage base X).operation.val) (inverse_guard base X).symm
  exact congrArg (readGuard base X).thenMap square

private def backwardRaw : Map (SignatureNativePrefixCellAttachmentBaseChange.moved
      (guard X) (attach X) X.project (oldInput X).project (fits X) base) (movedStage base X).after.total :=
  descend (rawGuardPull base X) (rawBoundaryPull base X)
    (movedStage base X).inclusion.val ((clockBack base X Clock).val.thenMap (movedStage base X).operation.val)
    (backward_agrees base X)

private theorem backwardRaw_over : (backwardRaw base X).thenMap (movedStage base X).after.project =
    SignatureNativePrefixCellAttachmentBaseChange.movedOver
      (guard X) (attach X) X.project (oldInput X).project (fits X) base :=
  ext (rawGuardPull base X) (rawBoundaryPull base X) rfl (clockBack base X Clock).property

def backward : Move (pull base (originalStage X).after) (movedStage base X).after where
  val := (rawPull base X).backward.thenMap (backwardRaw base X)
  property := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((rawPull base X).backward.apply point)) (backwardRaw_over base X)).trans
      ((congrArg (fun map => map.apply ((rawPull base X).backward.apply point))
        (SignatureNativePrefixCellAttachmentBaseChange.compare_over
          (guard X) (attach X) X.project (oldInput X).project (fits X) base)).symm.trans
        (congrArg (pull base (originalStage X).after).project.apply ((rawPull base X).forward_backward point)))

theorem forward_seed :
    (movedStage base X).inclusion.thenDo (forward base X) = pullMove base (originalStage X).inclusion := rfl

theorem forward_cell :
    (movedStage base X).operation.thenDo (forward base X) =
      (clockMove base Clock X).thenDo (pullMove base (originalStage X).operation) := rfl

theorem backward_seed :
    (pullMove base (originalStage X).inclusion).thenDo (backward base X) = (movedStage base X).inclusion := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let raw := seed (rawGuardPull base X) (rawBoundaryPull base X)
  exact congrArg (backwardRaw base X).apply ((rawPull base X).backward_forward (raw.apply point))

theorem backward_cell :
    (pullMove base (originalStage X).operation).thenDo (backward base X) =
      (clockBack base X Clock).thenDo (movedStage base X).operation := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let raw := cell (rawGuardPull base X) (rawBoundaryPull base X)
  exact congrArg (backwardRaw base X).apply ((rawPull base X).backward_forward (raw.apply point))

private theorem left_inverse : (forward base X).thenDo (backward base X) = Move.id (movedStage base X).after := by
  apply Subtype.ext
  apply ext (includeGuard (pull base X)).val (boundary (pull base X)).val
  · exact congrArg Subtype.val (backward_seed base X)
  · change (clockMove base Clock X).val.thenMap
      ((pullMove base (originalStage X).operation).thenDo (backward base X)).val = (movedStage base X).operation.val
    have shuffles := congrArg (fun move => (clockMove base Clock X).val.thenMap move.val) (backward_cell base X)
    exact shuffles.trans (Map.equal_of_apply_eq fun point =>
      congrArg (movedStage base X).operation.val.apply ((clockIso base Clock X).backward_forward point))

private theorem right_inverse : (backward base X).thenDo (forward base X) = Move.id (pull base (originalStage X).after) := by
  apply Subtype.ext
  have lifts : (rawPull base X).forward.thenMap ((backward base X).thenDo (forward base X)).val = (rawPull base X).forward := by
    apply ext (rawGuardPull base X) (rawBoundaryPull base X)
    · change (((pullMove base (originalStage X).inclusion).thenDo (backward base X)).thenDo (forward base X)).val = _
      exact (congrArg (fun move => (move.thenDo (forward base X)).val) (backward_seed base X)).trans
        (congrArg Subtype.val (forward_seed base X))
    · change (((pullMove base (originalStage X).operation).thenDo (backward base X)).thenDo (forward base X)).val = _
      have firstLeg := congrArg (fun move => (move.thenDo (forward base X)).val) (backward_cell base X)
      have read := congrArg (fun move => (clockBack base X Clock).val.thenMap move.val) (forward_cell base X)
      exact firstLeg.trans (read.trans (Map.equal_of_apply_eq fun point =>
        congrArg (pullMove base (originalStage X).operation).val.apply ((clockIso base Clock X).forward_backward point)))
  apply Map.equal_of_apply_eq
  intro d point
  have onRaw := congrArg (fun map => map.apply ((rawPull base X).backward.apply point)) lifts
  have atPoint := (rawPull base X).forward_backward point
  exact (congrArg ((backward base X).thenDo (forward base X)).val.apply atPoint).symm.trans (onRaw.trans atPoint)

def firstIso : Iso (movedStage base X).after.total (pull base (originalStage X).after).total where
  forward := (forward base X).val
  backward := (backward base X).val
  backward_forward point := congrArg (fun move => move.val.apply point) (left_inverse base X)
  forward_backward point := congrArg (fun move => move.val.apply point) (right_inverse base X)

end Raw

section Compiled

variable {B N : Context.{u}} (X : Model B) (base : Map N X.index.family.total)

abbrev compiledSeed := rawSeed (entry := entry B) X
abbrev compiledAttachment := rawAttached (rule B) X
abbrev compiledStage := movedStage base (compiledSeed X)

/-- Re-read the original compiled attachment in the new result slice
    as the first stage of the actual native vertical rule. -/
def enter : Move (pull base (compiledAttachment X)) (compiledStage X base).after :=
  (pullMove base (firstChart X).enter).thenDo (backward base (compiledSeed X))

def leave : Move (compiledStage X base).after (pull base (compiledAttachment X)) :=
  (forward base (compiledSeed X)).thenDo (pullMove base (firstChart X).leave)

private theorem enter_leave : (enter X base).thenDo (leave X base) = Move.id (pull base (compiledAttachment X)) := by
  change ((pullMove base (firstChart X).enter).thenDo
    ((backward base (compiledSeed X)).thenDo (forward base (compiledSeed X)))).thenDo
    (pullMove base (firstChart X).leave) = _
  have remove := congrArg (fun center => ((pullMove base (firstChart X).enter).thenDo center).thenDo
    (pullMove base (firstChart X).leave)) (right_inverse base (compiledSeed X))
  exact remove.trans (congrArg (fun move => pullMove base move) (firstChart X).enter_leave)

private theorem leave_enter : (leave X base).thenDo (enter X base) = Move.id (compiledStage X base).after := by
  change ((forward base (compiledSeed X)).thenDo
    (pullMove base ((firstChart X).leave.thenDo (firstChart X).enter))).thenDo (backward base (compiledSeed X)) = _
  have remove := congrArg (fun center => ((forward base (compiledSeed X)).thenDo (pullMove base center)).thenDo
    (backward base (compiledSeed X))) (firstChart X).leave_enter
  exact remove.trans (left_inverse base (compiledSeed X))

def compiledIso : Iso (pull base (compiledAttachment X)).total (compiledStage X base).after.total where
  forward := (enter X base).val
  backward := (leave X base).val
  backward_forward point := congrArg (fun map => map.val.apply point) (enter_leave X base)
  forward_backward point := congrArg (fun map => map.val.apply point) (leave_enter X base)

def compiledInput : Move (pull base (rawCell (rule B) X)) ((withClocks Clock).obj (pull base (compiledSeed X))) :=
  (pullMove base (firstChart X).cellMove).thenDo (clockBack base (compiledSeed X) Clock)

theorem enter_seed : (pullMove base (seedLeg (rule B) X)).thenDo (enter X base) = (compiledStage X base).inclusion := by
  change (pullMove base ((seedLeg (rule B) X).thenDo (firstChart X).enter)).thenDo
    (backward base (compiledSeed X)) = _
  have named := congrArg (fun move => (pullMove base move).thenDo (backward base (compiledSeed X)))
    (firstChart X).enter_seed
  exact named.trans (backward_seed base (compiledSeed X))

theorem enter_cell : (pullMove base (cellLeg (rule B) X)).thenDo (enter X base) =
    (compiledInput X base).thenDo (compiledStage X base).operation := by
  change (pullMove base ((cellLeg (rule B) X).thenDo (firstChart X).enter)).thenDo
    (backward base (compiledSeed X)) = _
  have named := congrArg (fun move => (pullMove base move).thenDo (backward base (compiledSeed X)))
    (firstChart X).enter_cell
  exact named.trans (congrArg ((pullMove base (firstChart X).cellMove).thenDo) (backward_cell base (compiledSeed X)))

open SignatureNativePrefixVerticalPathTower (evaluate evaluate_natural writtenIso pointObject)
open SignatureNativeCompiledVerticalTower (evaluated seedPack)
open SignatureNativeVerticalBaseChange (evaluate_square)

abbrev compiledEvaluation : Move (rawCell (rule B) X) (compiledSeed X) :=
  ⟨(evaluated X).value, (evaluated X).over⟩

private theorem actual_evaluation :
    (firstChart X).cellMove.thenDo (evaluate (compiledSeed X)) = compiledEvaluation X := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply ((writtenIso X).backward.apply point)) (evaluate_natural (seedPack X))

/-- The original compiled evaluator agrees with the raw vertical
    evaluator after arbitrary change of the declared result index. -/
theorem pulled_evaluation :
    (compiledInput X base).thenDo (evaluate (pull base (compiledSeed X))) = pullMove base (compiledEvaluation X) := by
  have transported := congrArg ((compiledInput X base).thenDo) (evaluate_square base (compiledSeed X))
  refine transported.trans ?_
  change ((pullMove base (firstChart X).cellMove).thenDo
    ((clockBack base (compiledSeed X) Clock).thenDo (clockMove base Clock (compiledSeed X)))).thenDo
    (pullMove base (evaluate (compiledSeed X))) = _
  have inverse : (clockBack base (compiledSeed X) Clock).thenDo (clockMove base Clock (compiledSeed X)) =
      Move.id (pull base ((withClocks Clock).obj (compiledSeed X))) :=
    Subtype.ext (Map.equal_of_apply_eq (clockIso base Clock (compiledSeed X)).forward_backward)
  have removed := congrArg (fun square => ((pullMove base (firstChart X).cellMove).thenDo square).thenDo
    (pullMove base (evaluate (compiledSeed X)))) inverse
  exact removed.trans (congrArg (pullMove base) (actual_evaluation X))

section Completion

open SignatureNativePrefixRecursiveCellTower.Ordinal (verticalComplete)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap)

variable {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)

/-- In the changed result slice the original vertical continuity proof
    completes the actual pulled seed, with the compiled first attachment. -/
abbrev completion : (history (O := O) (signature N) (compiledStage X base) start).Complete :=
  verticalComplete (pull base (compiledSeed X)) start noLast

abbrev seedUnit : Move (pull base (compiledSeed X)) (completion X base (start := start) noLast).algebra.carrier :=
  (baseMap least (completion X base noLast)).before

def attachmentUnit : Move (pull base (compiledAttachment X)) (completion X base (start := start) noLast).algebra.carrier :=
  (enter X base).thenDo (baseMap least (completion X base noLast)).after

theorem attachmentUnit_seed :
    (pullMove base (seedLeg (rule B) X)).thenDo (attachmentUnit X base noLast least) = seedUnit X base noLast least := by
  change (((pullMove base (seedLeg (rule B) X)).thenDo (enter X base))).thenDo
    (baseMap least (completion X base noLast)).after = _
  have named := congrArg (fun move => move.thenDo (baseMap least (completion X base noLast)).after) (enter_seed X base)
  exact named.trans (Subtype.ext (baseMap least (completion X base noLast)).onSeed)

theorem attachmentUnit_cell :
    (pullMove base (cellLeg (rule B) X)).thenDo (attachmentUnit X base noLast least) =
      (compiledInput X base).thenDo ((completion X base noLast).algebra.evaluate (seedUnit X base noLast least)) := by
  change (((pullMove base (cellLeg (rule B) X)).thenDo (enter X base))).thenDo
    (baseMap least (completion X base noLast)).after = _
  have named := congrArg (fun move => move.thenDo (baseMap least (completion X base noLast)).after) (enter_cell X base)
  exact named.trans (Subtype.ext (congrArg (compiledInput X base).val.thenMap
    (baseMap least (completion X base noLast)).onOperations))

end Completion
end Compiled

end
end NatCubical.Glue.Sections.SignatureNativeVerticalAttachmentBaseChange
