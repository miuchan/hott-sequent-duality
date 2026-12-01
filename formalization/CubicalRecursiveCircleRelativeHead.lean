import CubicalRecursiveCircleRelativeFrames

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile coversB coversB_iff liftProfile pullCube)
open SimpleFunctions (ChartImage)

private theorem coversUnion {scope first next : Profile d}
    (a : Covers scope first) (b : Covers scope next) : Covers scope (first ++ next) := by
  intro literal member
  rcases List.mem_append.mp member with inFirst | inNext
  · exact a literal inFirst
  · exact b literal inNext

private theorem closingChart {source target : Profile d} (covers : Covers target source) (upper : Bool) :
    ChartImage (CubeSub.close upper) (liftProfile source) target := by
  refine ⟨source, ?_, covers⟩
  rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
  exact List.mem_cons_self

/-- A selected full wall of an actual relative frame. -/
structure RelativeFrame.Head {chart : Profile d} (frame : RelativeFrame chart) where
  wall : Profile d × Expr (d+1)
  present : wall ∈ frame.rows.entries
  active : Covers chart wall.1

def RelativeFrame.Head.upper {chart : Profile d} {frame : RelativeFrame chart}
    (chosen : frame.Head) : Expr d :=
  chosen.wall.2.endpoint true

theorem RelativeFrame.Head.typed {chart : Profile d} {frame : RelativeFrame chart}
    (chosen : frame.Head) : SystemTyped chosen.upper :=
  systemTyped_reindex _ (frame.lineTyped chosen.wall chosen.present) (CubeSub.close true)

def RelativeFrame.selectHead {chart : Profile d} (frame : RelativeFrame chart) : Option frame.Head :=
  match selected : frame.rows.entries.find? (fun row => coversB chart row.1) with
  | none => none
  | some wall => some ⟨wall, List.mem_of_find?_eq_some selected,
      (coversB_iff _ _).mp (List.find?_some (p := fun row : Profile d × Expr (d+1) => coversB chart row.1) selected)⟩

theorem RelativeFrame.selectHead_isSome_iff {chart : Profile d} (frame : RelativeFrame chart) :
    frame.selectHead.isSome = true ↔ hasGuard frame.rows chart := by
  simp only [hasGuard, ← coversB_iff, ← List.find?_isSome]
  unfold RelativeFrame.selectHead
  split
  · rename_i found
    constructor
    · intro impossible
      cases impossible
    · intro valid
      exact Bool.noConfusion (valid.symm.trans (congrArg Option.isSome found))
  · rename_i found
    exact ⟨fun _ => congrArg Option.isSome found, fun _ => rfl⟩

/-- Distinct enabled walls have contextually equal actual upper values.
    This uses the full moving overlap equation, not just its lower edge. -/
theorem RelativeFrame.upper_eq {chart : Profile d} {frame : RelativeFrame chart}
    (first next : frame.Head) : ContextualEquation chart first.upper next.upper := by
  have overlap := frame.overlap first.wall first.present next.wall next.present
  exact overlap.reindex (CubeSub.close true) (closingChart (coversUnion first.active next.active) true)

/-- An arbitrary compatible field update commutes with full-side
    elimination in the old contextual equation at the two actual outputs. -/
theorem RelativeFrameEq.upper_eq {chart : Profile d} {left right : RelativeFrame chart}
    (changed : RelativeFrameEq left right) (first : left.Head) (next : right.Head) :
    ContextualEquation chart first.upper next.upper := by
  obtain ⟨old, inOld, oldToNew⟩ := changed.2.oldLine next.wall next.present
  let previous : left.Head := ⟨(next.wall.1, old), inOld, next.active⟩
  have covering := coversUnion (fun _ member => member : Covers chart chart) next.active
  exact (left.upper_eq first previous).trans
    (oldToNew.reindex (CubeSub.close true) (closingChart covering true))

/-- A relative head may be eliminated after compatible field changes.
    Any strict representative certifies that elimination as an ordinary
    contextual equation, even when the changed frame is not strict. -/
theorem RelativeFrameEq.strict_full {chart : Profile d} {strict changed : RelativeFrame chart}
    (same : RelativeFrameEq strict changed) (typed : SystemTyped strict.term) (selected : changed.Head) :
    ContextualEquation chart strict.term selected.upper := by
  obtain ⟨old, inOld, oldToNew⟩ := same.2.oldLine selected.wall selected.present
  let previous : strict.Head := ⟨(selected.wall.1, old), inOld, selected.active⟩
  have root : ContextualEquation chart strict.term previous.upper :=
    .root (.full (wall := previous.wall) typed previous.present previous.active)
  exact root.trans (same.upper_eq previous selected)

def RelativeFrame.normalizeSelectedHead {chart : Profile d} (frame : RelativeFrame chart) : Option (Expr d) :=
  frame.normalizeFields.selectHead.map (fun head => reanchoredNormalForm chart head.upper)

theorem RelativeFrame.normalizeSelectedHead_sound {chart : Profile d} {frame : RelativeFrame chart}
    (typed : SystemTyped frame.term) {result : Expr d}
    (selected : frame.normalizeSelectedHead = some result) :
    SystemTyped result ∧ ContextualEquation chart frame.term result ∧ ReanchoredNormal chart result := by
  unfold RelativeFrame.normalizeSelectedHead at selected
  cases choice : frame.normalizeFields.selectHead with
  | none =>
    simp [choice] at selected
  | some head =>
    rw [choice, Option.map_some] at selected
    injection selected with equal
    subst result
    have ⟨path, normal⟩ := reanchoredNormalForm_spec chart head.upper
    exact ⟨reanchoredPath_target_typed path head.typed,
      (frame.normalizeFields_eq.strict_full typed head).trans (reanchoredPath_equation path head.typed), normal⟩

/-- The strict readback of one term. Its source equation and weight
    certificate may be used inside any arbitrarily nested relative frame. -/
structure NestedReadback (chart : Profile d) (source : Expr d) where
  term : Expr d
  typed : SystemTyped term
  sound : ContextualEquation chart source term
  normal : ReanchoredNormal chart term
  weight : term.contextWeight ≤ source.contextWeight

private theorem pathWeight {chart : Profile d} {source term : Expr d} (path : ReanchoredPath chart source term) :
    term.contextWeight ≤ source.contextWeight := by
  induction path with
  | refl => exact Nat.le_refl _
  | more step _ ih => exact Nat.le_trans ih (Nat.le_of_lt step.decreases)

private def readbackStrict (chart : Profile d) (source : Expr d) (typed : SystemTyped source) :
    NestedReadback chart source :=
  let choice := reanchoredNormalForm_spec chart source
  ⟨reanchoredNormalForm chart source, reanchoredPath_target_typed choice.1 typed,
    reanchoredPath_equation choice.1 typed, choice.2, pathWeight choice.1⟩

private structure RowsReadback (chart : Profile d) (source : Rows d) where
  rows : Rows d
  sound : ContextualRowsEquation chart source rows
  weight : rows.contextWeight ≤ source.contextWeight

private def Rows.readbackThrough (chart : Profile d) (source : Rows d)
    (fields : ∀ row ∈ source.entries, NestedReadback (liftProfile (chart ++ row.1)) row.2) :
    RowsReadback chart source :=
  match source with
  | .empty => ⟨.empty, .empty, Nat.le_refl _⟩
  | .cons face line rest =>
    let next := fields (face, line) List.mem_cons_self
    let tail := rest.readbackThrough chart (fun row member => fields row (List.mem_cons_of_mem _ member))
    ⟨.cons face next.term tail.rows, .cons face next.sound tail.sound, Nat.add_le_add next.weight tail.weight⟩
termination_by structural source

private theorem Rows.rowWeight (rows : Rows d) (row : Profile d × Expr (d+1)) (member : row ∈ rows.entries) :
    row.2.contextWeight ≤ rows.contextWeight :=
  match rows with
  | .empty => nomatch member
  | .cons face line rest => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | member
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (rest.rowWeight row member) (Nat.le_add_left _ _)
termination_by structural rows

private theorem selectedWeight {chart : Profile d} {frame : RelativeFrame chart} (head : frame.Head) :
    head.upper.contextWeight < frame.term.contextWeight := by
  have endpoint : head.upper.contextWeight ≤ head.wall.2.contextWeight := by
    unfold RelativeFrame.Head.upper Expr.endpoint
    rw [← CubeSub.close_fromBasic]
    exact head.wall.2.basic_weight _
  have line := frame.rows.rowWeight head.wall head.present
  change head.upper.contextWeight < frame.cap.contextWeight + frame.rows.contextWeight + 1
  omega

private theorem anchorContains {chart : Profile d} {rows : Rows d} {row : Profile d × Expr (d+1)}
    (member : row ∈ (rows.anchorDeep chart).entries) : Covers row.1 chart := by
  obtain ⟨old, inOld, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp member
  exact BoundSides.covers_append_left _ _

/-- Recursively normalize the actual cap and lines, update their
    contextual boundaries, and eliminate an enabled relative head.
    For a dormant relative frame with no strict readback, retain the
    strictly typed anchored source and use the old strict normalizer. -/
def normalizeNestedStrict (chart : Profile d) (source : Expr d) (typed : SystemTyped source) :
    NestedReadback chart source :=
  match source with
  | .atom value => readbackStrict chart (.atom value) typed
  | .hcomp cap rows => by
    let anchoredTyped := typed.anchorDeep_typed chart
    let initial := RelativeFrame.ofStrict chart anchoredTyped (fun _ member => anchorContains member)
    have entered : ContextualEquation chart (.hcomp cap rows) initial.term :=
      .root (.extensional typed anchoredTyped (typed.anchorDeep_equivalent chart))
    have capSmall : initial.cap.contextWeight < (Expr.hcomp cap rows).contextWeight := by
      change (cap.anchorDeep chart).contextWeight < cap.contextWeight + rows.contextWeight + 1
      rw [Expr.anchorDeep_weight]
      omega
    let movedCap := normalizeNestedStrict chart initial.cap initial.capTyped
    let movedRows := initial.rows.readbackThrough chart (fun row member =>
      have sideSmall : row.2.contextWeight < (Expr.hcomp cap rows).contextWeight := by
        have bound := initial.rows.rowWeight row member
        change row.2.contextWeight ≤ (rows.anchorDeep chart).contextWeight at bound
        rw [Rows.anchorDeep_weight] at bound
        change row.2.contextWeight < cap.contextWeight + rows.contextWeight + 1
        omega
      normalizeNestedStrict (liftProfile (chart ++ row.1)) row.2 (initial.lineTyped row member))
    let relative := initial.replace movedCap.sound movedRows.sound
    have edits : RelativeFrameEq initial relative := ⟨movedCap.sound, movedRows.sound⟩
    have oldWeight : initial.term.contextWeight = (Expr.hcomp cap rows).contextWeight := by
      change ((Expr.hcomp cap rows).anchorDeep chart).contextWeight = (Expr.hcomp cap rows).contextWeight
      exact Expr.anchorDeep_weight _ chart
    have relativeWeight : relative.term.contextWeight ≤ (Expr.hcomp cap rows).contextWeight := by
      rw [← oldWeight]
      exact Nat.add_le_add_right (Nat.add_le_add movedCap.weight movedRows.weight) 1
    cases head : relative.selectHead with
    | some chosen =>
      have upperSmall : chosen.upper.contextWeight < (Expr.hcomp cap rows).contextWeight :=
        Nat.lt_of_lt_of_le (selectedWeight chosen) relativeWeight
      let finish := normalizeNestedStrict chart chosen.upper chosen.typed
      exact ⟨finish.term, finish.typed, entered.trans ((edits.strict_full anchoredTyped chosen).trans finish.sound),
        finish.normal, Nat.le_trans finish.weight (Nat.le_of_lt upperSmall)⟩
    | none =>
      if agrees : checkSystemTyped relative.term = true then
        let finish := readbackStrict chart relative.term agrees
        exact ⟨finish.term, finish.typed, entered.trans ((edits.strict anchoredTyped agrees).trans finish.sound),
          finish.normal, Nat.le_trans finish.weight relativeWeight⟩
      else
        let finish := readbackStrict chart initial.term anchoredTyped
        exact ⟨finish.term, finish.typed, entered.trans finish.sound, finish.normal, oldWeight ▸ finish.weight⟩
termination_by source.contextWeight
decreasing_by
  all_goals assumption

/-- A different cube substitution may expose another branch. The strict
    readbacks on the two routes still compare in the source contextual equation. -/
theorem normalizeNestedStrict_reindex {source : Profile d} {term : Expr d} (typed : SystemTyped term)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    ContextualEquation target ((normalizeNestedStrict source term typed).term.reindex sub)
      (normalizeNestedStrict target (term.reindex sub) (systemTyped_reindex term typed sub)).term :=
  (((normalizeNestedStrict source term typed).sound).reindex sub forced).symm.trans
    (normalizeNestedStrict target (term.reindex sub) (systemTyped_reindex term typed sub)).sound

namespace RelativeHeadExamples

private def box (cap : Expr d) (guard : Profile d) (side : Expr (d+1)) : Expr d :=
  .hcomp cap (.cons guard side .empty)

private def unitBox (guard : Profile d) : Expr d := box (.atom .base) guard (.atom .base)

private def focus : Profile 1 := [(0, false)]
private def outside : Profile 2 := liftProfile focus
private def seam : Profile 2 := outside ++ [(0, false)]

private def outerLine : Expr 2 := box (unitBox seam) seam (unitBox (liftProfile seam))

private def activeSource : Expr 1 := box (box (unitBox []) focus (unitBox outside)) focus outerLine

private theorem activeTyped : SystemTyped activeSource := by unfold SystemTyped; decide +kernel

private def activeFrame : RelativeFrame focus :=
  RelativeFrame.ofStrict focus activeTyped (by
    intro row member
    change row ∈ [(focus, outerLine)] at member
    obtain rfl := List.mem_singleton.mp member
    exact fun _ present => present)

private def result : Expr 1 := .hcomp (.hcomp (.atom .base) .empty) .empty

private def wrappedSource : Expr 1 := .hcomp activeSource .empty
private def wrappedResult : Expr 1 := .hcomp result .empty

private theorem wrappedTyped : SystemTyped wrappedSource :=
  (systemTyped_hcomp_iff _ _).mpr
    ⟨⟨activeTyped, fun _ member => nomatch member⟩, fun _ member => nomatch member⟩

/-- The altered active relative frame fails the old structural check,
    yet full-side computation yields a strict certified output. -/
theorem active_relative_computation :
    ∃ (chart : Profile 1) (frame : RelativeFrame chart) (result : Expr 1),
      SystemTyped frame.term ∧ ¬SystemTyped frame.normalizeFields.term ∧
      frame.normalizeSelectedHead = some result ∧
      SystemTyped result ∧ ContextualEquation chart frame.term result := by
  have selection : activeFrame.normalizeSelectedHead = some result := by decide +kernel
  have rejects : ¬ SystemTyped activeFrame.normalizeFields.term := by unfold SystemTyped; decide +kernel
  have sound := RelativeFrame.normalizeSelectedHead_sound (frame := activeFrame) activeTyped selection
  exact ⟨focus, activeFrame, result, activeTyped, rejects, selection, sound.1, sound.2.1⟩

theorem recursive_readback_realizes_example :
    (normalizeNestedStrict focus wrappedSource wrappedTyped).term = wrappedResult :=
  by decide +kernel

#guard !(checkSystemTyped activeFrame.normalizeFields.term)
#guard activeFrame.normalizeSelectedHead == some result
#guard (normalizeNestedStrict focus wrappedSource wrappedTyped).term == wrappedResult

end RelativeHeadExamples

end NatCubical.DependentVectors.RecursiveCircle
