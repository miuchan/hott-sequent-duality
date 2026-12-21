import CubicalRecursiveCircleVertexJoins

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile liftProfile pullCube)

private theorem profilePull_identity (profile : Profile d) : pullCube CubeSub.identity profile = [profile] := by
  unfold pullCube
  rw [Dimension.subst_identity]
  induction profile with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨name, side⟩
    simp [BoundSides.profileDimension, Dimension.clauses, ih]

theorem ContextualEquation.refineChart {source target : Profile d} {left right : Expr d}
    (eq : ContextualEquation source left right) (covered : Covers target source) :
    ContextualEquation target left right := by
  have present : source ∈ pullCube CubeSub.identity source := by rw [profilePull_identity]; exact List.mem_cons_self
  simpa only [Expr.reindex_identity] using eq.reindex CubeSub.identity ⟨source, present, covered⟩

private theorem coverBoth {scope first next : Profile d}
    (a : Covers scope first) (b : Covers scope next) : Covers scope (first ++ next) := by
  intro literal member
  rcases List.mem_append.mp member with inFirst | inNext
  · exact a literal inFirst
  · exact b literal inNext

private theorem ContextualEquation.fromStructural {chart : Profile d} {left right : Expr d}
    (first : SystemTyped left) (next : SystemTyped right) (same : SystemEq chart left right) :
    ContextualEquation chart left right :=
  .root (.extensional first next same)

theorem ContextualRowsEquation.oldLine {chart : Profile d} {left right : Rows d}
    (eq : ContextualRowsEquation chart left right) (row : Profile d × Expr (d+1))
    (member : row ∈ right.entries) :
    ∃ old, (row.1, old) ∈ left.entries ∧ ContextualEquation (liftProfile (chart ++ row.1)) old row.2 :=
  match eq with
  | .empty => nomatch member
  | .cons face line tail => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | other
    · exact ⟨_, List.mem_cons_self, line⟩
    · obtain ⟨old, inside, change⟩ := tail.oldLine row other
      exact ⟨old, List.mem_cons_of_mem _ inside, change⟩
termination_by structural eq

theorem ContextualRowsEquation.symm {chart : Profile d} {left right : Rows d}
    (eq : ContextualRowsEquation chart left right) : ContextualRowsEquation chart right left :=
  match eq with
  | .empty => .empty
  | .cons face same tail => .cons face same.symm tail.symm
termination_by structural eq

theorem ContextualRowsEquation.trans {chart : Profile d} {left middle right : Rows d}
    (first : ContextualRowsEquation chart left middle) (next : ContextualRowsEquation chart middle right) :
    ContextualRowsEquation chart left right :=
  match first, next with
  | .empty, .empty => .empty
  | .cons face eq tail, .cons _ other continuation => .cons face (eq.trans other) (tail.trans continuation)
termination_by structural first

/-- A composition frame with ordinary checked cap and open line terms.
    Its lower and coincidence equations can use the whole typed
    contextual congruence. Each guard contains the ambient assumptions. -/
structure RelativeFrame (chart : Profile d) where
  cap : Expr d
  rows : Rows d
  capTyped : SystemTyped cap
  lineTyped : ∀ row ∈ rows.entries, SystemTyped row.2
  anchored : ∀ row ∈ rows.entries, Covers row.1 chart
  lower : ∀ row ∈ rows.entries, ContextualEquation row.1 cap (row.2.endpoint false)
  overlap : ∀ first ∈ rows.entries, ∀ next ∈ rows.entries,
    ContextualEquation (liftProfile (first.1 ++ next.1)) first.2 next.2

def RelativeFrame.term {chart : Profile d} (frame : RelativeFrame chart) : Expr d :=
  .hcomp frame.cap frame.rows

def RelativeFrame.ofStrict (chart : Profile d) {cap : Expr d} {rows : Rows d}
    (typed : SystemTyped (.hcomp cap rows)) (anchored : ∀ row ∈ rows.entries, Covers row.1 chart) :
    RelativeFrame chart :=
  let evidence := (systemTyped_hcomp_iff cap rows).mp typed
  { cap := cap
    rows := rows
    capTyped := evidence.1.1
    lineTyped := fun row member => (evidence.1.2 row member).1.1
    anchored := anchored
    lower := fun row member =>
      let side := evidence.1.2 row member
      .fromStructural evidence.1.1 side.1.2.1 side.2
    overlap := fun l inL r inR =>
      .fromStructural (evidence.1.2 l inL).1.1 (evidence.1.2 r inR).1.1
        (evidence.2 l inL r inR) }

private theorem RelativeFrame.lineChange {chart : Profile d} (before : RelativeFrame chart) {rows : Rows d}
    (edits : ContextualRowsEquation chart before.rows rows) (row : Profile d × Expr (d+1)) (member : row ∈ rows.entries) :
    ∃ old, (row.1, old) ∈ before.rows.entries ∧ Covers row.1 chart ∧
      ContextualEquation (liftProfile row.1) old row.2 := by
  obtain ⟨old, inOld, comparison⟩ := edits.oldLine row member
  have ambient := before.anchored (row.1, old) inOld
  exact ⟨old, inOld, ambient, comparison.refineChart (coverBoth ambient (fun _ h => h)).lift⟩

private theorem closeAtOwnGuard (chart : Profile d) {left right : Expr (d+1)}
    (eq : ContextualEquation (liftProfile chart) left right) :
    ContextualEquation chart (left.endpoint false) (right.endpoint false) := by
  have present : chart ∈ pullCube (CubeSub.close false) (liftProfile chart) := by
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    exact List.mem_cons_self
  exact eq.reindex (CubeSub.close false) ⟨chart, present, fun _ member => member⟩

/-- Any simultaneous typed contextual cap and line updates are valid
    in the same relative frame. The lower equations are transported by
    the actual closing substitution, and overlaps by chart refinement. -/
def RelativeFrame.replace {chart : Profile d} (before : RelativeFrame chart) {cap : Expr d} {rows : Rows d}
    (capEq : ContextualEquation chart before.cap cap)
    (rowsEq : ContextualRowsEquation chart before.rows rows) : RelativeFrame chart where
  cap := cap
  rows := rows
  capTyped := capEq.typed.2
  lineTyped row member := by
    obtain ⟨_, _, _, lineEq⟩ := before.lineChange rowsEq row member
    exact lineEq.typed.2
  anchored row member := by
    obtain ⟨_, _, covers, _⟩ := before.lineChange rowsEq row member
    exact covers
  lower row member := by
    obtain ⟨old, inOld, covered, eq⟩ := before.lineChange rowsEq row member
    exact (capEq.refineChart covered).symm.trans
      ((before.lower (row.1, old) inOld).trans (closeAtOwnGuard _ eq))
  overlap first inFirst next inNext := by
    obtain ⟨oldLeft, leftMember, _, beforeLeft⟩ := before.lineChange rowsEq first inFirst
    obtain ⟨oldRight, rightMember, _, beforeRight⟩ := before.lineChange rowsEq next inNext
    have left := beforeLeft.refineChart (BoundSides.covers_append_left first.1 next.1).lift
    have right := beforeRight.refineChart (BoundSides.covers_append_right first.1 next.1).lift
    exact left.symm.trans ((before.overlap (first.1, oldLeft) leftMember (next.1, oldRight) rightMember).trans right)

def RelativeFrameEq {chart : Profile d} (left right : RelativeFrame chart) : Prop :=
  ContextualEquation chart left.cap right.cap ∧ ContextualRowsEquation chart left.rows right.rows

theorem RelativeFrameEq.symm {chart : Profile d} {left right : RelativeFrame chart}
    (eq : RelativeFrameEq left right) : RelativeFrameEq right left :=
  ⟨eq.1.symm, eq.2.symm⟩

theorem RelativeFrameEq.trans {chart : Profile d} {left middle right : RelativeFrame chart}
    (first : RelativeFrameEq left middle) (next : RelativeFrameEq middle right) : RelativeFrameEq left right :=
  ⟨first.1.trans next.1, first.2.trans next.2⟩

/-- When both ends still satisfy the old structural boundary check,
    the comparison is an equation of the original strict calculus. -/
theorem RelativeFrameEq.strict {chart : Profile d} {left right : RelativeFrame chart}
    (eq : RelativeFrameEq left right) (leftTyped : SystemTyped left.term) (rightTyped : SystemTyped right.term) :
    ContextualEquation chart left.term right.term :=
  .hcomp leftTyped rightTyped eq.1 eq.2

def Rows.normalizeFrameLines (chart : Profile d) : Rows d → Rows d
  | .empty => .empty
  | .cons face line tail =>
    .cons face (reanchoredNormalForm (liftProfile (chart ++ face)) line) (tail.normalizeFrameLines chart)

theorem Rows.normalizeFrameLines_eq (chart : Profile d) (rows : Rows d)
    (typed : ∀ row ∈ rows.entries, SystemTyped row.2) :
    ContextualRowsEquation chart rows (rows.normalizeFrameLines chart) :=
  match rows with
  | .empty => .empty
  | .cons face line tail =>
    .cons face (reanchoredPath_equation (reanchoredNormalForm_spec (liftProfile (chart ++ face)) line).1
      (typed (face,line) List.mem_cons_self)) (tail.normalizeFrameLines_eq chart
        (fun row member => typed row (List.mem_cons_of_mem _ member)))
termination_by structural rows

/-- Normalize the cap and all actual open lines. The output remains
    a relative frame even if the old strict checker rejects its term. -/
def RelativeFrame.normalizeFields {chart : Profile d} (frame : RelativeFrame chart) : RelativeFrame chart :=
  frame.replace (reanchoredPath_equation (reanchoredNormalForm_spec chart frame.cap).1 frame.capTyped)
    (frame.rows.normalizeFrameLines_eq chart frame.lineTyped)

theorem RelativeFrame.normalizeFields_eq {chart : Profile d} (frame : RelativeFrame chart) :
    RelativeFrameEq frame frame.normalizeFields :=
  ⟨reanchoredPath_equation (reanchoredNormalForm_spec chart frame.cap).1 frame.capTyped,
    frame.rows.normalizeFrameLines_eq chart frame.lineTyped⟩

private theorem ContextualRowsEquation.refl {chart : Profile d} (rows : Rows d)
    (typed : ∀ row ∈ rows.entries, SystemTyped row.2) : ContextualRowsEquation chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail =>
    let type := typed (face, line) List.mem_cons_self
    .cons face (.fromStructural type type (systemEq_refl _ _ type))
      (.refl tail (fun row member => typed row (List.mem_cons_of_mem _ member)))
termination_by structural rows

private theorem RelativeFrame.sameTerm {chart : Profile d} {first next : RelativeFrame chart}
    (eq : first.term = next.term) : RelativeFrameEq first next := by
  obtain ⟨caps, rows⟩ := Expr.hcomp.inj eq
  exact ⟨caps ▸ .fromStructural first.capTyped first.capTyped (systemEq_refl _ _ first.capTyped),
    rows ▸ ContextualRowsEquation.refl first.rows first.lineTyped⟩

def checkNormalizedFrames {chart : Profile d} (left right : RelativeFrame chart) : Bool :=
  decide (left.normalizeFields.term = right.normalizeFields.term)

theorem checkNormalizedFrames_sound {chart : Profile d} {left right : RelativeFrame chart}
    (equal : checkNormalizedFrames left right = true) : RelativeFrameEq left right := by
  have same : RelativeFrameEq left.normalizeFields right.normalizeFields :=
    RelativeFrame.sameTerm (of_decide_eq_true equal)
  exact left.normalizeFields_eq.trans (same.trans right.normalizeFields_eq.symm)

theorem checkNormalizedFrames_strict {chart : Profile d} {left right : RelativeFrame chart}
    (leftTyped : SystemTyped left.term) (rightTyped : SystemTyped right.term)
    (equal : checkNormalizedFrames left right = true) :
    ContextualEquation chart left.term right.term :=
  (checkNormalizedFrames_sound equal).strict leftTyped rightTyped

private def Rows.prefixGuards (added : Profile d) : Rows d → Rows d
  | .empty => .empty
  | .cons face line rest => .cons (added ++ face) line (rest.prefixGuards added)

private theorem Rows.prefixGuards_entries (rows : Rows d) (added : Profile d) :
    (rows.prefixGuards added).entries = rows.entries.map (fun row => (added ++ row.1, row.2)) :=
  match rows with
  | .empty => rfl
  | .cons face line rest =>
    by simp only [Rows.prefixGuards, Rows.entries, List.map_cons, rest.prefixGuards_entries]
termination_by structural rows

private theorem reindexedPrefixedOrigin {rows : Rows d} {sub : CubeSub d e} {target : Profile e}
    {row : Profile e × Expr (e+1)}
    (member : row ∈ ((rows.reindex sub).prefixGuards target).entries) :
    ∃ old ∈ rows.entries, ∃ pulled ∈ pullCube sub old.1,
      (target ++ pulled, old.2.reindex sub.lift) = row := by
  rw [Rows.prefixGuards_entries, Rows.reindexed_entries, List.mem_map] at member
  obtain ⟨origin, originMember, shape⟩ := member
  obtain ⟨old, belongs, generated⟩ := List.mem_flatMap.mp originMember
  obtain ⟨pulled, visible, rfl⟩ := List.mem_map.mp generated
  exact ⟨old, belongs, pulled, visible, shape⟩

private theorem ContextualRowsEquation.prefixGuards {chart : Profile d} {left right : Rows d}
    (same : ContextualRowsEquation chart left right) (added : Profile d) :
    ContextualRowsEquation chart (left.prefixGuards added) (right.prefixGuards added) :=
  match same with
  | .empty => .empty
  | .cons face line tail =>
    .cons (added ++ face)
      (line.refineChart (BoundSides.Covers.append (show Covers chart chart from fun _ h => h)
        (BoundSides.covers_append_right added face)).lift)
      (tail.prefixGuards added)
termination_by structural same

/-- Pull back the actual cap and whole lines and make the new ambient
    chart explicit in every pulled guard. The boundary equations
    remain contextual equations on their written guards. -/
def RelativeFrame.reindex {source : Profile d} (frame : RelativeFrame source) (sub : CubeSub d e)
    (target : Profile e) : RelativeFrame target where
  cap := frame.cap.reindex sub
  rows := (frame.rows.reindex sub).prefixGuards target
  capTyped := systemTyped_reindex _ frame.capTyped sub
  lineTyped row member := by
    obtain ⟨old, inOld, pulled, hit, rfl⟩ := reindexedPrefixedOrigin member
    exact systemTyped_reindex _ (frame.lineTyped old inOld) sub.lift
  anchored row member := by
    obtain ⟨old, inOld, pulled, hit, rfl⟩ := reindexedPrefixedOrigin member
    exact BoundSides.covers_append_left target pulled
  lower row member := by
    obtain ⟨old, inOld, pulled, hit, rfl⟩ := reindexedPrefixedOrigin member
    change ContextualEquation (target ++ pulled) (frame.cap.reindex sub)
      ((old.2.reindex sub.lift).endpoint false)
    rw [Expr.endpoint_reindex]
    exact (frame.lower old inOld).reindex sub ⟨pulled, hit, BoundSides.covers_append_right target pulled⟩
  overlap left leftMember right rightMember := by
    obtain ⟨oldLeft, inOldLeft, pulledLeft, hitLeft, rfl⟩ := reindexedPrefixedOrigin leftMember
    obtain ⟨oldRight, inOldRight, pulledRight, hitRight, rfl⟩ := reindexedPrefixedOrigin rightMember
    exact (frame.overlap oldLeft inOldLeft oldRight inOldRight).reindex sub.lift
      ⟨liftProfile (pulledLeft ++ pulledRight), BoundSides.pullCube_overlap sub hitLeft hitRight,
        ((BoundSides.covers_append_right target pulledLeft).append
          (BoundSides.covers_append_right target pulledRight)).lift⟩

theorem RelativeFrameEq.reindex {source : Profile d} {left right : RelativeFrame source}
    (same : RelativeFrameEq left right) (sub : CubeSub d e) {target : Profile e}
    (forced : SimpleFunctions.ChartImage sub source target) :
    RelativeFrameEq (left.reindex sub target) (right.reindex sub target) :=
  ⟨same.1.reindex sub forced, (same.2.reindex sub forced).prefixGuards target⟩

theorem RelativeFrame.replace_reindex {source : Profile d} (frame : RelativeFrame source)
    {cap : Expr d} {rows : Rows d} (capEq : ContextualEquation source frame.cap cap)
    (rowsEq : ContextualRowsEquation source frame.rows rows) (sub : CubeSub d e) {target : Profile e}
    (forced : SimpleFunctions.ChartImage sub source target) :
    ((frame.replace capEq rowsEq).reindex sub target).term =
      ((frame.reindex sub target).replace (capEq.reindex sub forced)
        ((rowsEq.reindex sub forced).prefixGuards target)).term :=
  rfl

namespace RelativeFrameExamples

private def box (cap : Expr d) (guard : Profile d) (side : Expr (d+1)) : Expr d :=
  .hcomp cap (.cons guard side .empty)

private def unitBox (guard : Profile d) : Expr d :=
  box (.atom .base) guard (.atom .base)

private def wall : Profile 1 := [(0, false)]
private def outside : Profile 2 := liftProfile wall
private def seam : Profile 2 := outside ++ [(0, false)]
private def frozenLine : Expr 2 :=
  box (unitBox seam) seam (unitBox (liftProfile seam))

private def leftTerm : Expr 1 :=
  box (box (unitBox []) wall (unitBox outside)) wall frozenLine

private def rightTerm : Expr 1 :=
  box (box (unitBox wall) [] (unitBox outside)) wall frozenLine

private def sharedTerm : Expr 1 := box (unitBox wall) wall frozenLine

private theorem leftTyped : SystemTyped leftTerm := by unfold SystemTyped; decide +kernel
private theorem rightTyped : SystemTyped rightTerm := by unfold SystemTyped; decide +kernel

private def leftFrame : RelativeFrame ([] : Profile 1) :=
  RelativeFrame.ofStrict [] leftTyped (fun _ _ => BoundSides.covers_empty _)

private def rightFrame : RelativeFrame ([] : Profile 1) :=
  RelativeFrame.ofStrict [] rightTyped (fun _ _ => BoundSides.covers_empty _)

/-- The two outcomes of the dormant singleton peak normalize to the same
    relative frame. Its lower comparison is contextual, so the old
    structural type checker cannot accept its raw tree. -/
theorem restores_peak_by_contextual_frames :
    ∃ (left right : RelativeFrame ([] : Profile 1)),
      SystemTyped left.term ∧ SystemTyped right.term ∧
      left.normalizeFields.term = right.normalizeFields.term ∧
      ¬ SystemTyped left.normalizeFields.term ∧ ContextualEquation [] left.term right.term := by
  have accepts : checkNormalizedFrames leftFrame rightFrame = true := by decide +kernel
  have leftNormal : leftFrame.normalizeFields.term = sharedTerm := by decide +kernel
  have rightNormal : rightFrame.normalizeFields.term = sharedTerm := by decide +kernel
  refine ⟨leftFrame, rightFrame, leftTyped, rightTyped, leftNormal.trans rightNormal.symm, ?_,
    checkNormalizedFrames_strict leftTyped rightTyped accepts⟩
  rw [leftNormal]
  unfold SystemTyped
  decide +kernel

#guard (reanchoredCandidates [] leftTerm).isEmpty
#guard (reanchoredCandidates [] rightTerm).isEmpty
#guard checkNormalizedFrames leftFrame rightFrame
#guard leftFrame.normalizeFields.term == sharedTerm
#guard !(checkSystemTyped sharedTerm)

end RelativeFrameExamples

end NatCubical.DependentVectors.RecursiveCircle
