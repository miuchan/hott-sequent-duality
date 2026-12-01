import CubicalRecursiveCircleSynchronousReduction

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile pullCube)
open SimpleFunctions (ChartImage ReductionPath)

mutual
  /-- The constructor congruence compares actual changed fields rather
      than asking for a root equation between the whole boxes. -/
  inductive ContextualEquation : {d : Nat} → Profile d → Expr d → Expr d → Prop
    | root {chart : Profile d} : SystemEquation chart left right → ContextualEquation chart left right
    | hcomp {chart : Profile d} {leftCap rightCap : Expr d} {leftRows rightRows : Rows d} :
        SystemTyped (.hcomp leftCap leftRows) → SystemTyped (.hcomp rightCap rightRows) →
          ContextualEquation chart leftCap rightCap → ContextualRowsEquation chart leftRows rightRows →
          ContextualEquation chart (.hcomp leftCap leftRows) (.hcomp rightCap rightRows)
    | symm : ContextualEquation chart left right → ContextualEquation chart right left
    | trans : ContextualEquation chart first middle → ContextualEquation chart middle last →
        ContextualEquation chart first last
  inductive ContextualRowsEquation : {d : Nat} → Profile d → Rows d → Rows d → Prop
    | empty {chart : Profile d} : ContextualRowsEquation chart .empty .empty
    | cons {chart : Profile d} (face : Profile d) :
        ContextualEquation (liftProfile (chart ++ face)) leftLine rightLine →
          ContextualRowsEquation chart leftTail rightTail →
          ContextualRowsEquation chart (.cons face leftLine leftTail) (.cons face rightLine rightTail)
end

private def LinesTyped (rows : Rows d) : Prop := ∀ row ∈ rows.entries, SystemTyped row.2

private theorem LinesTyped.head {face : Profile d} {line : Expr (d+1)} {tail : Rows d}
    (all : LinesTyped (.cons face line tail)) : SystemTyped line :=
  all (face, line) List.mem_cons_self

private theorem LinesTyped.tail {face : Profile d} {line : Expr (d+1)} {tail : Rows d}
    (all : LinesTyped (.cons face line tail)) : LinesTyped tail :=
  fun row member => all row (List.mem_cons_of_mem _ member)

private theorem typed_fields {cap : Expr d} {rows : Rows d} (typed : SystemTyped (.hcomp cap rows)) :
    SystemTyped cap ∧ LinesTyped rows :=
  let fields := (systemTyped_hcomp_iff cap rows).mp typed
  ⟨fields.1.1, fun row member => (fields.1.2 row member).1.1⟩

private theorem contextualRefl (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    ContextualEquation chart term term :=
  .root (.extensional typed typed (systemEq_refl chart term typed))

private theorem rowsRefl (chart : Profile d) (rows : Rows d) (typed : LinesTyped rows) :
    ContextualRowsEquation chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail =>
    .cons face (contextualRefl (liftProfile (chart ++ face)) line typed.head)
      (rowsRefl chart tail typed.tail)
termination_by structural rows

mutual
  theorem RawContextStep.contextualEquation {chart : Profile d} {left right : Expr d}
      (move : RawContextStep chart left right) :
      SystemTyped left → SystemTyped right → ContextualEquation chart left right :=
    match move with
    | .atomic changed => fun _ _ => .root (HeadStep.atomic changed).toEquation
    | .full member active => fun typed _ => .root (.full typed member active)
    | .cap move => fun before after =>
      let first := typed_fields before
      let next := typed_fields after
      .hcomp before after (move.contextualEquation first.1 next.1) (rowsRefl chart _ first.2)
    | .rows move => fun before after =>
      let first := typed_fields before
      let next := typed_fields after
      .hcomp before after (contextualRefl chart _ first.1) (move.contextualEquation first.2 next.2)
  termination_by structural move

  private theorem RawRowStep.contextualEquation {chart : Profile d} {left right : Rows d}
      (move : RawRowStep chart left right) :
      LinesTyped left → LinesTyped right → ContextualRowsEquation chart left right :=
    match move with
    | .line face step => fun before after =>
      .cons face (step.contextualEquation before.head after.head) (rowsRefl chart _ before.tail)
    | .tail face step => fun before after =>
      .cons face (contextualRefl (liftProfile (chart ++ face)) _ before.head) (step.contextualEquation before.tail after.tail)
  termination_by structural move
end

mutual
  theorem RawSync.contextualEquation {chart : Profile d} {left right : Expr d} (move : RawSync chart left right) :
      SystemTyped left → SystemTyped right → ContextualEquation chart left right :=
    match move with
    | .keep term => fun typed _ => contextualRefl chart term typed
    | .contract step => step.contextualEquation
    | .hcomp cap rows => fun before after =>
      let first := typed_fields before
      let next := typed_fields after
      .hcomp before after (cap.contextualEquation first.1 next.1) (rows.contextualEquation first.2 next.2)
  termination_by structural move

  private theorem RawRowsSync.contextualEquation {chart : Profile d} {left right : Rows d}
      (move : RawRowsSync chart left right) :
      LinesTyped left → LinesTyped right → ContextualRowsEquation chart left right :=
    match move with
    | .empty => fun _ _ => .empty
    | .cons face current rest => fun before after =>
      .cons face (current.contextualEquation before.head after.head) (rest.contextualEquation before.tail after.tail)
  termination_by structural move
end

inductive EditMode where
  | single
  | synchronous

def RawEdit (mode : EditMode) (chart : Profile d) (left right : Expr d) : Prop :=
  match mode with
  | .single => RawContextStep chart left right
  | .synchronous => RawSync chart left right ∧ left ≠ right

/-- The admissibility test checks the types of the source and changed
    tree. The contextual equation is then derived from the edited fields. -/
def TypedEdit (mode : EditMode) (chart : Profile d) (left right : Expr d) : Prop :=
  RawEdit mode chart left right ∧ SystemTyped left ∧ SystemTyped right

theorem TypedEdit.equation {mode : EditMode} {chart : Profile d} {left right : Expr d}
    (step : TypedEdit mode chart left right) : ContextualEquation chart left right := by
  cases mode with
  | single => exact (show RawContextStep chart left right from step.1).contextualEquation step.2.1 step.2.2
  | synchronous => exact (show RawSync chart left right ∧ left ≠ right from step.1).1.contextualEquation step.2.1 step.2.2

theorem TypedEdit.decreases {mode : EditMode} {chart : Profile d} {left right : Expr d}
    (step : TypedEdit mode chart left right) : right.contextWeight < left.contextWeight := by
  cases mode with
  | single => exact (show RawContextStep chart left right from step.1).decreases
  | synchronous =>
    have moved : RawSync chart left right ∧ left ≠ right := step.1
    exact moved.1.unchanged_or_decreases.resolve_left moved.2

theorem typedEdit_wellFounded (mode : EditMode) (chart : Profile d) :
    WellFounded (fun next current : Expr d => TypedEdit mode chart current next) :=
  Subrelation.wf (fun step => step.decreases) (measure Expr.contextWeight).wf

private def rawEditCandidates (mode : EditMode) (chart : Profile d) (term : Expr d) : List (Expr d) :=
  match mode with
  | .single => rawContextCandidates chart term
  | .synchronous => (rawSynchronousCandidates chart term).filter (fun next => decide (term ≠ next))

private theorem mem_rawEditCandidates_iff (mode : EditMode) (chart : Profile d) (left right : Expr d) :
    right ∈ rawEditCandidates mode chart left ↔ RawEdit mode chart left right := by
  cases mode with
  | single => exact mem_rawContextCandidates_iff _ _ _
  | synchronous =>
    simp only [rawEditCandidates, List.mem_filter, mem_rawSynchronousCandidates_iff, decide_eq_true_eq, RawEdit]

def typedEditCandidates (mode : EditMode) (chart : Profile d) (term : Expr d) : List (Expr d) :=
  if checkSystemTyped term then (rawEditCandidates mode chart term).filter checkSystemTyped else []

theorem mem_typedEditCandidates_iff (mode : EditMode) (chart : Profile d) (left right : Expr d) :
    right ∈ typedEditCandidates mode chart left ↔ TypedEdit mode chart left right := by
  cases checked : checkSystemTyped left with
  | false => simp [typedEditCandidates, checked, TypedEdit, SystemTyped]
  | true =>
    simp only [typedEditCandidates, checked, ite_true, List.mem_filter, mem_rawEditCandidates_iff, TypedEdit, SystemTyped, true_and]

abbrev TypedEditPath (mode : EditMode) (chart : Profile d) := ReductionPath (TypedEdit mode chart)

def TypedEditNormal (mode : EditMode) (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ TypedEdit mode chart term next

def nextTypedEdit (mode : EditMode) (chart : Profile d) (term : Expr d) :
    Option { next : Expr d // TypedEdit mode chart term next } :=
  match found : typedEditCandidates mode chart term with
  | [] => none
  | next :: _ =>
    some ⟨next, (mem_typedEditCandidates_iff mode chart term next).mp (found.symm ▸ List.mem_cons_self)⟩

theorem nextTypedEdit_none_iff (mode : EditMode) (chart : Profile d) (term : Expr d) :
    nextTypedEdit mode chart term = none ↔ TypedEditNormal mode chart term := by
  unfold nextTypedEdit
  split
  · rename_i absent
    constructor
    · intro _ next move
      have found := (mem_typedEditCandidates_iff mode chart term next).mpr move
      rw [absent] at found
      exact nomatch found
    · intro _
      rfl
  · rename_i next rest found
    constructor
    · intro impossible
      cases impossible
    · intro normal
      exact (normal next ((mem_typedEditCandidates_iff mode chart term next).mp
        (found.symm ▸ List.mem_cons_self))).elim

structure TypedEditNormalization (mode : EditMode) (chart : Profile d) (term : Expr d) where
  result : Expr d
  reached : TypedEditPath mode chart term result
  typed : SystemTyped result
  normal : TypedEditNormal mode chart result

def normalizeTypedEdit (mode : EditMode) (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    TypedEditNormalization mode chart term :=
  match selected : nextTypedEdit mode chart term with
  | none => ⟨term, .refl term, typed, (nextTypedEdit_none_iff mode chart term).mp selected⟩
  | some move =>
    let rest := normalizeTypedEdit mode chart move.val move.property.2.2
    ⟨rest.result, .more move.property rest.reached, rest.typed, rest.normal⟩
termination_by term.contextWeight
decreasing_by exact move.property.decreases

theorem typedEditPath_equation {mode : EditMode} {chart : Profile d} {left right : Expr d}
    (path : TypedEditPath mode chart left right) : SystemTyped left → ContextualEquation chart left right := by
  induction path with
  | refl term =>
    intro typed
    exact contextualRefl chart term typed
  | more move _ ih =>
    intro _
    exact move.equation.trans (ih move.2.2)

private theorem ContextualRowsEquation.withFaces {chart : Profile d} {left right : Expr (d+1)}
    {leftTail rightTail : Rows d} (faces : List (Profile d))
    (lines : ∀ face ∈ faces, ContextualEquation (liftProfile (chart ++ face)) left right)
    (tail : ContextualRowsEquation chart leftTail rightTail) :
    ContextualRowsEquation chart (Rows.withFaces left leftTail faces) (Rows.withFaces right rightTail faces) := by
  induction faces with
  | nil => exact tail
  | cons face rest ih =>
    exact .cons face (lines face List.mem_cons_self)
      (ih (fun other member => lines other (List.mem_cons_of_mem _ member)))

mutual
  theorem ContextualEquation.reindex {source : Profile d} {left right : Expr d}
      (same : ContextualEquation source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) :
      ContextualEquation target (left.reindex sub) (right.reindex sub) :=
    match same with
    | .root eq => .root (eq.reindex sub forced)
    | .hcomp before after cap rows =>
      .hcomp (systemTyped_reindex _ before sub) (systemTyped_reindex _ after sub)
        (cap.reindex sub forced) (rows.reindex sub forced)
    | .symm same => (same.reindex sub forced).symm
    | .trans first next => (first.reindex sub forced).trans (next.reindex sub forced)
  termination_by structural same

  theorem ContextualRowsEquation.reindex {source : Profile d} {left right : Rows d}
      (same : ContextualRowsEquation source left right) (sub : CubeSub d e) {target : Profile e}
      (forced : ChartImage sub source target) :
      ContextualRowsEquation target (left.reindex sub) (right.reindex sub) :=
    match same with
    | .empty => .empty
    | .cons face line tail =>
      ContextualRowsEquation.withFaces (pullCube sub face)
        (fun _face hit => line.reindex sub.lift (BoundSides.pullCube_lift_coverage sub
          (BoundSides.pullCube_append_coverage sub forced hit))) (tail.reindex sub forced)
  termination_by structural same
end

/-- Pulling a single local edit may duplicate its row. The target
    therefore permits simultaneous updates and stutters on erased rows. -/
theorem TypedEdit.reindex {mode : EditMode} {source : Profile d} {left right : Expr d}
    (move : TypedEdit mode source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    left.reindex sub = right.reindex sub ∨ TypedEdit .synchronous target (left.reindex sub) (right.reindex sub) := by
  by_cases equal : left.reindex sub = right.reindex sub
  · exact .inl equal
  · have raw : RawSync target (left.reindex sub) (right.reindex sub) := by
      cases mode with
      | single => exact (show RawContextStep source left right from move.1).reindex_sync sub forced
      | synchronous => exact (show RawSync source left right ∧ left ≠ right from move.1).1.reindex sub forced
    exact .inr ⟨⟨raw, equal⟩, systemTyped_reindex _ move.2.1 sub, systemTyped_reindex _ move.2.2 sub⟩

theorem typedEditPath_reindex {mode : EditMode} {source : Profile d} {left right : Expr d}
    (path : TypedEditPath mode source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    TypedEditPath .synchronous target (left.reindex sub) (right.reindex sub) :=
  path.lift (Expr.reindex sub) (fun move => by
    rcases move.reindex sub forced with equal | carried
    · rw [equal]
      exact .refl _
    · exact .single carried)

namespace Examples

private def point (d : Nat) : Expr d := .atom .base
private def activeBox (d : Nat) : Expr d := .hcomp (point d) (.cons [] (point (d+1)) .empty)

private theorem singletonTyped (face : Profile d) {cap : Expr d} {line : Expr (d+1)}
    (capTyped : SystemTyped cap) (lineTyped : SystemTyped line)
    (lowerTyped : SystemTyped (line.endpoint false)) (upperTyped : SystemTyped (line.endpoint true))
    (lower : SystemEq face cap (line.endpoint false)) :
    SystemTyped (.hcomp cap (.cons face line .empty)) := by
  apply (systemTyped_hcomp_iff _ _).mpr
  refine ⟨⟨capTyped, ?_⟩, ?_⟩
  · intro row member
    simp only [Rows.entries, List.mem_singleton] at member
    subst row
    exact ⟨⟨lineTyped, lowerTyped, upperTyped⟩, lower⟩
  · intro left inLeft right inRight
    simp only [Rows.entries, List.mem_singleton] at inLeft inRight
    subst left
    subst right
    exact systemEq_refl _ _ lineTyped

private theorem activeTyped (d : Nat) : SystemTyped (activeBox d) :=
  singletonTyped [] (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem emptyTyped {cap : Expr d} (typed : SystemTyped cap) : SystemTyped (.hcomp cap .empty) :=
  (systemTyped_hcomp_iff _ _).mpr ⟨⟨typed, fun _ impossible => nomatch impossible⟩, fun _ impossible => nomatch impossible⟩

private def chart : Profile 1 := [(0, false)]
private def off : Profile 1 := [(0, true)]
private def free : Expr 1 := .hcomp (activeBox 1) .empty
private def blocked : Expr 1 := .hcomp (activeBox 1) (.cons off (activeBox 2) .empty)
private def freeDone : Expr 1 := .hcomp (point 1) .empty
private def capOnly : Expr 1 := .hcomp (point 1) (.cons off (activeBox 2) .empty)
private def lineOnly : Expr 1 := .hcomp (activeBox 1) (.cons off (point 2) .empty)
private def parallelDone : Expr 1 := .hcomp (point 1) (.cons off (point 2) .empty)

private theorem freeTyped : SystemTyped free := emptyTyped (activeTyped 1)
private theorem freeDoneTyped : SystemTyped freeDone := emptyTyped (systemTyped_atom _)

private theorem blockedTyped : SystemTyped blocked :=
  singletonTyped off (activeTyped 1) (activeTyped 2) (activeTyped 1) (activeTyped 1)
    (systemEq_refl _ _ (activeTyped 1))

private theorem parallelDoneTyped : SystemTyped parallelDone :=
  singletonTyped off (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (.atom (.refl _))

private theorem offConsistent : CCHMGeometry.Consistent (BoundSides.signed off) :=
  (CCHMGeometry.consistentB_iff _).mp rfl

private theorem capOnly_untyped : ¬ SystemTyped capOnly := by
  intro typed
  have wrong := ((systemTyped_hcomp_iff _ _).mp typed).1.2 (off, activeBox 2) List.mem_cons_self |>.2
  change SystemEq off (.atom .base) (.hcomp (point 1) (.cons [] (point 2) .empty)) at wrong
  cases wrong with
  | empty impossible => exact impossible offConsistent

private theorem lineOnly_untyped : ¬ SystemTyped lineOnly := by
  intro typed
  have wrong := ((systemTyped_hcomp_iff _ _).mp typed).1.2 (off, point 2) List.mem_cons_self |>.2
  change SystemEq off (.hcomp (point 1) (.cons [] (point 2) .empty)) (.atom .base) at wrong
  cases wrong with
  | empty impossible => exact impossible offConsistent

private theorem irrelevantSide {chart face : Profile d} {cap : Expr d} {line : Expr (d+1)}
    (typed : SystemTyped cap) (disjoint : ¬ CCHMGeometry.Consistent (BoundSides.signed (chart ++ face))) :
    SystemEq chart (.hcomp cap .empty) (.hcomp cap (.cons face line .empty)) := by
  refine .hcomp (systemEq_refl chart cap typed) ⟨?_, ?_⟩ ?_
  · intro _ impossible
    exact nomatch impossible
  · intro row member valid
    simp only [Rows.entries, List.mem_singleton] at member
    subst row
    exact (disjoint valid).elim
  · intro _ impossible
    exact nomatch impossible

private theorem freeBlocked_eq : SystemEq chart free blocked :=
  irrelevantSide (activeTyped 1) (fun valid => by
    have accepted := (CCHMGeometry.consistentB_iff _).mpr valid
    change false = true at accepted
    cases accepted)

private def freeLine : Expr 2 := free.reindex CubeSub.weaken
private def blockedLine : Expr 2 := blocked.reindex CubeSub.weaken
private def source : Expr 1 :=
  .hcomp free (.cons chart freeLine (.cons chart blockedLine .empty))

private theorem freeLineTyped : SystemTyped freeLine := systemTyped_reindex free freeTyped CubeSub.weaken
private theorem blockedLineTyped : SystemTyped blockedLine := systemTyped_reindex blocked blockedTyped CubeSub.weaken

private theorem lines_eq : SystemEq (liftProfile (chart ++ chart)) freeLine blockedLine := by
  apply irrelevantSide (activeTyped 2)
  intro consistent
  have accepted := (CCHMGeometry.consistentB_iff _).mpr consistent
  change false = true at accepted
  cases accepted

private theorem sourceTyped : SystemTyped source := by
  apply (systemTyped_hcomp_iff _ _).mpr
  refine ⟨⟨freeTyped, ?_⟩, ?_⟩
  · intro row member
    simp only [Rows.entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨⟨freeLineTyped, freeTyped, freeTyped⟩, systemEq_refl chart free freeTyped⟩
    · exact ⟨⟨blockedLineTyped, blockedTyped, blockedTyped⟩, freeBlocked_eq⟩
  · intro left leftIn right rightIn
    simp only [Rows.entries, List.mem_cons, List.not_mem_nil, or_false] at leftIn rightIn
    rcases leftIn with rfl | rfl <;> rcases rightIn with rfl | rfl
    · exact systemEq_refl _ _ freeLineTyped
    · exact lines_eq
    · exact lines_eq.symm
    · exact systemEq_refl _ _ blockedLineTyped

private theorem rawActive (chart : Profile d) : RawContextStep chart (activeBox d) (point d) :=
  .full (wall := ([], point (d+1))) List.mem_cons_self (BoundSides.covers_empty chart)

private theorem interior : TypedEdit .single chart free freeDone :=
  ⟨.cap (rawActive chart), freeTyped, freeDoneTyped⟩

private theorem toFree : TypedEditPath .single chart source freeDone :=
  .more ⟨.full (wall := (chart, freeLine)) List.mem_cons_self (fun _ present => present), sourceTyped, freeTyped⟩
    (.single interior)

private theorem toBlocked : TypedEditPath .single chart source blocked :=
  .single ⟨.full (wall := (chart, blockedLine)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ present => present), sourceTyped, blockedTyped⟩

private theorem freeDoneNormal : TypedEditNormal .single chart freeDone := by
  intro next move
  have listed := (mem_rawContextCandidates_iff chart freeDone next).mpr move.1
  have noRaw : rawContextCandidates chart freeDone = [] := rfl
  rw [noRaw] at listed
  cases listed

private theorem blockedNormal : TypedEditNormal .single chart blocked := by
  intro next move
  have listed := (mem_rawContextCandidates_iff chart blocked next).mpr move.1
  have onlyRaw : rawContextCandidates chart blocked = [capOnly, lineOnly] := rfl
  rw [onlyRaw] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact capOnly_untyped move.2.2
  · exact lineOnly_untyped move.2.2

private theorem normalResultsDiffer : ¬SystemEq chart freeDone blocked := by
  intro same
  have valid : CCHMGeometry.Consistent (BoundSides.signed chart) := (CCHMGeometry.consistentB_iff _).mp rfl
  have compare : SystemEq chart (.hcomp (point 1) .empty) (.hcomp (activeBox 1) (.cons off (activeBox 2) .empty)) := same
  cases compare with
  | empty impossible => exact impossible valid
  | hcomp cap _ _ =>
    change SystemEq chart (.atom .base) (.hcomp (point 1) (.cons [] (point 2) .empty)) at cap
    cases cap with | empty impossible => exact impossible valid

/-- Type-preserving single edits cannot recover the previous confluence
    modulo SystemEq. The two normal forms are reached from one term. -/
theorem single_not_confluent_modulo :
    ∃ (chart : Profile 1) (source left right : Expr 1),
      SystemTyped source ∧ TypedEditPath .single chart source left ∧ TypedEditPath .single chart source right ∧
      TypedEditNormal .single chart left ∧ TypedEditNormal .single chart right ∧ ¬SystemEq chart left right :=
  ⟨chart, source, freeDone, blocked, sourceTyped, toFree, toBlocked, freeDoneNormal, blockedNormal, normalResultsDiffer⟩

private theorem resolvesBlocked : TypedEdit .synchronous chart blocked parallelDone := by
  refine ⟨⟨.hcomp (.contract (rawActive chart)) (.cons off (.contract (rawActive (liftProfile (chart ++ off)))) .empty), ?_⟩,
    blockedTyped, parallelDoneTyped⟩
  intro equal
  have cap := (Expr.hcomp.inj equal).1
  change Expr.hcomp (point 1) (.cons [] (point 2) .empty) = .atom .base at cap
  cases cap

private theorem empty_head_fixed {cap : Expr d} (chart : Profile d) (typed : SystemTyped (.hcomp cap .empty)) :
    (observeSystem chart (.hcomp cap .empty) typed).result = .hcomp cap .empty := by
  apply ((observeSystem_head_normal chart _ typed).1.eq_of_normal _).symm
  intro next move
  cases move with
  | full _ impossible _ => exact nomatch impossible

/-- A genuine full-side step in a dormant cap is admitted by contextual
    congruence and excluded from the old root equation. -/
theorem dormant_cap_strict :
    ∃ (chart : Profile 1) (before after : Expr 1), TypedEdit .single chart before after ∧
      ContextualEquation chart before after ∧ ¬ SystemEquation chart before after := by
  refine ⟨chart, free, freeDone, interior, interior.equation, ?_⟩
  intro rooted
  have compared := rooted.observed_eq freeTyped freeDoneTyped
  erw [empty_head_fixed chart freeTyped, empty_head_fixed chart freeDoneTyped] at compared
  exact normalResultsDiffer (compared.symm.trans freeBlocked_eq)

example : SystemEq chart freeDone parallelDone :=
  irrelevantSide (systemTyped_atom _) (fun valid => by
    have accepted := (CCHMGeometry.consistentB_iff _).mpr valid
    change false = true at accepted
    cases accepted)

example : TypedEdit .synchronous chart blocked parallelDone := resolvesBlocked

#guard !(checkHeadConversionRaw chart free freeDone)
#guard (typedEditCandidates .single chart blocked).isEmpty
#guard !(typedEditCandidates .synchronous chart blocked).isEmpty
#guard !(checkSystemEq chart freeDone blocked)

end Examples

end NatCubical.DependentVectors.RecursiveCircle
