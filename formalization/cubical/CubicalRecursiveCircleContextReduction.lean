import CubicalRecursiveCircleHeadConfluence

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile Sub coversB coversB_iff liftProfile)
open SimpleFunctions (ChartImage ReductionPath)

mutual
  def Expr.contextWeight : Expr d → Nat
    | .atom .base => 1
    | .atom (.loop _) => 2
    | .hcomp cap rows => cap.contextWeight + rows.contextWeight + 1
  def Rows.contextWeight : Rows d → Nat
    | .empty => 0
    | .cons _ line tail => line.contextWeight + tail.contextWeight
end

mutual
  /-- A basic endpoint or renaming substitution can drop rows. It
      never duplicates a row, so the weight cannot increase. -/
  theorem Expr.basic_weight (term : Expr d) (sub : Sub d e) :
      (term.reindex (CubeSub.fromBasic sub)).contextWeight ≤ term.contextWeight :=
    match term with
    | .atom .base => Nat.le_refl _
    | .atom (.loop _) => Nat.le_refl _
    | .hcomp cap rows =>
      Nat.add_le_add_right (Nat.add_le_add (cap.basic_weight sub) (rows.basic_weight sub)) 1
  termination_by structural term

  theorem Rows.basic_weight (rows : Rows d) (sub : Sub d e) :
      (rows.reindex (CubeSub.fromBasic sub)).contextWeight ≤ rows.contextWeight :=
    match rows with
    | .empty => Nat.le_refl _
    | .cons face line tail => by
      simp only [Rows.reindex, BoundSides.pullCube_basic, Rows.contextWeight]
      cases result : BoundSides.pull sub face with
      | none =>
        exact Nat.le_trans (tail.basic_weight sub) (Nat.le_add_left _ _)
      | some newFace =>
        simp only [Option.toList, Rows.withFaces, Rows.contextWeight, ← CubeSub.fromBasic_lift]
        exact Nat.add_le_add (line.basic_weight sub.lift) (tail.basic_weight sub)
  termination_by structural rows
end

theorem Rows.line_weight (rows : Rows d) (branch : Profile d × Expr (d+1))
    (member : branch ∈ rows.entries) : branch.2.contextWeight ≤ rows.contextWeight :=
  match rows with
  | .empty => nomatch member
  | .cons face line tail => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | rest
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (tail.line_weight branch rest) (Nat.le_add_left _ _)
termination_by structural rows

private theorem endpoint_weight {cap : Expr d} {rows : Rows d} {branch : Profile d × Expr (d+1)}
    (member : branch ∈ rows.entries) : (branch.2.endpoint true).contextWeight < (Expr.hcomp cap rows).contextWeight := by
  have original := rows.line_weight branch member
  have after : (branch.2.endpoint true).contextWeight ≤ branch.2.contextWeight := by
    unfold Expr.endpoint
    rw [← CubeSub.close_fromBasic]
    exact branch.2.basic_weight _
  change (branch.2.endpoint true).contextWeight < cap.contextWeight + rows.contextWeight + 1
  omega

private theorem changed_atom_weight (chart : Profile d) {value : CircleAtom d}
    (changed : value.observe chart ≠ value) :
    (Expr.atom (value.observe chart)).contextWeight < (Expr.atom value).contextWeight := by
  cases value with
  | base => exact (changed (by simp [CircleAtom.observe])).elim
  | loop dimension =>
    cases valid : CCHMGeometry.consistentB (BoundSides.signed chart) with
    | false => simp [CircleAtom.observe, valid, Expr.contextWeight]
    | true =>
      cases endpoint : (forcesCircleEndpointB chart dimension false || forcesCircleEndpointB chart dimension true) with
      | false => exact (changed (by simp [CircleAtom.observe, valid, endpoint])).elim
      | true => simp [CircleAtom.observe, valid, endpoint, Expr.contextWeight]

mutual
  /-- Syntactic reduction in one actual position, before checking
      whether the unchanged surrounding boundary is still valid. -/
  inductive RawContextStep : {d : Nat} → Profile d → Expr d → Expr d → Prop
    | atomic {chart : Profile d} {value : CircleAtom d} (changed : value.observe chart ≠ value) :
        RawContextStep chart (.atom value) (.atom (value.observe chart))
    | full {chart : Profile d} {cap : Expr d} {rows : Rows d} {wall : Profile d × Expr (d+1)}
        (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
        RawContextStep chart (.hcomp cap rows) (wall.2.endpoint true)
    | cap {chart : Profile d} {left right : Expr d} (move : RawContextStep chart left right) :
        RawContextStep chart (.hcomp left rows) (.hcomp right rows)
    | rows {chart : Profile d} {left right : Rows d} (move : RawRowStep chart left right) :
        RawContextStep chart (.hcomp cap left) (.hcomp cap right)
  inductive RawRowStep : {d : Nat} → Profile d → Rows d → Rows d → Prop
    | line {chart : Profile d} (face : Profile d) {left right : Expr (d+1)} :
        RawContextStep (liftProfile (chart ++ face)) left right →
          RawRowStep chart (.cons face left tail) (.cons face right tail)
    | tail {chart : Profile d} (face : Profile d) :
        RawRowStep chart left right →
          RawRowStep chart (.cons face line left) (.cons face line right)
end

mutual
  theorem RawContextStep.decreases {chart : Profile d} {left right : Expr d}
      (move : RawContextStep chart left right) : right.contextWeight < left.contextWeight :=
    match move with
    | .atomic changed => changed_atom_weight chart changed
    | .full member _ => endpoint_weight member
    | .cap smaller => Nat.add_lt_add_right (Nat.add_lt_add_right smaller.decreases _) 1
    | .rows smaller => Nat.add_lt_add_right (Nat.add_lt_add_left smaller.decreases _) 1
  termination_by structural move

  theorem RawRowStep.decreases {chart : Profile d} {left right : Rows d}
      (move : RawRowStep chart left right) : right.contextWeight < left.contextWeight :=
    match move with
    | .line _ smaller => Nat.add_lt_add_right smaller.decreases _
    | .tail _ smaller => Nat.add_lt_add_left smaller.decreases _
  termination_by structural move
end

theorem HeadStep.toRawContext {chart : Profile d} {left right : Expr d} (step : HeadStep chart left right) :
    RawContextStep chart left right := by
  cases step with
  | atomic smaller => exact .atomic smaller
  | full _ member active => exact .full member active

/-- Recheck the actual boundary and the typed equation of the whole
    context after a syntactic contraction. -/
def ContextStep (chart : Profile d) (left right : Expr d) : Prop :=
  RawContextStep chart left right ∧ SystemEquation chart left right

theorem HeadStep.toContext {chart : Profile d} {left right : Expr d} (step : HeadStep chart left right) :
    ContextStep chart left right :=
  ⟨step.toRawContext, step.toEquation⟩

theorem rawContextStep_wellFounded (chart : Profile d) :
    WellFounded (fun next current : Expr d => RawContextStep chart current next) :=
  Subrelation.wf (fun step => step.decreases) (measure Expr.contextWeight).wf

theorem contextStep_wellFounded (chart : Profile d) :
    WellFounded (fun next current : Expr d => ContextStep chart current next) :=
  Subrelation.wf (fun step => step.1) (rawContextStep_wellFounded chart)

private def sideHeads (chart : Profile d) (rows : Rows d) : List (Expr d) :=
  rows.entries.filterMap (fun wall => if coversB chart wall.1 then some (wall.2.endpoint true) else none)

private theorem mem_sideHeads_iff (chart : Profile d) (rows : Rows d) (target : Expr d) :
    target ∈ sideHeads chart rows ↔ ∃ wall ∈ rows.entries, Covers chart wall.1 ∧ wall.2.endpoint true = target := by
  unfold sideHeads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨wall, member, produced⟩
    by_cases full : coversB chart wall.1 = true
    · simp only [full, ite_true, Option.some.injEq] at produced
      exact ⟨wall, member, (coversB_iff _ _).mp full, produced⟩
    · simp [full] at produced
  · rintro ⟨wall, member, active, rfl⟩
    exact ⟨wall, member, by simp [(coversB_iff _ _).mpr active]⟩

mutual
  def rawContextCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
    match term with
    | .atom value =>
      if value.observe chart = value then [] else [.atom (value.observe chart)]
    | .hcomp cap rows => sideHeads chart rows ++
      ((rawContextCandidates chart cap).map (fun next => .hcomp next rows) ++
        (rawRowCandidates chart rows).map (Expr.hcomp cap))

  def rawRowCandidates (chart : Profile d) (rows : Rows d) : List (Rows d) :=
    match rows with
    | .empty => []
    | .cons face line tail =>
      (rawContextCandidates (liftProfile (chart ++ face)) line).map (fun next => .cons face next tail) ++
        (rawRowCandidates chart tail).map (Rows.cons face line)
end

mutual
  theorem mem_rawContextCandidates_iff (chart : Profile d) (source target : Expr d) :
      target ∈ rawContextCandidates chart source ↔ RawContextStep chart source target :=
    match source with
    | .atom value => by
      by_cases fixed : value.observe chart = value
      · simp only [rawContextCandidates, fixed, ite_true, List.not_mem_nil, false_iff]
        intro move
        cases move with | atomic changed => exact changed fixed
      · simp only [rawContextCandidates, fixed, ite_false, List.mem_singleton]
        constructor
        · rintro rfl
          exact .atomic fixed
        · intro step
          cases step
          rfl
    | .hcomp cap rows => by
      simp only [rawContextCandidates, List.mem_append, List.mem_map, mem_sideHeads_iff]
      constructor
      · intro choice
        rcases choice with ⟨wall, member, active, rfl⟩ | ⟨next, member, rfl⟩ | ⟨next, member, rfl⟩
        · exact .full member active
        · exact .cap ((mem_rawContextCandidates_iff chart cap next).mp member)
        · exact .rows ((mem_rawRowCandidates_iff chart rows next).mp member)
      · intro step
        cases step with
        | full member active => exact .inl ⟨_, member, active, rfl⟩
        | cap move => exact .inr (.inl ⟨_, (mem_rawContextCandidates_iff chart _ _).mpr move, rfl⟩)
        | rows move => exact .inr (.inr ⟨_, (mem_rawRowCandidates_iff chart _ _).mpr move, rfl⟩)
  termination_by structural source

  theorem mem_rawRowCandidates_iff (chart : Profile d) (source target : Rows d) :
      target ∈ rawRowCandidates chart source ↔ RawRowStep chart source target :=
    match source with
    | .empty => by
      constructor
      · intro impossible
        exact nomatch impossible
      · intro step
        exact nomatch step
    | .cons face line tail => by
      simp only [rawRowCandidates, List.mem_append, List.mem_map]
      constructor
      · intro choice
        rcases choice with ⟨value, member, rfl⟩ | ⟨rest, member, rfl⟩
        · exact .line face ((mem_rawContextCandidates_iff (liftProfile (chart ++ face)) line value).mp member)
        · exact .tail face ((mem_rawRowCandidates_iff chart tail rest).mp member)
      · intro step
        cases step with
        | line _ move => exact .inl ⟨_, (mem_rawContextCandidates_iff (liftProfile (chart ++ face)) _ _).mpr move, rfl⟩
        | tail _ move => exact .inr ⟨_, (mem_rawRowCandidates_iff chart _ _).mpr move, rfl⟩
  termination_by structural source
end

/-- Enumerate all one-position contractions and keep precisely those
    that pass the checked whole-context equation. -/
def contextCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
  (rawContextCandidates chart term).filter (checkHeadConversionRaw chart term)

theorem mem_contextCandidates_iff (chart : Profile d) (source target : Expr d) :
    target ∈ contextCandidates chart source ↔ ContextStep chart source target := by
  simp only [contextCandidates, List.mem_filter, mem_rawContextCandidates_iff, checkHeadConversionRaw_iff, ContextStep]

abbrev ContextPath (chart : Profile d) := ReductionPath (ContextStep chart)

def ContextNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ ContextStep chart term next

def nextContextStep (chart : Profile d) (term : Expr d) :
    Option { next : Expr d // ContextStep chart term next } :=
  match found : contextCandidates chart term with
  | [] => none
  | next :: _ =>
    some ⟨next, (mem_contextCandidates_iff chart term next).mp (found.symm ▸ List.mem_cons_self)⟩

theorem nextContextStep_none_iff (chart : Profile d) (term : Expr d) :
    nextContextStep chart term = none ↔ ContextNormal chart term := by
  unfold nextContextStep
  split
  · rename_i noCandidates
    constructor
    · intro _ next move
      have found := (mem_contextCandidates_iff chart term next).mpr move
      rw [noCandidates] at found
      exact nomatch found
    · intro _
      rfl
  · rename_i next rest found
    constructor
    · intro impossible
      cases impossible
    · intro normal
      exact (normal next ((mem_contextCandidates_iff chart term next).mp
        (found.symm ▸ List.mem_cons_self))).elim

structure ContextNormalization (chart : Profile d) (term : Expr d) where
  result : Expr d
  reached : ContextPath chart term result
  typed : SystemTyped result
  normal : ContextNormal chart result

/-- Search every actual position, keeping only whole-context-compatible
    steps, and run a checked path to a contextual normal form. -/
def normalizeContext (chart : Profile d) (term : Expr d) (typed : SystemTyped term) :
    ContextNormalization chart term :=
  match selected : nextContextStep chart term with
  | none => ⟨term, .refl term, typed, (nextContextStep_none_iff chart term).mp selected⟩
  | some move =>
    let rest := normalizeContext chart move.val move.property.2.typed.2
    ⟨rest.result, .more move.property rest.reached, rest.typed, rest.normal⟩
termination_by term.contextWeight
decreasing_by exact move.property.1.decreases

theorem contextPath_equation {chart : Profile d} {left right : Expr d} (path : ContextPath chart left right) :
    SystemTyped left → SystemEquation chart left right := by
  induction path with
  | refl term =>
    intro valid
    exact .extensional valid valid (systemEq_refl chart term valid)
  | more step _ ih =>
    intro _
    exact step.2.trans (ih step.2.typed.2)

private theorem contextNormal_headFixed {chart : Profile d} {term : Expr d} (typed : SystemTyped term)
    (normal : ContextNormal chart term) : (observeSystem chart term typed).result = term :=
  ((observeSystem_head_normal chart term typed).1.eq_of_normal
    (fun next step => normal next step.toContext)).symm

theorem contextNormal_equivalent {chart : Profile d} {left right : Expr d}
    (equation : SystemEquation chart left right) (leftNormal : ContextNormal chart left)
    (rightNormal : ContextNormal chart right) : SystemEq chart left right := by
  have compare := equation.observed_eq equation.typed.1 equation.typed.2
  rw [contextNormal_headFixed equation.typed.1 leftNormal, contextNormal_headFixed equation.typed.2 rightNormal] at compare
  exact compare

/-- Full finite paths in the certified contextual relation converge to
    genuinely contextual normal forms modulo system comparison. -/
theorem contextPaths_confluent_modulo {chart : Profile d} {source left right : Expr d}
    (typed : SystemTyped source) (first : ContextPath chart source left) (next : ContextPath chart source right) :
    ∃ leftResult rightResult, ContextPath chart left leftResult ∧ ContextPath chart right rightResult ∧
      ContextNormal chart leftResult ∧ ContextNormal chart rightResult ∧ SystemEq chart leftResult rightResult := by
  have firstEq := contextPath_equation first typed
  have nextEq := contextPath_equation next typed
  let leftNormal := normalizeContext chart left firstEq.typed.2
  let rightNormal := normalizeContext chart right nextEq.typed.2
  have final := (contextPath_equation leftNormal.reached firstEq.typed.2).symm.trans
    (firstEq.symm.trans (nextEq.trans (contextPath_equation rightNormal.reached nextEq.typed.2)))
  exact ⟨_, _, leftNormal.reached, rightNormal.reached, leftNormal.normal, rightNormal.normal,
    contextNormal_equivalent final leftNormal.normal rightNormal.normal⟩

theorem checkContextNormalForms_iff (chart : Profile d) (left right : Expr d)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    checkSystemEq chart (normalizeContext chart left leftTyped).result (normalizeContext chart right rightTyped).result = true ↔
      SystemEquation chart left right := by
  let first := normalizeContext chart left leftTyped
  let next := normalizeContext chart right rightTyped
  have before := contextPath_equation first.reached leftTyped
  have after := contextPath_equation next.reached rightTyped
  constructor
  · intro checked
    exact before.trans ((checkSystemEq_sound chart first.typed next.typed checked).trans after.symm)
  · intro same
    exact (checkSystemEq_iff _ _ _).mpr
      (contextNormal_equivalent (before.symm.trans (same.trans after)) first.normal next.normal)

/-- A cap contraction under an unchanged full wall has a canonical
    whole-context equation as soon as the new boundary is certified. -/
theorem context_cap_of_full {chart : Profile d} {left right : Expr d} {rows : Rows d}
    (move : RawContextStep chart left right) (before : SystemTyped (.hcomp left rows))
    (after : SystemTyped (.hcomp right rows)) {wall : Profile d × Expr (d+1)}
    (member : wall ∈ rows.entries) (active : Covers chart wall.1) :
    ContextStep chart (.hcomp left rows) (.hcomp right rows) :=
  ⟨.cap move, (SystemEquation.full before member active).trans (SystemEquation.full after member active).symm⟩

/-- Replacing the first full line is coherent when the new boundary has
    been recertified. Close the actual line equation at the upper end. -/
theorem context_first_line_of_full {chart face : Profile d} {cap : Expr d} {left right : Expr (d+1)} {tail : Rows d}
    (move : ContextStep (liftProfile (chart ++ face)) left right)
    (before : SystemTyped (.hcomp cap (.cons face left tail)))
    (after : SystemTyped (.hcomp cap (.cons face right tail))) (active : Covers chart face) :
    ContextStep chart (.hcomp cap (.cons face left tail)) (.hcomp cap (.cons face right tail)) := by
  have projected : ChartImage (CubeSub.close true) (liftProfile (chart ++ face)) chart := by
    change ∃ pulled ∈ BoundSides.pullCube (CubeSub.close true) (liftProfile (chart ++ face)), Covers chart pulled
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    refine ⟨chart ++ face, List.mem_cons_self, ?_⟩
    intro literal member
    rcases List.mem_append.mp member with inChart | inFace
    · exact inChart
    · exact active literal inFace
  have upper := move.2.reindex (CubeSub.close true) projected
  exact ⟨.rows (.line face move.1),
    (SystemEquation.full before (wall := (face, left)) List.mem_cons_self active).trans
      (upper.trans (SystemEquation.full after (wall := (face, right)) List.mem_cons_self active).symm)⟩

namespace Examples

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

private def inner : Expr 1 := .hcomp (.atom .base) (.cons [] (.atom .base) .empty)

private theorem innerTyped : SystemTyped inner :=
  singletonTyped [] (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _) (systemTyped_atom _)
    (.atom (.refl _))

private def outer : Expr 0 := .hcomp (inner.endpoint false) (.cons [] inner .empty)

example : SystemTyped outer :=
  singletonTyped [] (systemTyped_reindex inner innerTyped (CubeSub.close false)) innerTyped
    (systemTyped_reindex inner innerTyped (CubeSub.close false))
    (systemTyped_reindex inner innerTyped (CubeSub.close true))
    (systemEq_refl _ _ (systemTyped_reindex inner innerTyped (CubeSub.close false)))

private def brokenLower : Expr 0 := .hcomp (inner.endpoint false) (.cons [] (.atom .base) .empty)

example : RawContextStep [] outer brokenLower :=
  .rows (.line [] (.full (wall := ([], .atom .base)) List.mem_cons_self (BoundSides.covers_empty _)))

private theorem brokenLower_untyped : ¬ SystemTyped brokenLower := by
  intro valid
  have lower := ((systemTyped_hcomp_iff _ _).mp valid).1.2 ([], .atom .base) List.mem_cons_self |>.2
  change SystemEq ([] : Profile 0)
    (.hcomp (.atom .base) ((Rows.cons [] (.atom .base) .empty).reindex (CubeSub.close false))) (.atom .base) at lower
  cases lower with
  | empty impossible => exact impossible (by intro _ member; cases member)

example : ¬ ContextStep [] outer brokenLower := fun move => brokenLower_untyped move.2.typed.2

#guard checkSystemTyped outer
#guard !(checkSystemTyped brokenLower)

private def guardedLine : Expr 2 := .atom (.loop (.join (.literal 0 true) (.literal 1 true)))
private def guardedBox : Expr 1 := .hcomp (.atom .base) (.cons [(0, true)] guardedLine .empty)
private def collapsedLine : Expr 1 := .hcomp (.atom .base) (.cons [(0, true)] (.atom .base) .empty)

private def normalizesGuardedLine : Bool :=
  if typed : checkSystemTyped guardedBox = true then
    decide ((normalizeContext [] guardedBox typed).result = collapsedLine)
  else false

-- The root is dormant, but the actual open field reduces on its guard.
#guard normalizesGuardedLine

end Examples

end NatCubical.DependentVectors.RecursiveCircle
