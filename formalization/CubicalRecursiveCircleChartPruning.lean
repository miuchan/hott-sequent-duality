import CubicalRecursiveCircleParallelObstruction

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile liftProfile signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage ReductionPath)

/-- Retain the guards that have a consistent intersection with the chart.
    In particular, a compatible guard is retained even when it is dormant. -/
def Rows.pruneAt (chart : Profile d) : Rows d → Rows d
  | .empty => .empty
  | .cons face line rest =>
    let kept := rest.pruneAt chart
    if consistentB (signed (chart ++ face)) then .cons face line kept else kept

theorem Rows.mem_pruneAt_iff (chart : Profile d) (rows : Rows d) (row : Profile d × Expr (d+1)) :
    row ∈ (rows.pruneAt chart).entries ↔ row ∈ rows.entries ∧ Consistent (signed (chart ++ row.1)) :=
  match rows with
  | .empty => by simp [Rows.pruneAt, Rows.entries]
  | .cons face line rest => by
    have ih := Rows.mem_pruneAt_iff chart rest row
    cases test : consistentB (signed (chart ++ face)) with
    | false =>
      simp only [Rows.pruneAt, test, Bool.false_eq_true, ite_false, ih, Rows.entries, List.mem_cons]
      constructor
      · exact fun ⟨original, valid⟩ => ⟨.inr original, valid⟩
      · rintro ⟨rfl | original, valid⟩
        · have impossible := (consistentB_iff _).mpr valid
          rw [test] at impossible
          cases impossible
        · exact ⟨original, valid⟩
    | true =>
      simp only [Rows.pruneAt, test, ite_true, Rows.entries, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨member, valid⟩)
        · exact ⟨.inl rfl, (consistentB_iff _).mp test⟩
        · exact ⟨.inr member, valid⟩
      · rintro ⟨rfl | original, valid⟩
        · exact .inl rfl
        · exact .inr ⟨original, valid⟩

termination_by structural rows

def Expr.pruneAt (chart : Profile d) : Expr d → Expr d
  | .atom value => .atom value
  | .hcomp cap rows => .hcomp cap (rows.pruneAt chart)

theorem Rows.hasGuard_pruneAt {chart target : Profile d} (covers : Covers target chart)
    (valid : Consistent (signed target)) (rows : Rows d) :
    hasGuard (rows.pruneAt chart) target ↔ hasGuard rows target := by
  constructor
  · rintro ⟨row, member, active⟩
    exact ⟨row, ((Rows.mem_pruneAt_iff _ _ _).mp member).1, active⟩
  · rintro ⟨row, member, active⟩
    have both : Covers target (chart ++ row.1) := by
      intro literal present
      rcases List.mem_append.mp present with inChart | inRow
      · exact covers literal inChart
      · exact active literal inRow
    exact ⟨row, (Rows.mem_pruneAt_iff _ _ _).mpr ⟨member, both.consistent valid⟩, active⟩

theorem Rows.sameExtent_pruneAt (chart : Profile d) (rows : Rows d) :
    SameExtent chart rows (rows.pruneAt chart) :=
  (sameExtent_iff_profiles _ _ _).mpr fun _ valid covers =>
    (Rows.hasGuard_pruneAt covers valid rows).symm

theorem SystemTyped.pruneAt_typed {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemTyped (term.pruneAt chart) := by
  cases term with
  | atom value => exact typed
  | hcomp cap rows =>
    obtain ⟨⟨capTyped, sides⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    apply (systemTyped_hcomp_iff cap (rows.pruneAt chart)).mpr
    exact ⟨⟨capTyped, fun row member => sides row ((Rows.mem_pruneAt_iff _ _ _).mp member).1⟩,
      fun left leftMember right rightMember =>
        overlap left ((Rows.mem_pruneAt_iff _ _ _).mp leftMember).1
          right ((Rows.mem_pruneAt_iff _ _ _).mp rightMember).1⟩

theorem SystemTyped.pruneAt_equivalent {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemEq chart term (term.pruneAt chart) := by
  cases term with
  | atom value => exact .atom (.refl value)
  | hcomp cap rows =>
    obtain ⟨⟨capTyped, _⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    refine .hcomp (systemEq_refl chart cap capTyped) (Rows.sameExtent_pruneAt chart rows) ?_
    intro left leftMember right rightMember
    have covered := (BoundSides.covers_append_right chart left.1).append
      (fun _ member => member : Covers right.1 right.1)
    exact (overlap left leftMember right ((Rows.mem_pruneAt_iff _ _ _).mp rightMember).1).refine covered.lift

theorem systemEq_pruneAt_iff (chart : Profile d) {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    SystemEq chart (left.pruneAt chart) (right.pruneAt chart) ↔ SystemEq chart left right := by
  have first := leftTyped.pruneAt_equivalent chart
  have next := rightTyped.pruneAt_equivalent chart
  exact ⟨fun same => first.trans (same.trans next.symm), fun same => first.symm.trans (same.trans next)⟩

/-- Two pruned presentations agree at any common refinement. -/
theorem Expr.pruneAt_overlap {term : Expr d} (typed : SystemTyped term)
    {first next common : Profile d} (coversFirst : Covers common first) (coversNext : Covers common next) :
    SystemEq common (term.pruneAt first) (term.pruneAt next) :=
  ((typed.pruneAt_equivalent first).refine coversFirst).symm.trans
    ((typed.pruneAt_equivalent next).refine coversNext)

/-- Repeated restriction keeps exactly the rows of the finer chart. -/
theorem Rows.pruneAt_refine {source target : Profile d} (refines : Covers target source) (rows : Rows d) :
    (rows.pruneAt source).pruneAt target = rows.pruneAt target :=
  match rows with
  | .empty => rfl
  | .cons face line rest => by
    have tail := rest.pruneAt_refine refines
    cases atSource : consistentB (signed (source ++ face)) with
    | true => simp only [Rows.pruneAt, atSource, ite_true, tail]
    | false =>
      have atTarget : consistentB (signed (target ++ face)) = false := by
        cases test : consistentB (signed (target ++ face)) with
        | false => rfl
        | true =>
          have sourceValid := (refines.append (fun _ member => member : Covers face face)).consistent
            ((consistentB_iff _).mp test)
          have contradiction := (consistentB_iff _).mpr sourceValid
          rw [atSource] at contradiction
          cases contradiction
      simp only [Rows.pruneAt, atSource, Bool.false_eq_true, ite_false, atTarget, tail]

theorem Expr.pruneAt_refine {source target : Profile d} (refines : Covers target source) (term : Expr d) :
    (term.pruneAt source).pruneAt target = term.pruneAt target := by
  cases term with
  | atom value => rfl
  | hcomp cap rows => exact congrArg (Expr.hcomp cap) (rows.pruneAt_refine refines)

theorem Expr.pruneAt_reindex {term : Expr d} (typed : SystemTyped term)
    {source : Profile d} (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SystemEq target ((term.pruneAt source).reindex sub) ((term.reindex sub).pruneAt target) :=
  ((typed.pruneAt_equivalent source).reindex sub forced).symm.trans
    ((systemTyped_reindex term typed sub).pruneAt_equivalent target)

private theorem Rows.pruneAt_withFaces (chart : Profile d)
    (line : Expr (d+1)) (tail : Rows d) (faces : List (Profile d)) :
    (Rows.withFaces line tail faces).pruneAt chart =
      Rows.withFaces line (tail.pruneAt chart) (faces.filter (fun p => consistentB (signed (chart ++ p)))) := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
    cases test : consistentB (signed (chart ++ face)) <;> simp [Rows.withFaces, Rows.pruneAt, test, ih]

private theorem filteredPull_of_disjoint {source face : Profile d} (sub : CubeSub d e)
    {target : Profile e} (forced : ChartImage sub source target) (disjoint : ¬ Consistent (signed (source ++ face))) :
    (BoundSides.pullCube sub face).filter (fun p => consistentB (signed (target ++ p))) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p member
  obtain ⟨pulled, valid⟩ := List.mem_filter.mp member
  exact BoundSides.pullCube_inconsistent sub disjoint (BoundSides.pullCube_append_coverage sub forced pulled)
    ((consistentB_iff _).mp valid)

theorem Rows.pruneAt_reindex_eq {source : Profile d} (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) (rows : Rows d) :
    ((rows.pruneAt source).reindex sub).pruneAt target = (rows.reindex sub).pruneAt target :=
  match rows with
  | .empty => rfl
  | .cons face line rest => by
    have tail := rest.pruneAt_reindex_eq sub forced
    cases test : consistentB (signed (source ++ face)) with
    | false =>
      have disjoint : ¬ Consistent (signed (source ++ face)) := by
        intro valid
        have contradiction := (consistentB_iff _).mpr valid
        rw [test] at contradiction
        cases contradiction
      simp only [Rows.pruneAt, test, Bool.false_eq_true, ite_false, Rows.reindex, Rows.pruneAt_withFaces,
        filteredPull_of_disjoint sub forced disjoint, Rows.withFaces, tail]
    | true =>
      simp only [Rows.pruneAt, test, ite_true, Rows.reindex, Rows.pruneAt_withFaces, tail]

/-- A prior pruning can be erased literally after reindexing and pruning
    on a chart in the pullback. This also applies to connections and
    reversals whose pullback expands a guard into several ordered rows. -/
theorem Expr.pruneAt_reindex_eq {source : Profile d} (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) (term : Expr d) :
    ((term.pruneAt source).reindex sub).pruneAt target = (term.reindex sub).pruneAt target := by
  cases term with
  | atom _ => rfl
  | hcomp cap rows => exact congrArg (Expr.hcomp (cap.reindex sub)) (rows.pruneAt_reindex_eq sub forced)

theorem Rows.pruneAt_weight_le (chart : Profile d) (rows : Rows d) :
    (rows.pruneAt chart).contextWeight ≤ rows.contextWeight :=
  match rows with
  | .empty => Nat.le_refl 0
  | .cons face line rest => by
    have tail := rest.pruneAt_weight_le chart
    cases test : consistentB (signed (chart ++ face)) with
    | false => simp only [Rows.pruneAt, test, Bool.false_eq_true, ite_false, Rows.contextWeight]; omega
    | true => simpa only [Rows.pruneAt, test, ite_true, Rows.contextWeight] using Nat.add_le_add_left tail line.contextWeight

theorem Expr.contextWeight_positive (term : Expr d) : 0 < term.contextWeight := by
  cases term with
  | atom value => cases value <;> simp [Expr.contextWeight]
  | hcomp cap rows => simp [Expr.contextWeight]

theorem Rows.pruneAt_weight_lt (chart : Profile d) (rows : Rows d)
    (changed : rows ≠ rows.pruneAt chart) : (rows.pruneAt chart).contextWeight < rows.contextWeight :=
  match rows with
  | .empty => (changed rfl).elim
  | .cons face line rest => by
    cases test : consistentB (signed (chart ++ face)) with
    | false =>
      have tail := rest.pruneAt_weight_le chart
      have head := line.contextWeight_positive
      simp only [Rows.pruneAt, test, Bool.false_eq_true, ite_false, Rows.contextWeight]
      omega
    | true =>
      have changedTail : rest ≠ rest.pruneAt chart := by
        intro unchanged
        apply changed
        simp only [Rows.pruneAt, test, ite_true]
        rw [← unchanged]
      have tail := rest.pruneAt_weight_lt chart changedTail
      simpa only [Rows.pruneAt, test, ite_true, Rows.contextWeight] using Nat.add_lt_add_left tail line.contextWeight

theorem Expr.pruneAt_weight_lt {term : Expr d} {chart : Profile d} (changed : term ≠ term.pruneAt chart) :
    (term.pruneAt chart).contextWeight < term.contextWeight := by
  cases term with
  | atom value => exact (changed rfl).elim
  | hcomp cap rows =>
    have different : rows ≠ rows.pruneAt chart := fun same => changed (congrArg (Expr.hcomp cap) same)
    simpa only [Expr.pruneAt, Expr.contextWeight] using
      Nat.add_lt_add_right (Nat.add_lt_add_left (rows.pruneAt_weight_lt chart different) cap.contextWeight) 1

/-- Root pruning adds a checked step to the synchronous calculus. -/
inductive ChartEdit (chart : Profile d) : Expr d → Expr d → Prop
  | synchronous : TypedEdit .synchronous chart before after → ChartEdit chart before after
  | prune {term : Expr d} (typed : SystemTyped term) (changed : term ≠ term.pruneAt chart) :
      ChartEdit chart term (term.pruneAt chart)

theorem ChartEdit.decreases {chart : Profile d} {left right : Expr d} (step : ChartEdit chart left right) :
    right.contextWeight < left.contextWeight := by
  cases step with
  | synchronous step => exact step.decreases
  | prune _ changed => exact Expr.pruneAt_weight_lt changed

theorem chartEdit_wellFounded (chart : Profile d) :
    WellFounded (fun right left => ChartEdit chart left right) :=
  Subrelation.wf (fun step => step.decreases) (measure Expr.contextWeight).wf

theorem ChartEdit.equation {chart : Profile d} {left right : Expr d} (step : ChartEdit chart left right) :
    ContextualEquation chart left right := by
  cases step with
  | synchronous step => exact step.equation
  | prune typed _ =>
    exact .root (.extensional typed (typed.pruneAt_typed chart) (typed.pruneAt_equivalent chart))

abbrev ChartEditPath (chart : Profile d) := ReductionPath (ChartEdit chart)

theorem SystemEquation.restrictChart {source target : Profile d} {left right : Expr d}
    (same : SystemEquation source left right) (refines : Covers target source) :
    SystemEquation target left right := by
  induction same with
  | extensional leftTyped rightTyped value =>
    exact .extensional leftTyped rightTyped (value.refine refines)
  | full typed member active =>
    exact .full typed member (refines.trans active)
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next

theorem systemEquation_pruneAt_iff (chart : Profile d) {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    SystemEquation chart (left.pruneAt chart) (right.pruneAt chart) ↔ SystemEquation chart left right := by
  have first : SystemEquation chart left (left.pruneAt chart) :=
    .extensional leftTyped (leftTyped.pruneAt_typed chart) (leftTyped.pruneAt_equivalent chart)
  have next : SystemEquation chart right (right.pruneAt chart) :=
    .extensional rightTyped (rightTyped.pruneAt_typed chart) (rightTyped.pruneAt_equivalent chart)
  exact ⟨fun same => first.trans (same.trans next.symm), fun same => first.symm.trans (same.trans next)⟩

/-- Agreement of typed terms on the support of a signed De Morgan face.
    The partial profiles quantified here can leave dimensions unassigned. -/
def FaceSystemEquation (face : Dimension d) (left right : Expr d) : Prop :=
  SystemTyped left ∧ SystemTyped right ∧
    ∀ profile : Profile d, ForcesCircleEndpoint profile face true → SystemEquation profile left right

/-- A finite comparison on the presented face. Check each generating
    clause after dropping the walls that do not meet that clause. -/
def checkPrunedFaceConversion (face : Dimension d) (left right : Expr d) : Bool :=
  (checkSystemTyped left && checkSystemTyped right) &&
    face.clauses.all (fun chart => checkHeadConversionRaw chart (left.pruneAt chart) (right.pruneAt chart))

theorem checkPrunedFaceConversion_iff (face : Dimension d) (left right : Expr d) :
    checkPrunedFaceConversion face left right = true ↔ FaceSystemEquation face left right := by
  simp only [checkPrunedFaceConversion, FaceSystemEquation, Bool.and_eq_true, List.all_eq_true,
    checkHeadConversionRaw_iff]
  constructor
  · rintro ⟨⟨leftTyped, rightTyped⟩, checks⟩
    refine ⟨leftTyped, rightTyped, ?_⟩
    rintro profile ⟨clause, member, covered⟩
    have same := (systemEquation_pruneAt_iff clause leftTyped rightTyped).mp (checks clause member)
    exact same.restrictChart covered
  · rintro ⟨leftTyped, rightTyped, same⟩
    refine ⟨⟨leftTyped, rightTyped⟩, ?_⟩
    intro clause member
    exact (systemEquation_pruneAt_iff clause leftTyped rightTyped).mpr
      (same clause ⟨clause, member, fun _ present => present⟩)

theorem FaceSystemEquation.reindex {face : Dimension d} {left right : Expr d}
    (same : FaceSystemEquation face left right) (sub : CubeSub d e) :
    FaceSystemEquation (face.subst sub) (left.reindex sub) (right.reindex sub) := by
  refine ⟨systemTyped_reindex left same.1 sub, systemTyped_reindex right same.2.1 sub, ?_⟩
  rintro profile ⟨clause, member, covered⟩
  have clauseMember : clause ∈ (face.subst sub).clauses := member
  obtain ⟨source, belongs, pulled⟩ := (Dimension.clauses_subst_member face sub clause).mp clauseMember
  have sourceEq := same.2.2 source ⟨source, belongs, fun _ present => present⟩
  exact sourceEq.reindex sub (target := profile) ⟨clause, pulled, covered⟩

theorem checkPrunedFaceConversion_reindex {face : Dimension d} {left right : Expr d}
    (accepted : checkPrunedFaceConversion face left right = true) (sub : CubeSub d e) :
    checkPrunedFaceConversion (face.subst sub) (left.reindex sub) (right.reindex sub) = true :=
  (checkPrunedFaceConversion_iff _ _ _).mpr (((checkPrunedFaceConversion_iff _ _ _).mp accepted).reindex sub)

namespace ChartPruningExamples

private def ambient : Profile 1 := [(0, false)]
private def off : Profile 1 := [(0, true)]
private def point (d : Nat) : Expr d := .atom .base
private def active (d : Nat) : Expr d := .hcomp (point d) (.cons [] (point (d+1)) .empty)
private def delayed : Expr 2 := .hcomp (point 2) (.cons [(0, false)] (point 3) .empty)
private def free : Expr 1 := .hcomp (active 1) .empty
private def blocked : Expr 1 := .hcomp (active 1) (.cons off delayed .empty)
private def freeDone : Expr 1 := .hcomp (point 1) .empty
private def source : Expr 1 :=
  .hcomp free (.cons ambient (free.reindex CubeSub.weaken) (.cons ambient (blocked.reindex CubeSub.weaken) .empty))

private theorem sourceFree : TypedEdit .synchronous ambient source free :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem sourceBlocked : TypedEdit .synchronous ambient source blocked :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem freeMove : TypedEdit .synchronous ambient free freeDone :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem blockedPrune : ChartEdit ambient blocked free :=
  .prune sourceBlocked.2.2 (by decide)

/-- The frozen-wall peak joins after a certified chart restriction.
    Each branch reaches literally the same term. -/
theorem frozen_peak_joins_after_pruning :
    ∃ (chart : Profile 1) (source left right common : Expr 1),
      TypedEdit .synchronous chart source left ∧ TypedEdit .synchronous chart source right ∧
      ChartEditPath chart left common ∧ ChartEditPath chart right common := by
  exact ⟨ambient, source, free, blocked, freeDone, sourceFree, sourceBlocked,
    .single (.synchronous freeMove), .more blockedPrune (.single (.synchronous freeMove))⟩

#guard !(checkSynchronousAgreement ambient source)
#guard (blocked.pruneAt ambient) == free
#guard checkSynchronousAgreement ambient (blocked.pruneAt ambient)
#guard (blocked.pruneAt []) == blocked
#guard (blocked.pruneAt off) == blocked

private def intervalBoundary : Dimension 1 :=
  .join (.literal 0 false) (.literal 0 true)
private def variableLoop : Expr 1 := .atom (.loop (.literal 0 true))

/-- Endpoint charts do not cover a generic dimension in the signed face geometry. -/
theorem boundary_agreement_does_not_extend_to_generic :
    ∃ (face : Dimension 1) (left right : Expr 1),
      FaceSystemEquation face left right ∧ ¬ FaceSystemEquation .top left right :=
  ⟨intervalBoundary, variableLoop, point 1,
    (checkPrunedFaceConversion_iff _ _ _).mp (by decide +kernel),
    fun extension => by
      have rejected : checkPrunedFaceConversion .top variableLoop (point 1) = false := by decide +kernel
      have accepted := (checkPrunedFaceConversion_iff _ _ _).mpr extension
      rw [rejected] at accepted
      cases accepted⟩

#guard checkPrunedFaceConversion intervalBoundary variableLoop (point 1)
#guard !(checkPrunedFaceConversion .top variableLoop (point 1))

private def substituteMeet : CubeSub 1 2 := fun _ => .meet (.literal 0 true) (.literal 1 false)

#guard checkPrunedFaceConversion (intervalBoundary.subst substituteMeet)
  (variableLoop.reindex substituteMeet) ((point 1).reindex substituteMeet)

end ChartPruningExamples

end NatCubical.DependentVectors.RecursiveCircle
