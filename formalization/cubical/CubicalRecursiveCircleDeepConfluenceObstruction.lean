import CubicalRecursiveCircleDeepPruning

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile)

def DeepChartNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ DeepChartEdit chart term next

theorem deepChartNormal_iff {chart : Profile d} {term : Expr d} (typed : SystemTyped term) :
    DeepChartNormal chart term ↔ TypedEditNormal .synchronous chart term ∧ term.pruneDeep chart = term := by
  constructor
  · intro normal
    refine ⟨fun next move => normal next (.synchronous move), ?_⟩
    by_cases same : term.pruneDeep chart = term
    · exact same
    · exact (normal _ (.prune typed (fun equality => same equality.symm))).elim
  · rintro ⟨normal, pruned⟩ next move
    cases move with
    | synchronous move => exact normal next move
    | prune _ changed => exact changed pruned.symm

private theorem synchronousNormal_of_empty {chart : Profile d} {term : Expr d}
    (none : typedEditCandidates .synchronous chart term = []) :
    TypedEditNormal .synchronous chart term := by
  intro next move
  have found := (mem_typedEditCandidates_iff _ _ _ _).mpr move
  rw [none] at found
  exact nomatch found

/-- A guard can carry the ambient assumptions explicitly. Retain the
    ambient order, then append literals from the original guard only
    when they do not appear in the ambient part. -/
def anchorGuard (chart face : Profile d) : Profile d :=
  chart ++ face.filter (fun literal => !chart.contains literal)

private theorem anchorGuard_covers_chart (chart face : Profile d) :
    Covers (anchorGuard chart face) chart :=
  BoundSides.covers_append_left _ _

private theorem anchorGuard_covers_face (chart face : Profile d) :
    Covers (anchorGuard chart face) face := by
  intro literal present
  by_cases inChart : literal ∈ chart
  · exact List.mem_append_left _ inChart
  · apply List.mem_append_right
    exact List.mem_filter.mpr ⟨present, by simpa [List.contains_iff_mem] using inChart⟩

private theorem coversAnchor {chart face target : Profile d}
    (ambient : Covers target chart) (guard : Covers target face) : Covers target (anchorGuard chart face) := by
  intro literal member
  rcases List.mem_append.mp member with before | after
  · exact ambient literal before
  · exact guard literal (List.mem_filter.mp after).1

private theorem anchorGuard_idempotent (chart face : Profile d) :
    anchorGuard chart (anchorGuard chart face) = anchorGuard chart face := by
  simp [anchorGuard, List.filter_append, List.filter_filter, Bool.and_self]

mutual
  /-- Re-present every side guard with the current scope explicitly
      included. Take the strengthened scope through the open binder. -/
  def Expr.anchorDeep (chart : Profile d) : Expr d → Expr d
    | .atom value => .atom value
    | .hcomp cap rows => .hcomp (cap.anchorDeep chart) (rows.anchorDeep chart)

  def Rows.anchorDeep (chart : Profile d) : Rows d → Rows d
    | .empty => .empty
    | .cons face line tail =>
      let scope := anchorGuard chart face
      .cons scope (line.anchorDeep (liftProfile scope)) (tail.anchorDeep chart)
end

theorem Rows.mem_anchorDeep_iff (chart : Profile d) (rows : Rows d) (row : Profile d × Expr (d+1)) :
    row ∈ (rows.anchorDeep chart).entries ↔
      ∃ old ∈ rows.entries, (anchorGuard chart old.1, old.2.anchorDeep (liftProfile (anchorGuard chart old.1))) = row :=
  match rows with
  | .empty => by simp [Rows.anchorDeep, Rows.entries]
  | .cons face line rest => by
    have ih := Rows.mem_anchorDeep_iff chart rest row
    simp only [Rows.anchorDeep, Rows.entries, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨old, member, shape⟩)
      · exact ⟨(face, line), .inl rfl, rfl⟩
      · exact ⟨old, .inr member, shape⟩
    · rintro ⟨old, rfl | member, shape⟩
      · exact .inl shape.symm
      · exact .inr ⟨old, member, shape⟩
termination_by structural rows

private theorem coversAppend {a b x y : Profile d}
    (first : Covers a x) (next : Covers b y) : Covers (a ++ b) (x ++ y) :=
  first.append next

theorem Rows.sameExtent_anchorDeep (chart : Profile d) (rows : Rows d) :
    SameExtent chart rows (rows.anchorDeep chart) := by
  apply (sameExtent_iff_profiles _ _ _).mpr
  intro scope _ refines
  constructor
  · rintro ⟨old, member, active⟩
    refine ⟨(anchorGuard chart old.1, old.2.anchorDeep (liftProfile (anchorGuard chart old.1))), ?_,
      coversAnchor refines active⟩
    exact (Rows.mem_anchorDeep_iff _ _ _).mpr ⟨old, member, rfl⟩
  · rintro ⟨row, member, active⟩
    obtain ⟨old, belonged, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp member
    exact ⟨old, belonged, active.trans (anchorGuard_covers_face chart old.1)⟩

theorem SystemTyped.anchorDeep_equivalent {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemEq chart term (term.anchorDeep chart) :=
  match term with
  | .atom value => .atom (.refl value)
  | .hcomp cap rows => by
    obtain ⟨⟨capTyped, sides⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    refine .hcomp (capTyped.anchorDeep_equivalent chart) (Rows.sameExtent_anchorDeep chart rows) ?_
    intro left leftMember right rightMember
    obtain ⟨old, oldMember, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp rightMember
    have scopeOld := coversAppend (BoundSides.covers_append_right chart left.1) (anchorGuard_covers_face chart old.1)
    have scopeLine := BoundSides.covers_append_right (chart ++ left.1) (anchorGuard chart old.1)
    have lineEq := (sides old oldMember).1.1.anchorDeep_equivalent (liftProfile (anchorGuard chart old.1))
    exact ((overlap left leftMember old oldMember).refine scopeOld.lift).trans (lineEq.refine scopeLine.lift)
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box oldMember

private theorem closingImage (profile : Profile d) (side : Bool) :
    SimpleFunctions.ChartImage (CubeSub.close side) (liftProfile profile) profile := by
  refine ⟨profile, ?_, fun _ member => member⟩
  rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
  exact List.mem_cons_self

theorem SystemTyped.anchorDeep_typed {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemTyped (term.anchorDeep chart) :=
  match term with
  | .atom _ => typed
  | .hcomp cap rows => by
    obtain ⟨⟨capTyped, sides⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    apply (systemTyped_hcomp_iff _ _).mpr
    refine ⟨⟨capTyped.anchorDeep_typed chart, ?_⟩, ?_⟩
    · intro row member
      obtain ⟨old, oldMember, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp member
      let scope := anchorGuard chart old.1
      have sideTyped := (sides old oldMember).1.1
      have supported := sideTyped.anchorDeep_typed (liftProfile scope)
      refine ⟨⟨supported, systemTyped_reindex _ supported _, systemTyped_reindex _ supported _⟩, ?_⟩
      have caps := (capTyped.anchorDeep_equivalent chart).refine (anchorGuard_covers_chart chart old.1)
      have oldLower := (sides old oldMember).2.refine (anchorGuard_covers_face chart old.1)
      have lower := (sideTyped.anchorDeep_equivalent (liftProfile scope)).reindex (CubeSub.close false)
        (closingImage scope false)
      exact caps.symm.trans (oldLower.trans lower)
    · intro left leftMember right rightMember
      obtain ⟨a, sourceA, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp leftMember
      obtain ⟨b, sourceB, rfl⟩ := (Rows.mem_anchorDeep_iff _ _ _).mp rightMember
      have leftEq := ((sides a sourceA).1.1.anchorDeep_equivalent _).refine
        (BoundSides.covers_append_left (anchorGuard chart a.1) (anchorGuard chart b.1)).lift
      have rightEq := ((sides b sourceB).1.1.anchorDeep_equivalent _).refine
        (BoundSides.covers_append_right (anchorGuard chart a.1) (anchorGuard chart b.1)).lift
      have old := (overlap a sourceA b sourceB).refine
        (coversAppend (anchorGuard_covers_face chart a.1) (anchorGuard_covers_face chart b.1)).lift
      exact leftEq.symm.trans (old.trans rightEq)
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box oldMember

mutual
  theorem Expr.anchorDeep_idempotent (term : Expr d) (chart : Profile d) :
      (term.anchorDeep chart).anchorDeep chart = term.anchorDeep chart :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.anchorDeep, cap.anchorDeep_idempotent, rows.anchorDeep_idempotent]
  termination_by structural term

  theorem Rows.anchorDeep_idempotent (rows : Rows d) (chart : Profile d) :
      (rows.anchorDeep chart).anchorDeep chart = rows.anchorDeep chart :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.anchorDeep, anchorGuard_idempotent, line.anchorDeep_idempotent, tail.anchorDeep_idempotent]
  termination_by structural rows
end

theorem SystemTyped.anchorDeep_reindex {source : Profile d} {term : Expr d}
    (typed : SystemTyped term) (sub : CubeSub d e) {target : Profile e}
    (image : SimpleFunctions.ChartImage sub source target) :
    SystemEq target ((term.anchorDeep source).reindex sub) ((term.reindex sub).anchorDeep target) :=
  ((typed.anchorDeep_equivalent source).reindex sub image).symm.trans
    ((systemTyped_reindex term typed sub).anchorDeep_equivalent target)

namespace DeepConfluenceExamples

private def ambient : Profile 2 := [(0, false)]
private def weakGuard : Profile 2 := [(1, false)]
private def strongGuard : Profile 2 := ambient ++ weakGuard
private def selected : Expr 3 := .atom (.loop (.join (.literal 1 true) (.literal 0 true)))
private def line : Expr 3 :=
  .hcomp selected (.cons [(1, false), (0, false)] (.atom .base)
    (.cons [(2, false)] (selected.reindex CubeSub.weaken) .empty))
private def cap : Expr 2 := line.endpoint false
private def free : Expr 2 := .hcomp cap (.cons strongGuard line .empty)
private def blocked : Expr 2 := .hcomp cap (.cons weakGuard line .empty)
private def done : Expr 2 := .hcomp (.atom .base) (.cons strongGuard selected .empty)
private def source : Expr 2 :=
  .hcomp free (.cons ambient (free.reindex CubeSub.weaken)
    (.cons ambient (blocked.reindex CubeSub.weaken) .empty))

private theorem sourceTyped : SystemTyped source := by unfold SystemTyped; decide +kernel
private theorem freeTyped : SystemTyped free := by unfold SystemTyped; decide +kernel
private theorem blockedTyped : SystemTyped blocked := by unfold SystemTyped; decide +kernel
private theorem doneTyped : SystemTyped done := by unfold SystemTyped; decide +kernel

private theorem toFree : TypedEdit .synchronous ambient source free := by
  refine ⟨⟨.contract (.full (wall := (ambient, free.reindex CubeSub.weaken)) ?_ ?_), ?_⟩,
    sourceTyped, freeTyped⟩
  · exact List.mem_cons_self
  · exact fun _ member => member
  · decide

private theorem toBlocked : TypedEdit .synchronous ambient source blocked := by
  refine ⟨⟨.contract (.full (wall := (ambient, blocked.reindex CubeSub.weaken)) ?_ ?_), ?_⟩,
    sourceTyped, blockedTyped⟩
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact fun _ member => member
  · decide

private theorem finishFree : TypedEdit .synchronous ambient free done := by
  refine ⟨⟨.hcomp (.contract (.full (wall := (ambient, .atom .base)) ?_ ?_))
      (.cons strongGuard (.contract (.full (wall := ([(2, false)], selected.reindex CubeSub.weaken)) ?_ ?_))
        .empty), ?_⟩, freeTyped, doneTyped⟩
  · exact List.mem_cons_self
  · exact fun _ member => member
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact (BoundSides.coversB_iff _ _).mp rfl
  · decide

private theorem blockedNormal : DeepChartNormal ambient blocked :=
  (deepChartNormal_iff toBlocked.2.2).mpr
    ⟨synchronousNormal_of_empty (by decide +kernel), rfl⟩

private theorem doneNormal : DeepChartNormal ambient done :=
  (deepChartNormal_iff finishFree.2.2).mpr
    ⟨synchronousNormal_of_empty (by decide +kernel), rfl⟩

private theorem freeBlockedEq : SystemEq ambient free blocked :=
  (checkSystemEq_iff _ _ _).mp (by decide +kernel)

private theorem resultsDiffer : ¬ SystemEq ambient done blocked := by
  intro same
  have test := (checkSystemEq_iff _ _ _).mpr same
  have refused : checkSystemEq ambient done blocked = false := by decide +kernel
  rw [refused] at test
  cases test

/-- Redundant guard equations invisible on the ambient chart can still
    block synchronous reduction: typing uses the full original guard. -/
theorem deep_not_confluent_modulo :
    ∃ (chart : Profile 2) (source left right : Expr 2),
      SystemTyped source ∧ source.pruneDeep chart = source ∧
      DeepChartEditPath chart source left ∧ DeepChartEditPath chart source right ∧
      DeepChartNormal chart left ∧ DeepChartNormal chart right ∧ ¬ SystemEq chart left right :=
  ⟨ambient, source, done, blocked, toFree.2.1, by decide +kernel,
    .more (.synchronous toFree) (.single (.synchronous finishFree)), .single (.synchronous toBlocked),
    doneNormal, blockedNormal, resultsDiffer⟩

theorem deep_step_fails_weak_matching :
    ∃ (chart : Profile 2) (before after other : Expr 2),
      SystemTyped before ∧ SystemTyped after ∧ SystemTyped other ∧
      before.pruneDeep chart = before ∧ after.pruneDeep chart = after ∧ other.pruneDeep chart = other ∧
      SystemEq chart before other ∧ DeepChartEdit chart before after ∧
      ¬ ∃ next, DeepChartEditPath chart other next ∧ SystemEq chart after next := by
  refine ⟨ambient, free, done, blocked, finishFree.2.1, finishFree.2.2, toBlocked.2.2,
    rfl, rfl, rfl, freeBlockedEq, .synchronous finishFree, ?_⟩
  rintro ⟨next, path, equal⟩
  exact resultsDiffer (path.eq_of_normal blockedNormal ▸ equal)

private theorem anchored_repair :
    TypedEdit .synchronous ambient (blocked.anchorDeep ambient) (done.anchorDeep ambient) :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

/-- Carrying the ambient equation into the written guard admits the
    blocked synchronized update while preserving global typing. -/
theorem anchoring_resolves_this_peak :
    ∃ (chart : Profile 2) (left right : Expr 2),
      SystemTyped left ∧ SystemTyped right ∧
      DeepChartNormal chart left ∧ DeepChartNormal chart right ∧ ¬ SystemEq chart left right ∧
      DeepChartEditPath chart (right.anchorDeep chart) (left.anchorDeep chart) :=
  ⟨ambient, done, blocked, doneTyped, blockedTyped, doneNormal, blockedNormal, resultsDiffer,
    .single (.synchronous anchored_repair)⟩

#guard checkSystemTyped source
#guard source.pruneDeep ambient == source
#guard checkSystemEq ambient free blocked
#guard !(checkSystemEq ambient done blocked)
#guard (rawSynchronousCandidates ambient blocked).contains (.hcomp (.atom .base) (.cons weakGuard selected .empty))
#guard (typedEditCandidates .synchronous ambient blocked).isEmpty
#guard (typedEditCandidates .synchronous ambient free).contains done
#guard blocked.anchorDeep ambient == free.anchorDeep ambient
#guard (typedEditCandidates .synchronous ambient (blocked.anchorDeep ambient)).contains (done.anchorDeep ambient)

end DeepConfluenceExamples

end NatCubical.DependentVectors.RecursiveCircle
