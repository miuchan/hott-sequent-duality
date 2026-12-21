import CubicalRecursiveCircleHereditaryFrames
import CubicalRecursiveCircleAnchoredSimulation

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile liftProfile pullCube)
open SimpleFunctions (ChartImage ReductionPath)

abbrev RawSyncPath (chart : Profile d) := ReductionPath (RawSync chart)

theorem HereditaryPath.toRawSync {chart : Profile d} {left right : Expr d}
    (path : HereditaryPath chart left right) : RawSyncPath chart left right := by
  induction path with
  | refl => exact .refl _
  | more step _ rest => exact .more (.contract step) rest

inductive RowTraces : {d : Nat} → Profile d → Rows d → Rows d → Prop
  | empty {chart : Profile d} : RowTraces chart .empty .empty
  | cons {chart : Profile d} (face : Profile d)
      (line : RawSyncPath (liftProfile (chart ++ face)) leftLine rightLine)
      (rest : RowTraces chart leftRows rightRows) :
      RowTraces chart (.cons face leftLine leftRows) (.cons face rightLine rightRows)

theorem RowTraces.refl (chart : Profile d) (rows : Rows d) : RowTraces chart rows rows :=
  match rows with
  | .empty => .empty
  | .cons face line tail => .cons face (.refl line) (.refl chart tail)
termination_by structural rows

theorem RowTraces.trans {chart : Profile d} {left middle right : Rows d}
    (first : RowTraces chart left middle) (next : RowTraces chart middle right) : RowTraces chart left right :=
  match first, next with
  | .empty, .empty => .empty
  | .cons face one tail, .cons _ two rest => .cons face (one.trans two) (tail.trans rest)
termination_by structural first

theorem RawRowsSync.toTraces {chart : Profile d} {left right : Rows d}
    (step : RawRowsSync chart left right) : RowTraces chart left right :=
  match step with
  | .empty => .empty
  | .cons face step tail => .cons face (.more step (.refl _)) tail.toTraces
termination_by structural step

theorem RowTraces.originalLine {chart : Profile d} {left right : Rows d}
    (traces : RowTraces chart left right) (row : Profile d × Expr (d+1))
    (member : row ∈ right.entries) :
    ∃ original, (row.1, original) ∈ left.entries ∧ RawSyncPath (liftProfile (chart ++ row.1)) original row.2 :=
  match traces with
  | .empty => nomatch member
  | .cons face line tail => by
    simp only [Rows.entries, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨_, List.mem_cons_self, line⟩
    · obtain ⟨old, oldMember, trace⟩ := tail.originalLine row member
      exact ⟨old, List.mem_cons_of_mem _ oldMember, trace⟩
termination_by structural traces

theorem rawSyncPath_reindex {source : Profile d} {left right : Expr d}
    (path : RawSyncPath source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : RawSyncPath target (left.reindex sub) (right.reindex sub) := by
  induction path with
  | refl => exact .refl _
  | more edit _ rest => exact .more (edit.reindex sub forced) rest

private theorem activeEndChart {chart face : Profile d} (active : Covers chart face) :
    ChartImage (CubeSub.close true) (liftProfile (chart ++ face)) chart := by
  refine ⟨chart ++ face, ?_, ?_⟩
  · rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic, BoundSides.pull_close_liftProfile]
    exact List.mem_cons_self
  · intro literal member
    exact (List.mem_append.mp member).elim id (active literal)

/-- An open box either retains its root throughout the trace, or the
    full-side commitment can be made on the original box. Subsequent
    edits to that side are read through the actual upper restriction. -/
theorem rawSyncPath_box_cases {chart : Profile d} {cap right : Expr d} {rows : Rows d}
    (path : RawSyncPath chart (.hcomp cap rows) right) :
    (∃ row ∈ rows.entries, Covers chart row.1 ∧ RawSyncPath chart (row.2.endpoint true) right) ∨
      ∃ nextCap nextRows, right = .hcomp nextCap nextRows ∧
        RawSyncPath chart cap nextCap ∧ RowTraces chart rows nextRows := by
  suffices general : ∀ {left right : Expr d}, RawSyncPath chart left right →
      ∀ cap rows, left = .hcomp cap rows →
        (∃ row ∈ rows.entries, Covers chart row.1 ∧ RawSyncPath chart (row.2.endpoint true) right) ∨
          ∃ nextCap nextRows, right = .hcomp nextCap nextRows ∧
            RawSyncPath chart cap nextCap ∧ RowTraces chart rows nextRows from
    general path cap rows rfl
  intro left right path
  induction path with
  | refl =>
    intro cap rows eq
    subst eq
    exact .inr ⟨cap, rows, rfl, .refl _, .refl _ _⟩
  | more move tail ih =>
    intro cap rows eq
    subst eq
    rcases boxRawCases move with ⟨row, member, visible, rfl⟩ |
      ⟨nextCap, nextRows, capStep, rowsStep, rfl⟩
    · exact .inl ⟨row, member, visible, tail⟩
    · rcases ih nextCap nextRows rfl with ⟨wall, belongs, visible, suffix⟩ |
        ⟨lastCap, lastRows, eq, caps, sides⟩
      · obtain ⟨old, member, line⟩ := rowsStep.toTraces.originalLine wall belongs
        have prior := rawSyncPath_reindex line (CubeSub.close true) (activeEndChart visible)
        exact .inl ⟨(wall.1, old), member, visible, prior.trans suffix⟩
      · exact .inr ⟨lastCap, lastRows, eq, .more capStep caps, rowsStep.toTraces.trans sides⟩

private theorem atomTrace {chart : Profile d} {first next : Expr d}
    (path : RawSyncPath chart first next) (value : CircleAtom d) (source : first = .atom value) :
    ∃ result, next = .atom result ∧ ContextualEquation chart (.atom value) (.atom result) := by
  induction path generalizing value with
  | refl =>
    refine ⟨value, source, .root (.extensional (systemTyped_atom _) (systemTyped_atom _) ?_)⟩
    exact systemEq_refl _ _ (systemTyped_atom _)
  | more move tail ih =>
    subst source
    cases move with
    | keep => exact ih _ rfl
    | contract move =>
      cases move with
      | atomic changed =>
        obtain ⟨result, equality, after⟩ := ih _ rfl
        exact ⟨result, equality, (ContextualEquation.root (HeadStep.atomic changed).toEquation).trans after⟩

private theorem RowTraces.compareCommon {chart : Profile d} {first next common : Rows d}
    (left : RowTraces chart first common) (right : RowTraces chart next common)
    (compare : ∀ (face : Profile d) (a b endLine : Expr (d+1)),
      (face, a) ∈ first.entries → (face, b) ∈ next.entries →
      RawSyncPath (liftProfile (chart ++ face)) a endLine →
      RawSyncPath (liftProfile (chart ++ face)) b endLine → ContextualEquation (liftProfile (chart ++ face)) a b) :
    ContextualRowsEquation chart first next :=
  match left, right with
  | .empty, .empty => .empty
  | .cons face a aTail, .cons _ b bTail =>
    .cons face (compare face _ _ _ List.mem_cons_self List.mem_cons_self a b)
      (aTail.compareCommon bTail (fun guard firstLine nextLine final firstMem nextMem one two =>
        compare guard firstLine nextLine final (List.mem_cons_of_mem _ firstMem) (List.mem_cons_of_mem _ nextMem) one two))
termination_by structural left

/-- Literal joining through arbitrary relative intermediates is
    conservative between strictly typed endpoints. The proof commits to
    any eventual full-side choice at its original strictly typed root. -/
theorem rawSyncJoin_contextual {chart : Profile d} {left right common : Expr d}
    (first : RawSyncPath chart left common) (next : RawSyncPath chart right common)
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    ContextualEquation chart left right :=
  match left, right with
  | .atom a, .atom b => by
    obtain ⟨aResult, aEq, one⟩ := atomTrace first a rfl
    obtain ⟨bResult, bEq, two⟩ := atomTrace next b rfl
    have same := Expr.atom.inj (aEq.symm.trans bEq)
    subst bResult
    exact one.trans two.symm
  | .atom a, .hcomp b bRows => by
    rcases rawSyncPath_box_cases next with ⟨row, member, covers, trace⟩ | ⟨_, _, final, _, _⟩
    · let typed := ((systemTyped_hcomp_iff b bRows).mp rightTyped).1.2 row member
      exact (rawSyncJoin_contextual first trace leftTyped typed.1.2.2).trans (ContextualEquation.root (.full rightTyped member covers)).symm
    · obtain ⟨_, shape, _⟩ := atomTrace first a rfl
      rw [final] at shape
      cases shape
  | .hcomp a aRows, .atom b => by
    rcases rawSyncPath_box_cases first with ⟨row, member, covers, trace⟩ | ⟨_, _, final, _, _⟩
    · let typed := ((systemTyped_hcomp_iff a aRows).mp leftTyped).1.2 row member
      exact (ContextualEquation.root (.full leftTyped member covers)).trans (rawSyncJoin_contextual trace next typed.1.2.2 rightTyped)
    · obtain ⟨_, shape, _⟩ := atomTrace next b rfl
      rw [final] at shape
      cases shape
  | .hcomp a aRows, .hcomp b bRows => by
    rcases rawSyncPath_box_cases first with ⟨row, member, covers, trace⟩ |
      ⟨aCap, aFinal, aEq, aTrace, aSide⟩
    · let typed := ((systemTyped_hcomp_iff a aRows).mp leftTyped).1.2 row member
      exact (ContextualEquation.root (.full leftTyped member covers)).trans (rawSyncJoin_contextual trace next typed.1.2.2 rightTyped)
    · rcases rawSyncPath_box_cases next with ⟨row, member, covers, trace⟩ |
        ⟨bCap, bFinal, bEq, bTrace, bSide⟩
      · let typed := ((systemTyped_hcomp_iff b bRows).mp rightTyped).1.2 row member
        exact (rawSyncJoin_contextual first trace leftTyped typed.1.2.2).trans (ContextualEquation.root (.full rightTyped member covers)).symm
      · obtain ⟨capEq, rowsEq⟩ := Expr.hcomp.inj (aEq.symm.trans bEq)
        subst bCap bFinal
        let aData := (systemTyped_hcomp_iff a aRows).mp leftTyped
        let bData := (systemTyped_hcomp_iff b bRows).mp rightTyped
        refine .hcomp leftTyped rightTyped (rawSyncJoin_contextual aTrace bTrace aData.1.1 bData.1.1) ?_
        exact aSide.compareCommon bSide (fun face x y out xMember yMember xTrace yTrace =>
          rawSyncJoin_contextual xTrace yTrace (aData.1.2 (face, x) xMember).1.1 (bData.1.2 (face, y) yMember).1.1)
termination_by left.height + right.height
decreasing_by
  all_goals first
    | exact Nat.add_lt_add_left (endpoint_lt_box (cap := b) member true) _
    | exact Nat.add_lt_add_right (endpoint_lt_box (cap := a) member true) _
    | exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.le_succ_of_le (Nat.le_max_left _ _))
    | exact Nat.add_lt_add_of_lt_of_le (line_lt_box xMember) (Nat.le_of_lt (line_lt_box yMember))

theorem hereditaryPath_strict {chart : Profile d} {left right : Expr d}
    (path : HereditaryPath chart left right) (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    ContextualEquation chart left right :=
  rawSyncJoin_contextual path.toRawSync (.refl _) leftTyped rightTyped

/-- A common certified readback reflects an equation of the original
    strict calculus even if the common raw normal form is relative. -/
theorem hereditaryNormalForm_strict {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (same : hereditaryNormalForm chart left = hereditaryNormalForm chart right) :
    ContextualEquation chart left right :=
  rawSyncJoin_contextual (hereditaryNormalForm_spec chart left).1.toRawSync
    (same.symm ▸ (hereditaryNormalForm_spec chart right).1.toRawSync) leftTyped rightTyped

private theorem closedProfile (profile : Profile 0) : profile = [] := by
  cases profile with
  | nil => rfl
  | cons entry _ => exact Fin.elim0 entry.1

theorem hereditaryClosedNormal_shape (term : Expr 0) (normal : HereditaryNormal [] term) :
    term = closedTower term.closedDepth ∧ SystemTyped term :=
  match term with
  | .atom .base => ⟨by simp [Expr.closedDepth, closedTower], systemTyped_atom _⟩
  | .atom (.loop dimension) => by
    have changed : (CircleAtom.loop dimension).observe [] ≠ .loop dimension := by
      rw [closed_loop_observe dimension]
      intro impossible
      cases impossible
    exact (normal _ (.atomic changed)).elim
  | .hcomp cap .empty => by
    have capNormal : HereditaryNormal [] cap := fun _ move => normal _ (.cap move)
    obtain ⟨shape, typed⟩ := hereditaryClosedNormal_shape cap capNormal
    refine ⟨?_, (systemTyped_hcomp_iff cap .empty).mpr ⟨⟨typed, ?_⟩, ?_⟩⟩
    · simpa only [Expr.closedDepth, closedTower] using congrArg (Expr.hcomp · .empty) shape
    · intro row member
      exact nomatch member
    · intro row member
      exact nomatch member
  | .hcomp cap (.cons face line tail) => by
    have full : Covers ([] : Profile 0) face := by
      rw [closedProfile face]
      exact BoundSides.covers_empty _
    exact (normal _ (.full (wall := (face, line)) List.mem_cons_self full)).elim
termination_by term.height
decreasing_by exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

/-- In dimension zero every contextual reduction branch from an
    original strictly typed source has a common literal raw normal form,
    even when intermediate global structural tests fail. -/
theorem hereditaryClosedConfluence {source left right : Expr 0} (typed : SystemTyped source)
    (first : HereditaryPath [] source left) (next : HereditaryPath [] source right) :
    ∃ common, HereditaryPath [] left common ∧ HereditaryPath [] right common := by
  let finishLeft := hereditaryNormalForm_spec [] left
  let finishRight := hereditaryNormalForm_spec [] right
  have leftShape := hereditaryClosedNormal_shape _ finishLeft.2
  have rightShape := hereditaryClosedNormal_shape _ finishRight.2
  have leftEq := hereditaryPath_strict (first.trans finishLeft.1) typed leftShape.2
  have rightEq := hereditaryPath_strict (next.trans finishRight.1) typed rightShape.2
  have depth := leftEq.closedDepth_eq.symm.trans rightEq.closedDepth_eq
  have same := leftShape.1.trans ((congrArg closedTower depth).trans rightShape.1.symm)
  exact ⟨_, finishLeft.1, same.symm ▸ finishRight.1⟩

/-- Exhaust the raw contextual reduction tree without filtering out
    relative intermediate terms. -/
def hereditaryNormalForms (chart : Profile d) (term : Expr d) : List (Expr d) :=
  let candidates := rawContextCandidates chart term
  if candidates.isEmpty then [term]
  else candidates.attach.flatMap (fun next => hereditaryNormalForms chart next.val)
termination_by term.contextWeight
decreasing_by exact ((mem_rawContextCandidates_iff _ _ _).mp next.property).decreases

private theorem hereditaryPath_cases {chart : Profile d} {left right : Expr d}
    (path : HereditaryPath chart left right) :
    left = right ∨ ∃ between, RawContextStep chart left between ∧ HereditaryPath chart between right := by
  cases path with
  | refl => exact .inl rfl
  | more move remaining => exact .inr ⟨_, move, remaining⟩

theorem mem_hereditaryNormalForms_iff (chart : Profile d) (term result : Expr d) :
    result ∈ hereditaryNormalForms chart term ↔ HereditaryPath chart term result ∧ HereditaryNormal chart result := by
  rw [hereditaryNormalForms.eq_def]
  dsimp only
  cases noMoves : (rawContextCandidates chart term).isEmpty with
  | true =>
    have normal : HereditaryNormal chart term := by
      intro next move
      have member := (mem_rawContextCandidates_iff _ _ _).mpr move
      rw [List.isEmpty_iff.mp noMoves] at member
      exact nomatch member
    simp only [ite_true, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.refl _, normal⟩
    · rintro ⟨path, _⟩
      cases path with
      | refl => rfl
      | more move _ => exact (normal _ move).elim
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.mem_flatMap]
    constructor
    · rintro ⟨next, _, belongs⟩
      have move := (mem_rawContextCandidates_iff _ _ _).mp next.property
      obtain ⟨path, normal⟩ := (mem_hereditaryNormalForms_iff chart next.val result).mp belongs
      exact ⟨.more move path, normal⟩
    · rintro ⟨path, normal⟩
      rcases hereditaryPath_cases path with same | ⟨next, move, remaining⟩
      · subst result
        obtain ⟨next, belongs⟩ := List.isEmpty_eq_false_iff_exists_mem.mp noMoves
        exact (normal next ((mem_rawContextCandidates_iff _ _ _).mp belongs)).elim
      · have belongs := (mem_rawContextCandidates_iff _ _ _).mpr move
        exact ⟨⟨next, belongs⟩, List.mem_attach _ _,
          (mem_hereditaryNormalForms_iff chart next result).mpr ⟨remaining, normal⟩⟩
termination_by term.contextWeight
decreasing_by all_goals exact move.decreases

/-- The exact common-reduct test. Equality here is literal raw equality,
    so it can be reflected back to the original contextual judgement. -/
def checkHereditaryJoin (chart : Profile d) (left right : Expr d) : Bool :=
  (hereditaryNormalForms chart left).any (fun value =>
    (hereditaryNormalForms chart right).any (fun other => decide (value = other)))

theorem checkHereditaryJoin_iff (chart : Profile d) (left right : Expr d) :
    checkHereditaryJoin chart left right = true ↔
      ∃ common, HereditaryPath chart left common ∧ HereditaryPath chart right common := by
  simp only [checkHereditaryJoin, List.any_eq_true, decide_eq_true_eq, mem_hereditaryNormalForms_iff]
  constructor
  · rintro ⟨result, ⟨leftPath, _⟩, other, ⟨rightPath, _⟩, rfl⟩
    exact ⟨result, leftPath, rightPath⟩
  · rintro ⟨common, first, next⟩
    obtain ⟨towardNormal, normal⟩ := hereditaryNormalForm_spec chart common
    exact ⟨_, ⟨first.trans towardNormal, normal⟩, _, ⟨next.trans towardNormal, normal⟩, rfl⟩

theorem checkHereditaryJoin_strict {chart : Profile d} {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (accepted : checkHereditaryJoin chart left right = true) :
    ContextualEquation chart left right := by
  obtain ⟨_, first, next⟩ := (checkHereditaryJoin_iff _ _ _).mp accepted
  exact rawSyncJoin_contextual first.toRawSync next.toRawSync leftTyped rightTyped

mutual
  /-- Parallel edits factor into ordinary context steps. Every
      intermediate satisfies hereditary typing when the source does. -/
  theorem RawSync.toHereditaryPath {chart : Profile d} {left right : Expr d}
      (move : RawSync chart left right) : HereditaryPath chart left right :=
    match move with
    | .keep _ => .refl _
    | .contract step => .single step
    | .hcomp (firstRows := rows) (nextCap := cap) caps sides =>
      (caps.toHereditaryPath.lift (Expr.hcomp · rows) (fun move => .single (.cap move))).trans
        (sides.toRawRowPath.lift (Expr.hcomp cap) (fun move => .single (.rows move)))
  termination_by structural move

  theorem RawRowsSync.toRawRowPath {chart : Profile d} {left right : Rows d}
      (move : RawRowsSync chart left right) : ReductionPath (RawRowStep chart) left right :=
    match move with
    | .empty => .refl _
    | .cons (firstTail := tail) (nextLine := line) face earlier rest =>
      (earlier.toHereditaryPath.lift (fun line => Rows.cons face line tail) (fun move => .single (.line face move))).trans
        (rest.toRawRowPath.lift (Rows.cons face line) (fun move => .single (.tail face move)))
  termination_by structural move
end

theorem rawSyncPath_toHereditary {chart : Profile d} {left right : Expr d}
    (path : RawSyncPath chart left right) : HereditaryPath chart left right := by
  induction path with
  | refl => exact .refl _
  | more move _ rest => exact move.toHereditaryPath.trans rest

/-- A signed De Morgan substitution may replicate a row edit. The
    parallel substitution law followed by serialization still gives
    an ordinary directed reduction path at the reindexed chart. -/
theorem hereditaryPath_reindex {source : Profile d} {left right : Expr d}
    (path : HereditaryPath source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) :
    HereditaryPath target (left.reindex sub) (right.reindex sub) :=
  rawSyncPath_toHereditary (rawSyncPath_reindex path.toRawSync sub forced)

theorem checkHereditaryJoin_parallel_iff (chart : Profile d) (left right : Expr d) :
    checkHereditaryJoin chart left right = true ↔
      ∃ common, RawSyncPath chart left common ∧ RawSyncPath chart right common := by
  constructor
  · intro accepts
    obtain ⟨common, first, next⟩ := (checkHereditaryJoin_iff chart left right).mp accepts
    exact ⟨common, first.toRawSync, next.toRawSync⟩
  · rintro ⟨common, first, next⟩
    exact (checkHereditaryJoin_iff chart left right).mpr
      ⟨common, rawSyncPath_toHereditary first, rawSyncPath_toHereditary next⟩

end NatCubical.DependentVectors.RecursiveCircle
