import CubicalRecursiveCircleDeepConfluenceObstruction

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (CubeSub Profile)
open SimpleFunctions (ReductionPath)

mutual
  theorem Expr.anchorDeep_weight (term : Expr d) (chart : Profile d) :
      (term.anchorDeep chart).contextWeight = term.contextWeight :=
    match term with
    | .atom value => rfl
    | .hcomp cap rows => by
      simp only [Expr.anchorDeep, Expr.contextWeight, cap.anchorDeep_weight, rows.anchorDeep_weight]
  termination_by structural term

  theorem Rows.anchorDeep_weight (rows : Rows d) (chart : Profile d) :
      (rows.anchorDeep chart).contextWeight = rows.contextWeight :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.anchorDeep, Rows.contextWeight, line.anchorDeep_weight, tail.anchorDeep_weight]
  termination_by structural rows
end

/-- A genuine edit, with all surviving guards then anchored in their
    current scope. Anchoring itself adds no reduction step. -/
inductive ReanchoredStep (chart : Profile d) : Expr d → Expr d → Prop
  | edit {first middle : Expr d} (step : DeepChartEdit chart first middle) :
      ReanchoredStep chart first (middle.anchorDeep chart)

theorem ReanchoredStep.decreases {chart : Profile d} {first next : Expr d}
    (step : ReanchoredStep chart first next) : next.contextWeight < first.contextWeight := by
  cases step with
  | edit move => simpa only [Expr.anchorDeep_weight] using move.decreases

theorem reanchoredStep_wellFounded (chart : Profile d) :
    WellFounded (fun next first => ReanchoredStep chart first next) :=
  Subrelation.wf (fun move => move.decreases) (measure Expr.contextWeight).wf

private theorem DeepChartEdit.endsTyped {chart : Profile d} {first next : Expr d}
    (step : DeepChartEdit chart first next) : SystemTyped first ∧ SystemTyped next := by
  cases step with
  | synchronous move => exact move.2
  | prune typed _ => exact ⟨typed, typed.pruneDeep_typed chart⟩

theorem ReanchoredStep.typed {chart : Profile d} {first next : Expr d}
    (step : ReanchoredStep chart first next) : SystemTyped first ∧ SystemTyped next := by
  cases step with
  | edit move => exact ⟨move.endsTyped.1, move.endsTyped.2.anchorDeep_typed chart⟩

theorem ReanchoredStep.equation {chart : Profile d} {first next : Expr d}
    (step : ReanchoredStep chart first next) : ContextualEquation chart first next := by
  cases step with
  | edit move =>
    have typed := move.endsTyped.2
    exact move.equation.trans (.root (.extensional typed (typed.anchorDeep_typed chart)
      (typed.anchorDeep_equivalent chart)))

theorem ReanchoredStep.target_anchored {chart : Profile d} {first next : Expr d}
    (step : ReanchoredStep chart first next) : next.anchorDeep chart = next := by
  cases step with
  | edit _ => exact Expr.anchorDeep_idempotent _ chart

abbrev ReanchoredPath (chart : Profile d) := ReductionPath (ReanchoredStep chart)

theorem reanchoredPath_target_anchored {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) (anchored : first.anchorDeep chart = first) :
    next.anchorDeep chart = next := by
  induction path with
  | refl => exact anchored
  | more move _ ih => exact ih move.target_anchored

theorem reanchoredPath_target_typed {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) (typed : SystemTyped first) : SystemTyped next := by
  induction path with
  | refl => exact typed
  | more move _ ih => exact ih move.typed.2

def ReanchoredNormal (chart : Profile d) (term : Expr d) : Prop :=
  ∀ next, ¬ ReanchoredStep chart term next

theorem reanchoredNormal_iff (chart : Profile d) (term : Expr d) :
    ReanchoredNormal chart term ↔ DeepChartNormal chart term := by
  constructor
  · exact fun normal _ move => normal _ (.edit move)
  · intro normal next move
    cases move with
    | edit step => exact normal _ step

private def deepEditCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
  (if checkSystemTyped term && decide (term ≠ term.pruneDeep chart) then [term.pruneDeep chart] else []) ++
    typedEditCandidates .synchronous chart term

private theorem mem_deepEditCandidates_iff (chart : Profile d) (term next : Expr d) :
    next ∈ deepEditCandidates chart term ↔ DeepChartEdit chart term next := by
  simp only [deepEditCandidates, List.mem_append, mem_typedEditCandidates_iff]
  constructor
  · rintro (pruned | edited)
    · split at pruned
      · rename_i checked
        simp only [Bool.and_eq_true] at checked
        obtain ⟨typed, changed⟩ := checked
        have eq := List.mem_singleton.mp pruned
        exact eq.symm ▸ DeepChartEdit.prune typed (of_decide_eq_true changed)
      · exact nomatch pruned
    · exact .synchronous edited
  · intro move
    cases move with
    | synchronous edited => exact .inr edited
    | prune typed changed =>
      have checked : (checkSystemTyped term && decide (term ≠ term.pruneDeep chart)) = true := by
        simp only [Bool.and_eq_true]
        exact ⟨typed, decide_eq_true changed⟩
      exact .inl (by rw [ite_eq_left checked]; exact List.mem_cons_self)

def reanchoredCandidates (chart : Profile d) (term : Expr d) : List (Expr d) :=
  ((deepEditCandidates chart term).map (Expr.anchorDeep chart)).eraseDups

theorem mem_reanchoredCandidates_iff (chart : Profile d) (term next : Expr d) :
    next ∈ reanchoredCandidates chart term ↔ ReanchoredStep chart term next := by
  simp only [reanchoredCandidates, List.mem_eraseDups, List.mem_map, mem_deepEditCandidates_iff]
  constructor
  · rintro ⟨_, move, rfl⟩
    exact .edit move
  · intro step
    cases step with
    | edit move => exact ⟨_, move, rfl⟩

/-- Exhaust the finite, strictly descending reduction tree. -/
def reanchoredNormalForms (chart : Profile d) (term : Expr d) : List (Expr d) :=
  let candidates := reanchoredCandidates chart term
  if candidates.isEmpty then [term]
  else candidates.attach.flatMap (fun next => reanchoredNormalForms chart next.val)
termination_by term.contextWeight
decreasing_by exact ((mem_reanchoredCandidates_iff _ _ _).mp next.property).decreases

private theorem pathCases {chart : Profile d} {first last : Expr d} (path : ReanchoredPath chart first last) :
    first = last ∨ ∃ between, ReanchoredStep chart first between ∧ ReanchoredPath chart between last := by
  cases path with
  | refl => exact .inl rfl
  | more move rest => exact .inr ⟨_, move, rest⟩

theorem mem_reanchoredNormalForms_iff (chart : Profile d) (term result : Expr d) :
    result ∈ reanchoredNormalForms chart term ↔ ReanchoredPath chart term result ∧ ReanchoredNormal chart result := by
  rw [reanchoredNormalForms.eq_def]
  dsimp only
  cases noCandidates : (reanchoredCandidates chart term).isEmpty with
  | true =>
    have normal : ReanchoredNormal chart term := by
      intro next move
      have member := (mem_reanchoredCandidates_iff _ _ _).mpr move
      rw [List.isEmpty_iff.mp noCandidates] at member
      exact nomatch member
    simp only [ite_true, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.refl _, normal⟩
    · rintro ⟨path, _⟩
      exact (path.eq_of_normal normal).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.mem_flatMap]
    constructor
    · rintro ⟨next, _, reached⟩
      have move := (mem_reanchoredCandidates_iff _ _ _).mp next.property
      obtain ⟨path, normal⟩ := (mem_reanchoredNormalForms_iff chart next.val result).mp reached
      exact ⟨.more move path, normal⟩
    · rintro ⟨path, normal⟩
      rcases pathCases path with same | ⟨next, move, remaining⟩
      · subst result
        obtain ⟨next, member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp noCandidates
        exact (normal next ((mem_reanchoredCandidates_iff _ _ _).mp member)).elim
      · have member := (mem_reanchoredCandidates_iff _ _ _).mpr move
        exact ⟨⟨next, member⟩, List.mem_attach _ _,
          (mem_reanchoredNormalForms_iff chart next result).mpr ⟨remaining, normal⟩⟩
termination_by term.contextWeight
decreasing_by
  all_goals exact move.decreases

theorem reanchoredNormalForms_nonempty (chart : Profile d) (term : Expr d) :
    ∃ result, result ∈ reanchoredNormalForms chart term := by
  rw [reanchoredNormalForms.eq_def]
  dsimp only
  cases noCandidates : (reanchoredCandidates chart term).isEmpty with
  | true => exact ⟨term, by simp⟩
  | false =>
    obtain ⟨next, member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp noCandidates
    have smaller := ((mem_reanchoredCandidates_iff _ _ _).mp member).decreases
    obtain ⟨result, reached⟩ := reanchoredNormalForms_nonempty chart next
    exact ⟨result, by
      simp only [Bool.false_eq_true, ite_false, List.mem_flatMap]
      exact ⟨⟨next, member⟩, List.mem_attach _ _, reached⟩⟩
termination_by term.contextWeight
decreasing_by exact smaller

def reanchoredNormalForm (chart : Profile d) (term : Expr d) : Expr d :=
  (reanchoredNormalForms chart term).head (fun nil => by
    obtain ⟨result, member⟩ := reanchoredNormalForms_nonempty chart term
    rw [nil] at member
    exact nomatch member)

theorem reanchoredNormalForm_spec (chart : Profile d) (term : Expr d) :
    ReanchoredPath chart term (reanchoredNormalForm chart term) ∧
      ReanchoredNormal chart (reanchoredNormalForm chart term) :=
  (mem_reanchoredNormalForms_iff _ _ _).mp (List.head_mem _)

/-- Local statement at a fixed source. The two branches may finish
    at different presentations of the same extensional system. -/
def ReanchoredJoinAt (chart : Profile d) (term : Expr d) : Prop :=
  ∀ left right, ReanchoredPath chart term left → ReanchoredPath chart term right →
    ∃ left' right', ReanchoredPath chart left left' ∧ ReanchoredPath chart right right' ∧ SystemEq chart left' right'

def checkReanchoredJoin (chart : Profile d) (term : Expr d) : Bool :=
  let forms := reanchoredNormalForms chart (term.anchorDeep chart)
  checkSystemTyped term && forms.all (fun left => forms.all (fun right => checkSystemEq chart left right))

theorem checkReanchoredJoin_iff (chart : Profile d) (term : Expr d) :
    checkReanchoredJoin chart term = true ↔
      SystemTyped term ∧ ReanchoredJoinAt chart (term.anchorDeep chart) := by
  simp only [checkReanchoredJoin, ReanchoredJoinAt, Bool.and_eq_true, List.all_eq_true,
    mem_reanchoredNormalForms_iff, checkSystemEq_iff, SystemTyped]
  constructor
  · rintro ⟨typed, comparisons⟩
    refine ⟨typed, ?_⟩
    intro left right reachesLeft reachesRight
    have ⟨extendsLeft, stableLeft⟩ := reanchoredNormalForm_spec chart left
    have ⟨extendsRight, stableRight⟩ := reanchoredNormalForm_spec chart right
    exact ⟨_, _, extendsLeft, extendsRight,
      comparisons _ ⟨reachesLeft.trans extendsLeft, stableLeft⟩ _ ⟨reachesRight.trans extendsRight, stableRight⟩⟩
  · rintro ⟨typed, joins⟩
    refine ⟨typed, ?_⟩
    intro left first right next
    obtain ⟨left', right', movesLeft, movesRight, same⟩ := joins left right first.1 next.1
    exact (movesLeft.eq_of_normal first.2 ▸ movesRight.eq_of_normal next.2 ▸ same)

open BoundSides (Dimension liftProfile pullCube)
open SimpleFunctions (ChartImage)

private theorem profileZero (p : Profile 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons first _ => exact Fin.elim0 first.1

def Rows.closedHead : Rows 0 → Option (Expr 0)
  | .empty => none
  | .cons _ line _ => some (line.endpoint true)

def Expr.closedDepth : Expr 0 → Nat
  | .atom _ => 0
  | .hcomp tip .empty => tip.closedDepth + 1
  | .hcomp _ (.cons _ line _) => (line.endpoint true).closedDepth
termination_by term => term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact endpoint_lt_box (rows := .cons _ _ _) (branch := (_, _)) List.mem_cons_self true

private theorem emptyChartImage (sub : CubeSub d e) (chart : Profile e) : ChartImage sub [] chart :=
  ⟨[], List.mem_cons_self, BoundSides.covers_empty _⟩

private theorem systemEq_closedDepth {left right : Expr 0} (same : SystemEq [] left right) :
    left.closedDepth = right.closedDepth :=
  match same with
  | .empty wrong => (wrong (by intro _ member; cases member)).elim
  | .atom _ => by simp [Expr.closedDepth]
  | .hcomp (leftRows := l) (rightRows := r) caps extents cross => by
    cases l with
    | empty =>
      cases r with
      | empty =>
        simp only [Expr.closedDepth, systemEq_closedDepth caps]
      | cons face line tail =>
        have invalid := extents.2 (face, line) List.mem_cons_self (by rw [profileZero face]; intro _ member; cases member)
        obtain ⟨_, included, _⟩ := invalid
        exact nomatch included
    | cons face line tail =>
      cases r with
      | empty =>
        have invalid := extents.1 (face, line) List.mem_cons_self (by rw [profileZero face]; intro _ member; cases member)
        obtain ⟨_, included, _⟩ := invalid
        exact nomatch included
      | cons next after remaining =>
        have full := cross (face, line) List.mem_cons_self (next, after) List.mem_cons_self
        have empty : liftProfile (([] ++ face) ++ next) = [] := by rw [profileZero face, profileZero next]; rfl
        have equal : SystemEq [] line after := empty ▸ full
        simp only [Expr.closedDepth]
        exact systemEq_closedDepth (equal.reindex (CubeSub.close true) (emptyChartImage _ _))
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · rw [eq_of_heq (show HEq l (.cons face line tail) from ‹_›)]
    exact endpoint_lt_box (rows := .cons face line tail) (branch := (face, line)) List.mem_cons_self true

private theorem systemEquation_closedDepth {left right : Expr 0} (same : SystemEquation [] left right) :
    left.closedDepth = right.closedDepth := by
  induction same with
  | extensional _ _ eq => exact systemEq_closedDepth eq
  | @full cap rows valid wall member active =>
    cases rows with
    | empty => exact nomatch member
    | cons first line tail =>
      have ends := systemEq_upper_of_active (chart := []) (cap := cap) (rows := .cons first line tail)
        valid (left := (first, line)) List.mem_cons_self member (by rw [profileZero first]; exact BoundSides.covers_empty _) active
      rw [Expr.closedDepth]
      exact systemEq_closedDepth ends
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next

private theorem Rows.reindex_withFaces_basic (sub : BoundSides.Sub d e) (line : Expr (d+1))
    (tail : Rows d) (faces : List (Profile d)) :
    (Rows.withFaces line tail faces).reindex (CubeSub.fromBasic sub) =
      Rows.withFaces (line.reindex (CubeSub.fromBasic sub).lift) (tail.reindex (CubeSub.fromBasic sub))
        (faces.filterMap (BoundSides.pull sub)) := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
    simp only [Rows.withFaces, Rows.reindex, BoundSides.pullCube_basic, List.filterMap_cons, ih]
    cases BoundSides.pull sub face <;> rfl

mutual
  private theorem Expr.reindex_then_basic (term : Expr d) (first : CubeSub d e) (next : BoundSides.Sub e f) :
      (term.reindex first).reindex (CubeSub.fromBasic next) =
        term.reindex (first.thenDo (CubeSub.fromBasic next)) :=
    match term with
    | .atom .base => rfl
    | .atom (.loop i) => by simp [Expr.reindex, CircleAtom.reindex, Dimension.subst_compose]
    | .hcomp cap rows => by
      simp only [Expr.reindex, cap.reindex_then_basic first next, rows.reindex_then_basic first next]
  termination_by structural term

  private theorem Rows.reindex_then_basic (rows : Rows d) (first : CubeSub d e) (next : BoundSides.Sub e f) :
      (rows.reindex first).reindex (CubeSub.fromBasic next) =
        rows.reindex (first.thenDo (CubeSub.fromBasic next)) :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.reindex, Rows.reindex_withFaces_basic, BoundSides.pullCube_then_basic,
        tail.reindex_then_basic first next]
      rw [← CubeSub.fromBasic_lift, line.reindex_then_basic first.lift next.lift,
        CubeSub.fromBasic_lift, CubeSub.lift_compose]
  termination_by structural rows
end

private theorem Expr.reindex_then_close (term : Expr d) (sub : CubeSub d (e+1)) (side : Bool) :
    (term.reindex sub).endpoint side = term.reindex (sub.thenDo (CubeSub.close side)) := by
  unfold Expr.endpoint
  rw [← CubeSub.close_fromBasic]
  exact term.reindex_then_basic sub _

private theorem closedDepth_hcomp (cap : Expr 0) (rows : Rows 0) :
    (Expr.hcomp cap rows).closedDepth = (rows.closedHead.map Expr.closedDepth).getD (cap.closedDepth + 1) := by
  cases rows <;> simp [Rows.closedHead, Expr.closedDepth]

mutual
  theorem ContextualEquation.closedDepth_under_vertex {chart : Profile d} {left right : Expr d}
      (eq : ContextualEquation chart left right) (sub : CubeSub d 0) (image : ChartImage sub chart []) :
      (left.reindex sub).closedDepth = (right.reindex sub).closedDepth :=
    match eq with
    | .root root => systemEquation_closedDepth (root.reindex sub image)
    | .hcomp _ _ caps rows => by
      simp only [Expr.reindex, closedDepth_hcomp, caps.closedDepth_under_vertex sub image,
        rows.closedHead_under_vertex sub image]
    | .symm same => (same.closedDepth_under_vertex sub image).symm
    | .trans first next => (first.closedDepth_under_vertex sub image).trans (next.closedDepth_under_vertex sub image)
  termination_by structural eq

  theorem ContextualRowsEquation.closedHead_under_vertex {chart : Profile d} {left right : Rows d}
      (eq : ContextualRowsEquation chart left right) (sub : CubeSub d 0) (image : ChartImage sub chart []) :
      ((left.reindex sub).closedHead.map Expr.closedDepth) = ((right.reindex sub).closedHead.map Expr.closedDepth) :=
    match eq with
    | .empty => rfl
    | .cons face lines tail => by
      cases hit : pullCube sub face with
      | nil =>
        simp only [Rows.reindex, hit, Rows.withFaces]
        exact tail.closedHead_under_vertex sub image
      | cons pulled more =>
        have pulledIn : pulled ∈ pullCube sub face := hit.symm ▸ List.mem_cons_self
        obtain ⟨clause, inLift, covers⟩ := BoundSides.pullCube_lift_coverage sub
          (BoundSides.pullCube_append_coverage sub image pulledIn)
        have old : clause = [] := by
          simp only [profileZero pulled] at covers
          cases clause with
          | nil => rfl
          | cons head tail =>
            have impossible := covers head List.mem_cons_self
            exact nomatch impossible
        subst clause
        let closed := sub.lift.thenDo (CubeSub.close true)
        have lineImage : ChartImage closed (liftProfile (chart ++ face)) [] :=
          ⟨[], (BoundSides.pullCube_compose_member _ _ _ _).mpr ⟨[], inLift, List.mem_cons_self⟩, BoundSides.covers_empty _⟩
        simp only [Rows.reindex, hit, Rows.withFaces, Rows.closedHead, Option.map_some, Expr.reindex_then_close]
        exact congrArg some (lines.closedDepth_under_vertex closed lineImage)
  termination_by structural eq
end

private theorem pullCube_identity (face : Profile d) : pullCube CubeSub.identity face = [face] := by
  unfold pullCube
  rw [Dimension.subst_identity]
  induction face with
  | nil => rfl
  | cons first tail ih =>
    rcases first with ⟨name, side⟩
    simp [BoundSides.profileDimension, Dimension.clauses, ih]

private theorem lift_identity (d : Nat) :
    (CubeSub.identity : CubeSub d d).lift = CubeSub.identity := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

mutual
  theorem Expr.reindex_identity (term : Expr d) : term.reindex CubeSub.identity = term :=
    match term with
    | .atom .base => rfl
    | .atom (.loop value) => congrArg (fun i => Expr.atom (.loop i)) value.subst_identity
    | .hcomp cap rows => by
      simp only [Expr.reindex, cap.reindex_identity, rows.reindex_identity]
  termination_by structural term

  private theorem Rows.reindex_identity (rows : Rows d) : rows.reindex CubeSub.identity = rows :=
    match rows with
    | .empty => rfl
    | .cons face line tail => by
      simp only [Rows.reindex, lift_identity, pullCube_identity, Rows.withFaces, line.reindex_identity, tail.reindex_identity]
  termination_by structural rows
end

theorem ContextualEquation.closedDepth_eq {left right : Expr 0} (eq : ContextualEquation [] left right) :
    left.closedDepth = right.closedDepth := by
  simpa only [Expr.reindex_identity] using eq.closedDepth_under_vertex CubeSub.identity (emptyChartImage _ _)

private theorem closed_endpoint_clause (value : Dimension 0) : [] ∈ value.clauses ∨ [] ∈ value.neg.clauses := by
  have meetEmpty (first next : Dimension 0) (left : [] ∈ first.clauses) (right : [] ∈ next.clauses) :
      [] ∈ (Dimension.meet first next).clauses :=
    List.mem_flatMap.mpr ⟨[], left, List.mem_map.mpr ⟨[], right, rfl⟩⟩
  induction value with
  | top => exact .inl List.mem_cons_self
  | bottom => exact .inr List.mem_cons_self
  | literal name _ => exact Fin.elim0 name
  | meet a b left right =>
    rcases left with yesA | noA
    · rcases right with yesB | noB
      · exact .inl (meetEmpty _ _ yesA yesB)
      · exact .inr (List.mem_append_right _ noB)
    · exact .inr (List.mem_append_left _ noA)
  | join a b left right =>
    rcases left with yesA | noA
    · exact .inl (List.mem_append_left _ yesA)
    · rcases right with yesB | noB
      · exact .inl (List.mem_append_right _ yesB)
      · exact .inr (meetEmpty _ _ noA noB)

theorem closed_loop_observe (value : Dimension 0) :
    (CircleAtom.loop value).observe [] = .base := by
  rcases closed_endpoint_clause value with yes | no
  · have test := (forcesCircleEndpointB_iff [] value true).mpr ⟨[], yes, BoundSides.covers_empty _⟩
    simp [CircleAtom.observe, test, BoundSides.signed, CCHMGeometry.consistentB]
  · have test := (forcesCircleEndpointB_iff [] value false).mpr ⟨[], no, BoundSides.covers_empty _⟩
    simp [CircleAtom.observe, test, BoundSides.signed, CCHMGeometry.consistentB]

def closedTower : Nat → Expr 0
  | 0 => .atom .base
  | n+1 => .hcomp (closedTower n) .empty

private theorem emptyBox_typed {cap : Expr d} (typed : SystemTyped cap) :
    SystemTyped (.hcomp cap .empty) :=
  (systemTyped_hcomp_iff _ _).mpr ⟨⟨typed, fun _ member => nomatch member⟩, fun _ member => nomatch member⟩

private theorem DeepChartEdit.emptyCap {chart : Profile d} {left right : Expr d}
    (step : DeepChartEdit chart left right) :
    DeepChartEdit chart (.hcomp left .empty) (.hcomp right .empty) := by
  cases step with
  | synchronous move =>
    exact .synchronous ⟨⟨.hcomp move.1.1 .empty, fun equal => move.1.2 (Expr.hcomp.inj equal).1⟩,
      emptyBox_typed move.2.1, emptyBox_typed move.2.2⟩
  | prune typed changed =>
    exact .prune (emptyBox_typed typed) (fun equal => changed (Expr.hcomp.inj equal).1)

theorem reanchoredClosedNormal {term : Expr 0} (typed : SystemTyped term)
    (normal : ReanchoredNormal [] term) : term = closedTower term.closedDepth :=
  match term with
  | .atom .base => by simp [Expr.closedDepth, closedTower]
  | .atom (.loop value) => by
    have step : RawContextStep [] (.atom (.loop value)) (.atom .base) := by
      have obs := closed_loop_observe value
      have changed : (CircleAtom.loop value).observe [] ≠ .loop value := by rw [obs]; intro equal; cases equal
      exact obs ▸ .atomic changed
    exact (normal _ (.edit (.synchronous ⟨⟨.contract step, fun equal => by cases equal⟩,
      typed, systemTyped_atom _⟩))).elim
  | .hcomp cap .empty => by
    have capTyped := ((systemTyped_hcomp_iff cap .empty).mp typed).1.1
    have capNormal : ReanchoredNormal [] cap := by
      intro next step
      cases step with | edit move => exact normal _ (.edit move.emptyCap)
    simpa only [Expr.closedDepth, closedTower] using
      congrArg (Expr.hcomp · .empty) (reanchoredClosedNormal capTyped capNormal)
  | .hcomp cap (.cons face line rest) => by
    have head : RawContextStep [] (.hcomp cap (.cons face line rest)) (line.endpoint true) :=
      .full (wall := (face, line)) List.mem_cons_self (by rw [profileZero face]; exact BoundSides.covers_empty _)
    have correct := (((systemTyped_hcomp_iff cap (.cons face line rest)).mp typed).1.2 (face, line)
      List.mem_cons_self).1.2.2
    have changed : Expr.hcomp cap (.cons face line rest) ≠ line.endpoint true := by
      intro equal
      exact (Nat.ne_of_lt head.decreases) (congrArg Expr.contextWeight equal).symm
    exact (normal _ (.edit (.synchronous ⟨⟨.contract head, changed⟩, typed, correct⟩))).elim
termination_by term.height
decreasing_by exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem reanchoredPath_closedDepth {first next : Expr 0} (path : ReanchoredPath [] first next) :
    first.closedDepth = next.closedDepth := by
  induction path with
  | refl => rfl
  | more move _ ih => exact move.equation.closedDepth_eq.trans ih

theorem reanchoredClosedConfluence {source left right : Expr 0} (typed : SystemTyped source)
    (first : ReanchoredPath [] source left) (next : ReanchoredPath [] source right) :
    ∃ common, ReanchoredPath [] left common ∧ ReanchoredPath [] right common := by
  have ⟨toLeft, normalLeft⟩ := reanchoredNormalForm_spec [] left
  have ⟨toRight, normalRight⟩ := reanchoredNormalForm_spec [] right
  have depth := (reanchoredPath_closedDepth (first.trans toLeft)).symm.trans
    (reanchoredPath_closedDepth (next.trans toRight))
  have typedLeft := reanchoredPath_target_typed (first.trans toLeft) typed
  have typedRight := reanchoredPath_target_typed (next.trans toRight) typed
  have literal := (reanchoredClosedNormal typedLeft normalLeft).trans
    ((congrArg closedTower depth).trans (reanchoredClosedNormal typedRight normalRight).symm)
  exact ⟨_, toLeft, literal.symm ▸ toRight⟩

end NatCubical.DependentVectors.RecursiveCircle
