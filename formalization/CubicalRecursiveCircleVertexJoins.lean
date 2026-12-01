import CubicalRecursiveCircleReanchoredNormalization

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Dimension Profile Sub pull pullCube signed)
open SimpleFunctions (ChartImage)

theorem reanchoredPath_equation {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) (typed : SystemTyped first) :
    ContextualEquation chart first next := by
  induction path with
  | refl term =>
    exact .root (.extensional typed typed (systemEq_refl chart term typed))
  | more move _ ih =>
    exact move.equation.trans (ih move.typed.2)

theorem reanchoredPath_closedDepth_under_vertex {chart : Profile d} {first next : Expr d}
    (path : ReanchoredPath chart first next) (typed : SystemTyped first)
    (sub : CubeSub d 0) (image : ChartImage sub chart []) :
    (first.reindex sub).closedDepth = (next.reindex sub).closedDepth :=
  (reanchoredPath_equation path typed).closedDepth_under_vertex sub image

private theorem normalOfNoMoves {chart : Profile d} {term : Expr d}
    (empty : reanchoredCandidates chart term = []) : ReanchoredNormal chart term := by
  intro next step
  have reached := (mem_reanchoredCandidates_iff _ _ _).mpr step
  rw [empty] at reached
  exact nomatch reached

theorem closedDepth_reaches_tower (term : Expr 0) (typed : SystemTyped term) :
    ReanchoredPath [] term (closedTower term.closedDepth) := by
  have ⟨path, normal⟩ := reanchoredNormalForm_spec [] term
  have endTyped := reanchoredPath_target_typed path typed
  have dep := reanchoredPath_closedDepth path
  have form := (reanchoredClosedNormal endTyped normal).trans (congrArg closedTower dep.symm)
  exact form ▸ path

theorem ContextualEquation.typed {chart : Profile d} {left right : Expr d}
    (same : ContextualEquation chart left right) : SystemTyped left ∧ SystemTyped right :=
  match same with
  | .root eq => eq.typed
  | .hcomp first next _ _ => ⟨first, next⟩
  | .symm eq => ⟨eq.typed.2, eq.typed.1⟩
  | .trans first next => ⟨first.typed.1, next.typed.2⟩
termination_by structural same

theorem closed_contextual_iff {left right : Expr 0} :
    ContextualEquation [] left right ↔ SystemTyped left ∧ SystemTyped right ∧ left.closedDepth = right.closedDepth := by
  constructor
  · intro same
    exact ⟨same.typed.1, same.typed.2, same.closedDepth_eq⟩
  · rintro ⟨typedLeft, typedRight, depth⟩
    have first := reanchoredPath_equation (closedDepth_reaches_tower left typedLeft) typedLeft
    have next := reanchoredPath_equation (closedDepth_reaches_tower right typedRight) typedRight
    exact first.trans (depth.symm ▸ next).symm

/-- Pull any finite open peak to a closed cube satisfying the original
    chart. Both projected outcomes have a literal common reduct. -/
theorem reanchoredPeak_vertex_join {chart : Profile d} {source left right : Expr d}
    (typed : SystemTyped source) (first : ReanchoredPath chart source left) (next : ReanchoredPath chart source right)
    (sub : CubeSub d 0) (image : ChartImage sub chart []) :
    ∃ common, ReanchoredPath [] (left.reindex sub) common ∧ ReanchoredPath [] (right.reindex sub) common := by
  have leftTyped := systemTyped_reindex left (reanchoredPath_target_typed first typed) sub
  have rightTyped := systemTyped_reindex right (reanchoredPath_target_typed next typed) sub
  have equal := (reanchoredPath_closedDepth_under_vertex first typed sub image).symm.trans
    (reanchoredPath_closedDepth_under_vertex next typed sub image)
  exact ⟨closedTower (left.reindex sub).closedDepth, closedDepth_reaches_tower _ leftTyped,
    equal.symm ▸ closedDepth_reaches_tower _ rightTyped⟩

abbrev BooleanVertex (d : Nat) := Fin d → Bool

def booleanVertices : (d : Nat) → List (BooleanVertex d)
  | 0 => [Fin.elim0]
  | d+1 => (booleanVertices d).flatMap (fun rest => [Fin.cases false rest, Fin.cases true rest])

theorem mem_booleanVertices (value : BooleanVertex d) : value ∈ booleanVertices d := by
  induction d with
  | zero =>
    have equal : value = Fin.elim0 := funext (fun name => Fin.elim0 name)
    simp [equal, booleanVertices]
  | succ d ih =>
    let tail : BooleanVertex d := fun i => value i.succ
    have front : Fin.cases (value 0) tail = value := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    refine List.mem_flatMap.mpr ⟨tail, ih tail, ?_⟩
    rw [← front]
    cases value 0 <;> simp

def booleanVertexSub (value : BooleanVertex d) : CubeSub d 0 :=
  CubeSub.fromBasic (fun i => .endpoint (value i))

def vertexMatches (chart : Profile d) (value : BooleanVertex d) : Bool :=
  chart.all (fun literal => value literal.1 == literal.2)

private theorem pull_booleanVertex (value : BooleanVertex d) (chart : Profile d) :
    pull (fun i => .endpoint (value i) : Sub d 0) chart = if vertexMatches chart value then some [] else none := by
  induction chart with
  | nil => rfl
  | cons literal rest ih =>
    obtain ⟨name, side⟩ := literal
    cases tested : value name <;> cases side <;> simp [pull, vertexMatches, tested, ih]

theorem vertexMatches_iff (chart : Profile d) (value : BooleanVertex d) :
    vertexMatches chart value = true ↔ ChartImage (booleanVertexSub value) chart [] := by
  unfold ChartImage booleanVertexSub
  rw [BoundSides.pullCube_basic, pull_booleanVertex]
  cases test : vertexMatches chart value
  · simp
  · simp
    exact BoundSides.covers_empty _

/-- Finite vertex comparison in the full contextual equation on the
    specialized closed syntax. This test only compares Boolean vertices. -/
def checkVertexContextual (chart : Profile d) (left right : Expr d) : Bool :=
  (checkSystemTyped left && checkSystemTyped right) &&
    (booleanVertices d).all (fun vertex => !vertexMatches chart vertex ||
      (left.reindex (booleanVertexSub vertex)).closedDepth == (right.reindex (booleanVertexSub vertex)).closedDepth)

theorem checkVertexContextual_iff (chart : Profile d) (left right : Expr d) :
    checkVertexContextual chart left right = true ↔
      SystemTyped left ∧ SystemTyped right ∧ ∀ vertex : BooleanVertex d,
        ChartImage (booleanVertexSub vertex) chart [] →
        ContextualEquation [] (left.reindex (booleanVertexSub vertex)) (right.reindex (booleanVertexSub vertex)) := by
  simp only [checkVertexContextual, Bool.and_eq_true, List.all_eq_true, SystemTyped]
  constructor
  · rintro ⟨⟨leftTyped, rightTyped⟩, checks⟩
    refine ⟨leftTyped, rightTyped, fun vertex compatible => ?_⟩
    have equal := checks vertex (mem_booleanVertices vertex)
    rw [(vertexMatches_iff _ _).mpr compatible, Bool.not_true, Bool.false_or] at equal
    exact closed_contextual_iff.mpr ⟨systemTyped_reindex _ leftTyped _, systemTyped_reindex _ rightTyped _,
      eq_of_beq equal⟩
  · rintro ⟨leftTyped, rightTyped, comparisons⟩
    refine ⟨⟨leftTyped, rightTyped⟩, fun vertex _ => ?_⟩
    cases test : vertexMatches chart vertex with
    | false => rfl
    | true =>
      have equal := (closed_contextual_iff.mp (comparisons vertex ((vertexMatches_iff _ _).mp test))).2.2
      simp [Bool.not_true, equal]

namespace VertexJoinsExamples

private def broad : Rows 1 := .cons [(0, false)] (.atom .base) .empty
private def duplicate : Rows 1 := .cons [(0, false)] (.atom .base) broad
private def plain : Expr 1 := .hcomp (.atom .base) broad
private def doubled : Expr 1 := .hcomp (.atom .base) duplicate
private def source : Expr 1 :=
  .hcomp plain (.cons [] (plain.reindex CubeSub.weaken)
    (.cons [] (doubled.reindex CubeSub.weaken) .empty))

private theorem sourceTyped : SystemTyped source := by unfold SystemTyped; decide +kernel
private theorem plainTyped : SystemTyped plain := by unfold SystemTyped; decide +kernel
private theorem doubledTyped : SystemTyped doubled := by unfold SystemTyped; decide +kernel

private theorem toPlain : ReanchoredStep [] source plain := by
  show ReanchoredStep [] source (plain.anchorDeep [])
  refine .edit (.synchronous ⟨⟨.contract (.full (wall := ([], plain.reindex CubeSub.weaken)) ?_ ?_), ?_⟩,
    sourceTyped, plainTyped⟩)
  · exact List.mem_cons_self
  · exact BoundSides.covers_empty _
  · decide

private theorem toDoubled : ReanchoredStep [] source doubled := by
  show ReanchoredStep [] source (doubled.anchorDeep [])
  refine .edit (.synchronous ⟨⟨.contract (.full (wall := ([], doubled.reindex CubeSub.weaken)) ?_ ?_), ?_⟩,
    sourceTyped, doubledTyped⟩)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact BoundSides.covers_empty _
  · decide

/-- Anchoring preserves repeated live rows, so literal open confluence
    already fails on stationary side lines. The two results here are
    nevertheless extensionally equal. -/
theorem open_literal_nonconfluence :
    ∃ source left right : Expr 1,
      SystemTyped source ∧ source.anchorDeep [] = source ∧
      ReanchoredStep [] source left ∧ ReanchoredStep [] source right ∧
      ReanchoredNormal [] left ∧ ReanchoredNormal [] right ∧ left ≠ right ∧ SystemEq [] left right :=
  ⟨source, plain, doubled, sourceTyped, rfl, toPlain, toDoubled,
    normalOfNoMoves (by decide +kernel), normalOfNoMoves (by decide +kernel),
    by decide, (checkSystemEq_iff _ _ _).mp (by decide +kernel)⟩

#guard checkSystemTyped source
#guard (reanchoredCandidates [] plain).isEmpty
#guard (reanchoredCandidates [] doubled).isEmpty
#guard checkSystemEq [] plain doubled
#guard checkReanchoredJoin [] source

private def freeLoop : Expr 1 := .atom (.loop (.literal 0 true))
private def basePoint : Expr 1 := .atom .base

private theorem freeLoopNormal : ReanchoredNormal [] freeLoop :=
  normalOfNoMoves (by decide +kernel)

private theorem basePointNormal : ReanchoredNormal [] basePoint :=
  normalOfNoMoves (by decide +kernel)

/-- All closed restrictions may have a common reduct even when the
    open terms admit no common reduct modulo the extensional comparison. -/
theorem vertex_joins_do_not_reflect :
    ∃ left right : Expr 1,
      SystemTyped left ∧ SystemTyped right ∧
      (∀ (sub : CubeSub 1 0), ∃ common,
        ReanchoredPath [] (left.reindex sub) common ∧ ReanchoredPath [] (right.reindex sub) common) ∧
      ¬ ∃ leftResult rightResult, ReanchoredPath [] left leftResult ∧
        ReanchoredPath [] right rightResult ∧ SystemEq [] leftResult rightResult := by
  have leftTyped : SystemTyped freeLoop := systemTyped_atom _
  have rightTyped : SystemTyped basePoint := systemTyped_atom _
  refine ⟨freeLoop, basePoint, leftTyped, rightTyped, ?_, ?_⟩
  · intro sub
    have leftDepth : (freeLoop.reindex sub).closedDepth = 0 := by
      simp [freeLoop, Expr.reindex, CircleAtom.reindex, Expr.closedDepth]
    have rightDepth : (basePoint.reindex sub).closedDepth = 0 := by
      simp [basePoint, Expr.reindex, CircleAtom.reindex, Expr.closedDepth]
    have lp := closedDepth_reaches_tower _ (systemTyped_reindex _ leftTyped sub)
    have rp := closedDepth_reaches_tower _ (systemTyped_reindex _ rightTyped sub)
    rw [leftDepth] at lp
    rw [rightDepth] at rp
    exact ⟨closedTower 0, lp, rp⟩
  · rintro ⟨leftResult, rightResult, leftPath, rightPath, comparison⟩
    have reduced : SystemEq [] freeLoop basePoint :=
      leftPath.eq_of_normal freeLoopNormal ▸ rightPath.eq_of_normal basePointNormal ▸ comparison
    have accepts := (checkSystemEq_iff _ _ _).mpr reduced
    have rejected : checkSystemEq [] freeLoop basePoint = false := by decide +kernel
    rw [rejected] at accepts
    cases accepts

#guard checkVertexContextual [] freeLoop basePoint
#guard !(checkSystemEq [] freeLoop basePoint)
#guard (reanchoredCandidates [] freeLoop).isEmpty

end VertexJoinsExamples

end NatCubical.DependentVectors.RecursiveCircle
