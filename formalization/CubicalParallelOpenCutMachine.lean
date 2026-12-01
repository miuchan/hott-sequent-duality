import CubicalRecursiveOpenCutMachine
import CubicalOpenSystemUnrestrictedMixed
import ReadyCutParallel

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Profile)
open GeneratedGuard (clampClause)
open ReadyCuts (Task)

variable {Γ : List Family} {family : Family} {d e : Nat}

private def forkCharts (read : Profile e → ReadyCuts.Task.{1,0} (Option A)) :
    List (Profile e) → ReadyCuts.Task.{1,0} (Option (List (Profile e × A)))
  | [] => .done (some [])
  | chart :: tail =>
    (read chart).checkedFork (forkCharts read tail) fun value rest => .done (some ((chart, value) :: rest))

private theorem forkCharts_exact (read : Profile e → ReadyCuts.Task.{1,0} (Option A))
    (inspect : Profile e → Option A) (charts : List (Profile e))
    (agrees : ∀ chart ∈ charts, (read chart).result = inspect chart) :
    (forkCharts read charts).result = charts.mapM (fun chart => (inspect chart).map (fun value => (chart, value))) := by
  induction charts with
  | nil => rfl
  | cons chart tail ih =>
    rw [forkCharts, Task.result_checkedFork, agrees chart List.mem_cons_self, List.mapM_cons,
      ih (fun checked listed => agrees checked (List.mem_cons_of_mem _ listed))]
    cases inspect chart <;> rfl

mutual

/-- Independent premises join only to check their common conclusion.
An explicit cut still waits for a stored argument before preparing its body. -/
def OpenExpr.parallel : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenExpr Γ family d → CubeSub d e → Environment Γ e → ReadyCuts.Task.{1,0} (Option (CheckedTerm family e))
  | _, family, _, _, term, sub, env => .delay fun _ =>
    match term with
    | .closed term => .done (term.elaborate sub)
    | .var name => .done ((env name).elaborate CubeSub.identity)
    | .unary rule body =>
      (body.parallel sub env).checkedBind fun checked => .done (certify (.unary rule checked.program))
    | .binary rule left right =>
      (left.parallel sub env).checkedFork (right.parallel sub env) fun first second =>
        .done (certify (.binary rule first.program second.program))
    | .compose base cap sides =>
      (cap.parallel sub env).checkedFork (sides.parallel sub env) fun checked wall =>
        .done (certify (.compose (family.context.rename base sub.lift) checked.program wall))
    | .system base points =>
      (points.parallel sub env).checkedBind fun rows => .done (finishSystem (family.context.rename base sub) rows)
    | .cut argument body =>
      (argument.parallel sub env).checkedBind fun checked =>
        Task.read (CutReadback.graph checked) fun stored =>
          body.parallel sub (env.extend (CutReadback.capture checked stored))

def OpenLines.parallel : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenLines Γ family d → CubeSub d e → Environment Γ e → ReadyCuts.Task.{1,0} (Option (Rows family e))
  | _, _, _, _, sides, sub, env => .delay fun _ =>
    match sides with
    | .nil => .done (some .nil)
    | .cons face body rest =>
      let read := fun chart =>
        let clamp := clampClause chart
        body.parallel (sub.thenDo clamp).lift (Environment.reindex (env.reindex clamp) CubeSub.weaken)
      let charts := forkCharts read (FaceCharts.canonical (face.subst sub))
      charts.checkedFork (rest.parallel sub env) fun front tail => .done (some (front.foldr lineOfChart tail))

def OpenPoints.parallel : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenPoints Γ family d → CubeSub d e → Environment Γ e → ReadyCuts.Task.{1,0} (Option (List (PointRow family e)))
  | _, _, _, _, points, sub, env => .delay fun _ =>
    match points with
    | .nil => .done (some [])
    | .cons face body rest =>
      let read := fun chart =>
        let clamp := clampClause chart
        body.parallel (sub.thenDo clamp) (env.reindex clamp)
      let charts := forkCharts read (FaceCharts.canonical (face.subst sub))
      charts.checkedFork (rest.parallel sub env) fun front tail => .done (some (front.map pointOfChart ++ tail))

end

mutual

theorem OpenExpr.parallel_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (term.parallel sub env).result = term.evaluate canonicalSchedule sub env
  | _, _, _, _, .closed _, _, _ => rfl
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, _, _ => by
    simp only [OpenExpr.parallel, Task.result, Task.result_checkedBind, child.parallel_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .binary _ left right, _, _ => by
    simp only [OpenExpr.parallel, Task.result, Task.result_checkedFork,
      left.parallel_exact, right.parallel_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .compose _ cap sides, _, _ => by
    simp only [OpenExpr.parallel, Task.result, Task.result_checkedFork,
      cap.parallel_exact, sides.parallel_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .system _ points, _, _ => by
    simp only [OpenExpr.parallel, Task.result, Task.result_checkedBind, points.parallel_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .cut argument body, _, _ => by
    simp only [OpenExpr.parallel, Task.result, Task.result_checkedBind, Task.result_read,
      argument.parallel_exact, OpenExpr.evaluate, Option.bind_eq_bind]
    congr 1
    funext checked
    rw [body.parallel_exact, (canonicalSchedule checked).read_exact]

theorem OpenLines.parallel_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (sides.parallel sub env).result = sides.evaluate canonicalSchedule sub env
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons face child rest, sub, env => by
    have charts := forkCharts_exact
      (fun chart => child.parallel (sub.thenDo (clampClause chart)).lift
        (Environment.reindex (env.reindex (clampClause chart)) CubeSub.weaken))
      (fun chart => child.evaluate canonicalSchedule (sub.thenDo (clampClause chart)).lift
        (Environment.reindex (env.reindex (clampClause chart)) CubeSub.weaken))
      (FaceCharts.canonical (face.subst sub))
      (fun _ _ => child.parallel_exact _ _)
    simp only [OpenLines.parallel, Task.result, Task.result_checkedFork, charts, rest.parallel_exact,
      OpenLines.evaluate, atCharts, Option.bind_eq_bind]
    rfl

theorem OpenPoints.parallel_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (points.parallel sub env).result = points.evaluate canonicalSchedule sub env
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons face child rest, sub, env => by
    have charts := forkCharts_exact
      (fun chart => child.parallel (sub.thenDo (clampClause chart)) (env.reindex (clampClause chart)))
      (fun chart => child.evaluate canonicalSchedule (sub.thenDo (clampClause chart)) (env.reindex (clampClause chart)))
      (FaceCharts.canonical (face.subst sub))
      (fun _ _ => child.parallel_exact _ _)
    simp only [OpenPoints.parallel, Task.result, Task.result_checkedFork, charts, rest.parallel_exact,
      OpenPoints.evaluate, atCharts, Option.bind_eq_bind]
    rfl

end

def OpenExpr.parallelExecution (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    ReadyCuts.Task.{1,0} (ULift.{1} (Option (family.At e))) :=
  .bind (term.parallel sub (env.reindex sub)) fun
    | none => .done (ULift.up none)
    | some checked =>
      Task.read (CutReadback.graph checked) (fun stored => .done (ULift.up (some stored.val)))

theorem OpenExpr.parallelExecution_exact (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) :
    (term.parallelExecution env sub).result.down = (term.inferAt env sub).map family.codes.denote := by
  rw [← term.runRecursive_exact env sub]
  unfold OpenExpr.parallelExecution OpenExpr.runRecursive OpenExpr.runRecursiveWith
  simp only [Task.result, term.parallel_exact]
  cases term.evaluate canonicalSchedule sub (env.reindex sub) with
  | none => rfl
  | some checked =>
    rw [Task.result_read]
    change some (CutReadback.graph checked).canonical.val = some (canonicalSchedule checked).read.val
    rw [(canonicalSchedule checked).read_exact]

theorem OpenExpr.parallelExecution_terminal (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) {final : Task.State.{1,0} (ULift.{1} (Option (family.At e)))}
    (steps : Task.Steps (.prepare (term.parallelExecution env sub)) final) (stopped : Task.Terminal final) :
    final = .finished (ULift.up ((term.inferAt env sub).map family.codes.denote)) := by
  rw [Task.terminal_output steps stopped, Task.run_exact, ← term.parallelExecution_exact env sub]

theorem OpenExpr.parallelExecution_reindex (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    ((term.reindex sub).parallelExecution (env.reindex sub) probe).run.down =
      (term.parallelExecution env (sub.thenDo probe)).run.down := by
  rw [Task.run_exact, Task.run_exact, OpenExpr.parallelExecution_exact, OpenExpr.parallelExecution_exact]
  exact term.inferAt_after_reindex env sub probe

/-- A source equation joins every pair of partial executions of its two sides. -/
theorem OpenExpr.Same.parallel_join {first next : OpenExpr Γ family d} (same : first.Same next)
    (env : Environment Γ d) (sub : CubeSub d e)
    {left right : Task.State.{1,0} (ULift.{1} (Option (family.At e)))}
    (startedLeft : Task.Steps (.prepare (first.parallelExecution env sub)) left)
    (startedRight : Task.Steps (.prepare (next.parallelExecution env sub)) right) :
    ∃ common, Task.Steps left common ∧ Task.Steps right common := by
  have results : (first.parallelExecution env sub).result = (next.parallelExecution env sub).result := by
    exact congrArg ULift.up ((first.parallelExecution_exact env sub).trans
      ((same.observe env sub).trans (next.parallelExecution_exact env sub).symm))
  refine ⟨.finished (first.parallelExecution env sub).result, ?_, ?_⟩
  · change Task.Steps left (.finished (Task.State.prepare (first.parallelExecution env sub)).result)
    rw [← Task.steps_result_exact startedLeft]
    exact Task.reaches_finished left
  · rw [results]
    change Task.Steps right (.finished (Task.State.prepare (next.parallelExecution env sub)).result)
    rw [← Task.steps_result_exact startedRight]
    exact Task.reaches_finished right

theorem OpenExpr.same_iff_parallel_join {first next : OpenExpr Γ family d} :
    first.Same next ↔
      ∀ (env : Environment Γ d) {e} (sub : CubeSub d e), ∃ common,
        Task.Steps (.prepare (first.parallelExecution env sub)) common ∧
        Task.Steps (.prepare (next.parallelExecution env sub)) common := by
  constructor
  · intro same env _ sub
    exact same.parallel_join env sub (.refl _) (.refl _)
  · intro joins
    apply OpenExpr.Same.of_observe
    intro env e sub
    obtain ⟨_, fromFirst, fromNext⟩ := joins env sub
    have equal := (Task.steps_result_exact fromFirst).symm.trans (Task.steps_result_exact fromNext)
    rw [← first.parallelExecution_exact env sub, ← next.parallelExecution_exact env sub]
    exact congrArg ULift.down equal

namespace ParallelCutExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def computation : OpenExpr [] scalar d :=
  .cut (.closed (.ordinary (.compose (family := scalar) () (.given 7) (.cons .top (.given 7) .nil)))) (.var .here)

private def sides : OpenLines [] scalar 1 := .cons (.literal 0 true)
  (.cut (.system () (.cons (.literal 1 true) computation .nil)) (.var .here)) .nil

private def source : OpenExpr [] scalar 1 := .compose () computation sides

private def zero : CubeSub 1 0 := fun _ => .bottom
private def one : CubeSub 1 0 := fun _ => .top

#guard ((source.parallelExecution empty one).run.down).map (·.2) == some 7
#guard ((source.parallelExecution empty zero).run.down).map (·.2) == some 7
#guard decide ((source.parallelExecution empty zero).budget < (source.parallelExecution empty one).budget)

private def left : Task.State.{1,0} (Option (CheckedTerm scalar 0)) :=
  .prepare (computation.parallel one empty)

private def right : Task.State.{1,0} (Option (Rows scalar 0)) :=
  .prepare (sides.parallel one empty)

private def conclude : Option (CheckedTerm scalar 0) → Option (Rows scalar 0) →
    ReadyCuts.Task.{1,0} (Option (CheckedTerm scalar 0))
  := Task.whenBoth fun cap wall =>
    .done (certify (.compose (scalar.context.rename () one.lift) cap.program wall))

theorem concrete_fork :
    ∃ fork nextLeft nextRight joint : Task.State.{1,0} (Option (CheckedTerm scalar 0)),
      Task.Steps (.prepare (source.parallel one empty)) fork ∧
        Task.Step fork nextLeft ∧ Task.Step fork nextRight ∧ nextLeft ≠ nextRight ∧
          Task.Steps nextLeft joint ∧ Task.Steps nextRight joint := by
  have launched : Task.Steps (.prepare (source.parallel one empty)) (.joining left right conclude) :=
    .more (.expand _) (.single (.enterFork (computation.parallel one empty) (sides.parallel one empty) conclude))
  obtain stopped | ⟨l, takeLeft⟩ := Task.first_step left
  · cases stopped
  obtain stopped | ⟨r, takeRight⟩ := Task.first_step right
  · cases stopped
  exact ⟨_, _, _, .joining l r conclude, launched, .inLeft takeLeft, .inRight takeRight,
    Task.fork_successors_distinct takeLeft conclude, Task.fork_swap takeLeft takeRight conclude⟩

end ParallelCutExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
