import CubicalRecursiveOpenCutEvaluation
import ReadyCutProcess

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub Profile profileDimension)
open GeneratedGuard (clampClause)
open ReadyCuts (Process)

variable {Γ : List Family} {family : Family} {d e : Nat}

private def prepareCharts (read : Profile e → Process.{1,0} (Option A)) :
    List (Profile e) → Process.{1,0} (Option (List (Profile e × A)))
  | [] => .done (some [])
  | chart :: tail =>
    (read chart).checkedBind fun value =>
      (prepareCharts read tail).checkedBind fun rest => .done (some ((chart, value) :: rest))

private theorem prepareCharts_exact (read : Profile e → Process.{1,0} (Option A))
    (inspect : Profile e → Option A) (charts : List (Profile e))
    (agrees : ∀ chart ∈ charts, (read chart).result = inspect chart) :
    (prepareCharts read charts).result = charts.mapM (fun chart => (inspect chart).map (fun value => (chart, value))) := by
  induction charts with
  | nil => rfl
  | cons chart tail ih =>
    rw [prepareCharts, Process.result_checkedBind, agrees chart List.mem_cons_self, List.mapM_cons]
    have rest := ih (fun checked listed => agrees checked (List.mem_cons_of_mem _ listed))
    cases current : inspect chart with
    | none => rfl
    | some value =>
      change ((prepareCharts read tail).checkedBind (fun rest => .done (some ((chart, value) :: rest)))).result = _
      rw [Process.result_checkedBind, rest]
      rfl

mutual

/-- Lower a source expression using its written binders and actual
chart environment. Preparing a cut body waits for the argument graph. -/
def OpenExpr.process : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenExpr Γ family d → CubeSub d e → Environment Γ e → Process.{1,0} (Option (CheckedTerm family e))
  | _, family, _, _, term, sub, env => .delay fun _ =>
    match term with
    | .closed closed => .done (closed.elaborate sub)
    | .var name => .done ((env name).elaborate CubeSub.identity)
    | .unary rule body =>
      (body.process sub env).checkedBind fun checked => .done (certify (.unary rule checked.program))
    | .binary rule left right =>
      (left.process sub env).checkedBind fun first =>
        (right.process sub env).checkedBind fun second => .done (certify (.binary rule first.program second.program))
    | .compose base cap sides =>
      (cap.process sub env).checkedBind fun checked =>
        (sides.process sub env).checkedBind fun wall =>
          .done (certify (.compose (family.context.rename base sub.lift) checked.program wall))
    | .system base points =>
      (points.process sub env).checkedBind fun rows => .done (finishSystem (family.context.rename base sub) rows)
    | .cut argument body =>
      (argument.process sub env).checkedBind fun checked =>
        .visit (CutReadback.graph checked) fun stored => body.process sub (env.extend (CutReadback.capture checked stored))

def OpenLines.process : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenLines Γ family d → CubeSub d e → Environment Γ e → Process.{1,0} (Option (Rows family e))
  | _, _, _, _, sides, sub, env => .delay fun _ =>
    match sides with
    | .nil => .done (some .nil)
    | .cons face body rest =>
      let read := fun chart =>
        let clamp := clampClause chart
        body.process (sub.thenDo clamp).lift (Environment.reindex (env.reindex clamp) CubeSub.weaken)
      (prepareCharts read (FaceCharts.canonical (face.subst sub))).checkedBind fun charts =>
        (rest.process sub env).checkedBind fun tail => .done (some (charts.foldr lineOfChart tail))

def OpenPoints.process : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenPoints Γ family d → CubeSub d e → Environment Γ e → Process.{1,0} (Option (List (PointRow family e)))
  | _, _, _, _, points, sub, env => .delay fun _ =>
    match points with
    | .nil => .done (some [])
    | .cons face body rest =>
      let read := fun chart =>
        let clamp := clampClause chart
        body.process (sub.thenDo clamp) (env.reindex clamp)
      (prepareCharts read (FaceCharts.canonical (face.subst sub))).checkedBind fun charts =>
        (rest.process sub env).checkedBind fun tail => .done (some (charts.map pointOfChart ++ tail))

end

mutual

theorem OpenExpr.process_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (term.process sub env).result = term.evaluate canonicalSchedule sub env
  | _, _, _, _, .closed _, _, _ => rfl
  | _, _, _, _, .var _, _, _ => rfl
  | _, _, _, _, .unary _ child, sub, env => by
    simp only [OpenExpr.process, Process.result, Process.result_checkedBind, child.process_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .binary _ left right, sub, env => by
    simp only [OpenExpr.process, Process.result, Process.result_checkedBind,
      left.process_exact, right.process_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .compose _ cap sides, sub, env => by
    simp only [OpenExpr.process, Process.result, Process.result_checkedBind,
      cap.process_exact, sides.process_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .system _ points, sub, env => by
    simp only [OpenExpr.process, Process.result, Process.result_checkedBind, points.process_exact, OpenExpr.evaluate]
    rfl
  | _, _, _, _, .cut argument body, sub, env => by
    simp only [OpenExpr.process, Process.result, Process.result_checkedBind, argument.process_exact, OpenExpr.evaluate,
      Option.bind_eq_bind]
    congr 1
    funext checked
    rw [body.process_exact, (canonicalSchedule checked).read_exact]

theorem OpenLines.process_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (sides.process sub env).result = sides.evaluate canonicalSchedule sub env
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons face child rest, sub, env => by
    have charts := prepareCharts_exact
      (fun chart => child.process (sub.thenDo (clampClause chart)).lift
        (Environment.reindex (env.reindex (clampClause chart)) CubeSub.weaken))
      (fun chart => child.evaluate canonicalSchedule (sub.thenDo (clampClause chart)).lift
        (Environment.reindex (env.reindex (clampClause chart)) CubeSub.weaken))
      (FaceCharts.canonical (face.subst sub))
      (fun _ _ => child.process_exact _ _)
    simp only [OpenLines.process, Process.result, Process.result_checkedBind, charts, rest.process_exact,
      OpenLines.evaluate, atCharts, Option.bind_eq_bind]
    rfl

theorem OpenPoints.process_exact : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (sub : CubeSub d e) → (env : Environment Γ e) →
    (points.process sub env).result = points.evaluate canonicalSchedule sub env
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons face child rest, sub, env => by
    have charts := prepareCharts_exact
      (fun chart => child.process (sub.thenDo (clampClause chart)) (env.reindex (clampClause chart)))
      (fun chart => child.evaluate canonicalSchedule (sub.thenDo (clampClause chart)) (env.reindex (clampClause chart)))
      (FaceCharts.canonical (face.subst sub))
      (fun _ _ => child.process_exact _ _)
    simp only [OpenPoints.process, Process.result, Process.result_checkedBind, charts, rest.process_exact,
      OpenPoints.evaluate, atCharts, Option.bind_eq_bind]
    rfl

end

/-- The terminal value of a source execution is read from the final
checked program graph, or is rejection. -/
def OpenExpr.execution (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option (family.At e)) :=
  (term.process sub (env.reindex sub)).checkedBind fun checked =>
    .visit (CutReadback.graph checked) (fun stored => .done (some stored.val))

theorem OpenExpr.execution_exact (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    (term.execution env sub).result = (term.inferAt env sub).map family.codes.denote := by
  rw [← term.runRecursive_exact env sub]
  unfold OpenExpr.execution OpenExpr.runRecursive OpenExpr.runRecursiveWith
  rw [Process.result_checkedBind, term.process_exact]
  cases term.evaluate canonicalSchedule sub (env.reindex sub) with
  | none => rfl
  | some checked =>
    change some (CutReadback.graph checked).canonical.val = some (canonicalSchedule checked).read.val
    rw [(canonicalSchedule checked).read_exact]

theorem OpenExpr.execution_terminal (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e)
    {final : Process.State.{0,0} (Option (family.At e))}
    (steps : Process.Steps (.prepare (term.execution env sub)) final) (stopped : Process.Terminal final) :
    final = .finished ((term.inferAt env sub).map family.codes.denote) := by
  rw [Process.terminal_output steps stopped, Process.run_exact, term.execution_exact]

theorem OpenExpr.execution_reindex (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    ((term.reindex sub).execution (env.reindex sub) probe).run = (term.execution env (sub.thenDo probe)).run := by
  rw [Process.run_exact, Process.run_exact, OpenExpr.execution_exact, OpenExpr.execution_exact]
  exact term.inferAt_after_reindex env sub probe

namespace CutMachineExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def argument : OpenExpr [] scalar 1 :=
  .closed (.ordinary (.compose () (.given 7) (.cons .top (.given 7) .nil)))

private def valueOnSide : OpenExpr [scalar] scalar 2 :=
  .cut (.system () (.cons (.literal 1 true) (.var .here) .nil))
    (.binary (checkedBody scalar scalar) (.var .here) (.var (.there .here)))

private def rejectedSide : OpenExpr [scalar] scalar 2 :=
  .cut (.system () .nil : OpenExpr [scalar] scalar 2) (.var (.there .here))

private def cutOnSide (side : OpenExpr [scalar] scalar 2) : OpenExpr [] scalar 1 :=
  .cut argument (.compose () (.var .here) (.cons (.literal 0 true) side .nil))

private def zero : CubeSub 1 0 := fun _ => .bottom
private def one : CubeSub 1 0 := fun _ => .top
private def active := (cutOnSide valueOnSide).execution empty one
private def inactive := (cutOnSide valueOnSide).execution empty zero

#guard active.run.map (·.2) == some 7
#guard inactive.run.map (·.2) == some 7
#guard decide (inactive.budget < active.budget)
#guard ((cutOnSide rejectedSide).execution empty one).run.isNone
#guard ((cutOnSide rejectedSide).execution empty zero).run.map (·.2) == some 7

end CutMachineExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
