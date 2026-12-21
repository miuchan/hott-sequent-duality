import CubicalOpenCutReadback

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub profileDimension)
open GeneratedGuard (clampClause)
open ReadyCuts.DynamicCut (Completed)

variable {Γ : List Family} {family source : Family} {d e f : Nat}

theorem Environment.Along.pull {old : Environment Γ d} {new : Environment Γ e} {sub : CubeSub d e}
    (along : old.Along new sub) (next : CubeSub e f) :
    Environment.Along old (new.reindex next) (sub.thenDo next) := by
  intro family name g probe
  exact ((new name).inferAt_after_reindex next probe).trans
    ((along name (next.thenDo probe)).trans (by rw [cube_compose]))

/-- A schedule completes each selected graph using its actual ready steps. -/
abbrev ReadySchedule :=
  ∀ {family : Family} {d : Nat} (term : CheckedTerm family d), Completed (CutReadback.graph term)

def canonicalSchedule : ReadySchedule := fun term =>
  Completed.ofRun (ReadyCuts.run (ReadyCuts.initial (CutReadback.graph term).program))

theorem schedule_unique (first second : ReadySchedule) : @first = @second := by
  funext family d term
  exact Completed.unique (first term) (second term)

mutual

/-- Evaluate a source program by structural recursion. The signed map records
the current chart. A cut evaluates its argument once at that chart and
recurs on the original body with a stored value in the environment. -/
def OpenExpr.evaluate (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenExpr Γ family d → CubeSub d e → Environment Γ e → Option (CheckedTerm family e)
  | _, _, _, _, .closed term, sub, _ => term.elaborate sub
  | _, _, _, _, .var name, _, env => (env name).elaborate CubeSub.identity
  | _, _, _, _, .unary rule child, sub, env => do
    let checked ← child.evaluate schedule sub env
    certify (.unary rule checked.program)
  | _, _, _, _, .binary rule left right, sub, env => do
    let first ← left.evaluate schedule sub env
    let second ← right.evaluate schedule sub env
    certify (.binary rule first.program second.program)
  | _, family, _, _, .compose base cap sides, sub, env => do
    let checked ← cap.evaluate schedule sub env
    let wall ← sides.evaluate schedule sub env
    certify (.compose (family.context.rename base sub.lift) checked.program wall)
  | _, family, _, _, .system base points, sub, env => do
    let rows ← points.evaluate schedule sub env
    finishSystem (family.context.rename base sub) rows
  | _, _, _, _, .cut argument body, sub, env => do
    let first ← argument.evaluate schedule sub env
    body.evaluate schedule sub (env.extend (CutReadback.capture first (schedule first).read))

def OpenLines.evaluate (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenLines Γ family d → CubeSub d e → Environment Γ e → Option (Rows family e)
  | _, _, _, _, .nil, _, _ => some .nil
  | _, _, _, _, .cons face body rest, sub, env => do
    let charts ← atCharts (face.subst sub) fun chart =>
      let clamp := clampClause chart
      body.evaluate schedule (sub.thenDo clamp).lift (Environment.reindex (env.reindex clamp) CubeSub.weaken)
    let tail ← rest.evaluate schedule sub env
    return charts.foldr lineOfChart tail

def OpenPoints.evaluate (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    OpenPoints Γ family d → CubeSub d e → Environment Γ e → Option (List (PointRow family e))
  | _, _, _, _, .nil, _, _ => some []
  | _, _, _, _, .cons face body rest, sub, env => do
    let charts ← atCharts (face.subst sub) fun chart =>
      let clamp := clampClause chart
      body.evaluate schedule (sub.thenDo clamp) (env.reindex clamp)
    let tail ← rest.evaluate schedule sub env
    return charts.map pointOfChart ++ tail

end

private theorem captured_along (schedule : ReadySchedule) (expression : Expr family d) (sub : CubeSub d e)
    {fresh original : CheckedTerm family e} (same : fresh.Shape original)
    (accepted : expression.elaborate sub = some original) (probe : CubeSub e f) :
    ((CutReadback.capture fresh (schedule fresh).read).inferAt probe).map family.codes.denote =
      (expression.inferAt (sub.thenDo probe)).map family.codes.denote := by
  have initially : expression.inferAt sub = some original.code := by
    simp only [Expr.inferAt, accepted, Option.map_some]
  obtain ⟨code, found, meaning⟩ := expression.inferAt_stable sub probe initially
  rw [CutReadback.capture_infer, found, Option.map_some, Option.map_some,
    family.codes.rename_denote, meaning, same.member_eq]

private theorem drop_checked_left (left : CheckedTerm source e)
    {first second : CheckedTerm family e} (same : first.Shape second) :
    Option.Rel CheckedTerm.Shape (some first)
      (certify (.binary (checkedBody source family) left.program second.program)) := by
  have found : (Term.binary (checkedBody source family) left.program second.program).inferCode =
      some second.code := by
    simp [Term.inferCode, left.accepted, second.accepted, checkedBody]
  rw [certify_code found]
  apply Option.Rel.some
  exact .interpreted (by
    rw [first.accepted, found, Option.map_some, Option.map_some, same.member_eq])

mutual

/-- Recursive stored-argument evaluation preserves acceptance and the actual
member with independently supplied environments along the signed map. -/
theorem OpenExpr.evaluate_exact (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (term : OpenExpr Γ family d) → (sub : CubeSub d e) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new sub →
    Option.Rel CheckedTerm.Shape (term.evaluate schedule sub new) ((term.instantiate old).elaborate sub)
  | _, _, _, _, .closed expression, sub, _, _, _ =>
    relate_observations sub sub rfl
  | _, _, _, _, .var name, sub, _, _, along =>
    relate_observations CubeSub.identity sub
      (by simpa only [OpenExpr.instantiate, cube_right_identity] using along name CubeSub.identity)
  | _, _, _, _, .unary rule child, sub, _, _, along =>
    related_bind (child.evaluate_exact schedule sub along) _ _ (fun h => certify_related (.unary rule h))
  | _, _, _, _, .binary rule left right, sub, _, _, along =>
    related_bind (left.evaluate_exact schedule sub along) _ _ (fun first =>
      related_bind (right.evaluate_exact schedule sub along) _ _ (fun second =>
        certify_related (.binary rule first second)))
  | _, _, _, _, .compose _ cap sides, sub, _, _, along =>
    related_bind (cap.evaluate_exact schedule sub along) _ _ (fun top =>
      related_bind (sides.evaluate_exact schedule sub along) _ _ (fun wall =>
        certify_related (.compose rfl top wall)))
  | _, _, _, _, .system _ points, sub, _, _, along =>
    related_bind (points.evaluate_exact schedule sub along) _ _ (fun rows => finish_related rfl rows)
  | _, family, _, _, @OpenExpr.cut _ source _ _ argument body, sub, old, new, along => by
    have compared := argument.evaluate_exact schedule sub along
    cases found : (argument.instantiate old).elaborate sub with
    | none =>
      rw [found] at compared
      cases computed : argument.evaluate schedule sub new with
      | none => simp only [OpenExpr.evaluate, computed, OpenExpr.instantiate, Expr.elaborate, found]
                exact .none
      | some value => rw [computed] at compared; cases compared
    | some original =>
      rw [found] at compared
      cases computed : argument.evaluate schedule sub new with
      | none => rw [computed] at compared; cases compared
      | some checked =>
        rw [computed] at compared
        cases compared with
        | some agrees =>
          have extended : Environment.Along (old.extend (argument.instantiate old))
              (new.extend (CutReadback.capture checked (schedule checked).read)) sub := by
            intro family name f probe
            cases name with
            | here => exact captured_along schedule (argument.instantiate old) sub agrees found probe
            | there oldName => exact along oldName probe
          simp only [OpenExpr.evaluate, computed, OpenExpr.instantiate, Expr.elaborate, found]
          simpa only [Option.bind_eq_bind, Option.bind_some, Option.bind_fun_some] using
            (related_bind (body.evaluate_exact schedule sub extended) some _
              (fun result => drop_checked_left original result))

theorem OpenLines.evaluate_exact (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (sides : OpenLines Γ family d) → (sub : CubeSub d e) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new sub →
    Option.Rel Rows.SemanticShape (sides.evaluate schedule sub new) ((sides.instantiate old).elaborate sub)
  | _, _, _, _, .nil, _, _, _, _ => .some .nil
  | _, _, _, _, .cons face child tail, sub, old, new, along => by
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts (face.subst sub) (fun chart =>
          child.evaluate schedule (sub.thenDo (clampClause chart)).lift
            (Environment.reindex (new.reindex (clampClause chart)) CubeSub.weaken)))
        (atCharts (face.subst sub) (fun chart =>
          (child.instantiate (old.reindex CubeSub.weaken)).elaborate
            (sub.thenDo (clampClause chart)).lift)) :=
      related_table _ _ (fun chart _ =>
        child.evaluate_exact schedule _ (Environment.Along.weaken (along.pull (clampClause chart))))
    exact related_bind heads _ _ (fun front => related_bind (tail.evaluate_exact schedule sub along) _ _
      (fun rest => .some (foldLines front rest)))

theorem OpenPoints.evaluate_exact (schedule : ReadySchedule) : {Γ : List Family} → {family : Family} → {d e : Nat} →
    (points : OpenPoints Γ family d) → (sub : CubeSub d e) →
    {old : Environment Γ d} → {new : Environment Γ e} → old.Along new sub →
    Option.Rel (Aligned PointRow.Shape) (points.evaluate schedule sub new) ((points.instantiate old).elaborate sub)
  | _, _, _, _, .nil, _, _, _, _ => .some .nil
  | _, _, _, _, .cons face child tail, sub, old, new, along => by
    have heads : Option.Rel (Aligned (fun a b => a.1 = b.1 ∧ a.2.Shape b.2))
        (atCharts (face.subst sub) (fun chart =>
          child.evaluate schedule (sub.thenDo (clampClause chart)) (new.reindex (clampClause chart))))
        (atCharts (face.subst sub) (fun chart =>
          (child.instantiate old).elaborate (sub.thenDo (clampClause chart)))) :=
      related_table _ _ (fun chart _ => child.evaluate_exact schedule _ (along.pull (clampClause chart)))
    exact related_bind heads _ _ (fun front => related_bind (tail.evaluate_exact schedule sub along) _ _
      (fun rest =>
        .some ((front.maps pointOfChart pointOfChart (fun h => ⟨congrArg profileDimension h.1, h.2⟩)).append rest)))

end

/-- Execute the recursively checked result and return its actual stored member. -/
def OpenExpr.runRecursiveWith (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e)
    (schedule : ReadySchedule) :
    Option (family.At e) :=
  (term.evaluate schedule sub (env.reindex sub)).map (fun checked => (schedule checked).read.val)

def OpenExpr.runRecursive (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    Option (family.At e) :=
  term.runRecursiveWith env sub canonicalSchedule

theorem OpenExpr.evaluate_schedule (term : OpenExpr Γ family d) (sub : CubeSub d e)
    (env : Environment Γ e) (first second : ReadySchedule) :
    term.evaluate first sub env = term.evaluate second sub env := by
  rw [schedule_unique first second]

theorem OpenExpr.runRecursiveWith_exact (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e)
    (schedule : ReadySchedule) :
    term.runRecursiveWith env sub schedule = (term.inferAt env sub).map family.codes.denote := by
  have related := related_members (term.evaluate_exact schedule sub (env.along_reindex sub))
  simp only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def]
  rw [← related]
  apply Option.map_congr
  intro checked _
  exact (schedule checked).read.property

theorem OpenExpr.runRecursive_exact (term : OpenExpr Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    term.runRecursive env sub = (term.inferAt env sub).map family.codes.denote :=
  term.runRecursiveWith_exact env sub canonicalSchedule

theorem OpenExpr.runRecursive_reindex (term : OpenExpr Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) :
    (term.reindex sub).runRecursive (env.reindex sub) probe = term.runRecursive env (sub.thenDo probe) := by
  rw [OpenExpr.runRecursive_exact, OpenExpr.runRecursive_exact]
  exact term.inferAt_after_reindex env sub probe

/-- A successful recursively evaluated program contracts to its code atom. -/
theorem OpenExpr.evaluate_normalizes (term : OpenExpr Γ family d) (schedule : ReadySchedule)
    (sub : CubeSub d e) (env : Environment Γ e) (accepted : (term.evaluate schedule sub env).isSome = true) :
    ∃ checked, term.evaluate schedule sub env = some checked ∧
      checked.program.CutSteps (.given checked.code) ∧ (Term.given checked.code).CutTerminal := by
  let checked := (term.evaluate schedule sub env).get accepted
  exact ⟨checked, (Option.some_get accepted).symm,
    checked.program.cutNormal_reaches checked.accepted, Term.cutAtom_terminal rfl⟩

namespace RecursiveEvaluationExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def numerical : OpenExpr [] scalar 1 :=
  .closed (.ordinary (.compose () (.given 7) (.cons .top (.given 7) .nil)))

private def argument : OpenExpr [] scalar 1 := .cut numerical (.var .here)

private def acceptedSide : OpenExpr [scalar] scalar 2 :=
  .cut (.system () (.cons (.literal 1 true) (.var .here) .nil))
    (.binary (checkedBody scalar scalar) (.var .here) (.var (.there .here)))

private def rejectedSide : OpenExpr [scalar] scalar 2 :=
  .cut (.system () .nil : OpenExpr [scalar] scalar 2) (.var (.there .here))

private def cutOnSide (side : OpenExpr [scalar] scalar 2) : OpenExpr [] scalar 1 :=
  .cut argument (.compose () (.var .here) (.cons (.literal 0 true) side .nil))

private def endpoint : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun i => .literal i false

#guard ((cutOnSide acceptedSide).runRecursive empty CubeSub.identity).map (·.2) == some 7
#guard ((cutOnSide acceptedSide).runRecursive empty (reverse.thenDo endpoint)).map (·.2) == some 7
#guard ((cutOnSide rejectedSide).runRecursive empty (reverse.thenDo endpoint)).isNone
#guard ((cutOnSide rejectedSide).runRecursive empty endpoint).map (·.2) == some 7

theorem exact_at_reversed_endpoint :
    ((cutOnSide acceptedSide).reindex reverse).runRecursive (empty.reindex reverse) endpoint =
      ((cutOnSide acceptedSide).inferAt empty (reverse.thenDo endpoint)).map scalar.codes.denote :=
  ((cutOnSide acceptedSide).runRecursive_reindex empty reverse endpoint).trans
    ((cutOnSide acceptedSide).runRecursive_exact empty (reverse.thenDo endpoint))

end RecursiveEvaluationExample

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
