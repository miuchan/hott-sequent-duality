import CubicalOpenSystemCuts
import ReadyCutDynamic

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)
open JudgementCompiler (ValueAt)

variable {Γ : List Family} {source target : Family} {d e f : Nat}

namespace CutReadback

/-- Recover the proof-relevant derivation of the already checked code. -/
def graph (checked : CheckedTerm source e) :
    ReadyCuts.Rooted (ValueAt (source.codes.denote checked.code)) := by
  have present := congrArg Option.isSome checked.accepted
  rw [Term.inferCode_exact, Option.isSome_map] at present
  let field := checked.program.infer.get present
  have found : checked.program.infer = some field := (Option.some_get present).symm
  have code : field.code = checked.code :=
    Option.some.inj ((show checked.program.inferCode = some field.code by
      rw [Term.inferCode_exact, found]
      rfl).symm.trans checked.accepted)
  let derivation : JudgementCompiler.Value source.type.family.total
      (source.codes.denote checked.code) := (congrArg (source.codes.denote (d := e)) code) ▸ field.derive
  exact derivation.compile

/-- The continuation uses an actual stored value, with no copy of the
argument's derivation behind an ordinary variable occurrence. -/
def capture (checked : CheckedTerm source e) (stored : ValueAt (source.codes.denote checked.code)) :
    Expr source e :=
  .ordinary (.known ⟨checked.code, .ready (ReadyCuts.Rooted.atom stored)⟩)

theorem capture_infer (checked : CheckedTerm source e)
    (stored : ValueAt (source.codes.denote checked.code)) (probe : CubeSub e f) :
    (capture checked stored).inferAt probe = some (source.codes.rename checked.code probe) := rfl

def continuation (body : OpenExpr (source :: Γ) target d) (env : Environment Γ d) (sub : CubeSub d e)
    (checked : CheckedTerm source e) (stored : ValueAt (source.codes.denote checked.code)) : Expr target e :=
  (body.reindex sub).instantiate (Environment.extend (env.reindex sub) (capture checked stored))

/-- Replacing the argument by its stored value commutes with every
further signed probe, including restrictions under guarded binders. -/
theorem continuation_exact (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) target d)
    (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {checked : CheckedTerm source e} (accepted : (argument.instantiate env).elaborate sub = some checked)
    (stored : ValueAt (source.codes.denote checked.code)) :
    ((continuation body env sub checked stored).inferAt probe).map target.codes.denote =
      (body.inferAt (env.extend (argument.instantiate env)) (sub.thenDo probe)).map target.codes.denote := by
  have along : Environment.Along (env.extend (argument.instantiate env))
      (Environment.extend (env.reindex sub) (capture checked stored)) sub := by
    intro family name g next
    cases name with
    | here =>
      have first : argument.inferAt env sub = some checked.code := by
        simp only [OpenExpr.inferAt, Expr.inferAt, accepted, Option.map_some]
      obtain ⟨code, found, meaning⟩ := argument.inferAt_stable env sub next first
      change ((capture checked stored).inferAt next).map source.codes.denote =
        (argument.inferAt env (sub.thenDo next)).map source.codes.denote
      rw [capture_infer, found, Option.map_some, Option.map_some, source.codes.rename_denote, meaning]
    | there old => exact env.along_reindex sub old next
  have related := body.instantiate_after_reindex probe along
  simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def, continuation]
    using related_members related

/-- A rejected continuation yields no member. An accepted continuation
executes its own checked graph and reads its stored result. -/
def continuationGraph (expression : Expr target e) : ReadyCuts.Rooted (Option (target.At e)) :=
  match expression.elaborate CubeSub.identity with
  | none => .atom none
  | some result => (graph result).map (fun stored => some stored.val)

theorem continuationGraph_exact (expression : Expr target e) :
    (continuationGraph expression).canonical =
      (expression.inferAt CubeSub.identity).map target.codes.denote := by
  unfold continuationGraph Expr.inferAt
  cases expression.elaborate CubeSub.identity with
  | none => exact ReadyCuts.Rooted.canonical_atom none
  | some found =>
    rw [ReadyCuts.Rooted.canonical_map]
    exact congrArg some (graph found).canonical.property

def runAccepted (body : OpenExpr (source :: Γ) target d) (env : Environment Γ d) (sub : CubeSub d e)
    (checked : CheckedTerm source e) :=
  ReadyCuts.DynamicCut.run (graph checked) (fun stored => continuationGraph (continuation body env sub checked stored))

theorem argument_nodes (body : OpenExpr (source :: Γ) target d) (env : Environment Γ d) (sub : CubeSub d e)
    (checked : CheckedTerm source e) :
    (runAccepted body env sub checked).firstNodes.length = (graph checked).program.count := by
  let execution := runAccepted body env sub checked
  have counted := execution.firstTrace.pending_length
  rw [ReadyCuts.terminal_eq_finished execution.head.reachable execution.head.terminal] at counted
  simpa only [ReadyCuts.initial, ReadyCuts.finished, List.length_finRange, List.length_nil, Nat.zero_add]
    using counted

def runShared (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) target d)
    (env : Environment Γ d) (sub : CubeSub d e) : Option (target.At e) :=
  ((argument.instantiate env).elaborate sub).bind fun checked => (runAccepted body env sub checked).value.2

/-- The two-stage execution checks the argument even when unused, then
agrees with substitution on both rejection and the actual member. -/
theorem runShared_exact (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) target d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    runShared argument body env sub =
      ((OpenExpr.cut argument body).inferAt env sub).map target.codes.denote := by
  rw [OpenExpr.cut_infer]
  unfold runShared
  cases found : (argument.instantiate env).elaborate sub with
  | none => simp [OpenExpr.inferAt, Expr.inferAt, found]
  | some checked =>
    have bodyExact := continuation_exact argument body env sub CubeSub.identity found (graph checked).canonical
    have resultExact := congrArg (fun result => result.2)
      (runAccepted body env sub checked).value_exact
    rw [continuationGraph_exact] at resultExact
    simp only [OpenExpr.inferAt, Expr.inferAt, found, Option.map_some, Option.bind_some] at *
    rw [resultExact]
    simpa only [cube_right_identity] using bodyExact

/-- The actual scheduler result also agrees under staged signed substitution. -/
theorem runShared_after_reindex (argument : OpenExpr Γ source d) (body : OpenExpr (source :: Γ) target d)
    (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f) :
    runShared (argument.reindex sub) (body.reindex sub) (env.reindex sub) probe =
      runShared argument body env (sub.thenDo probe) := by
  rw [runShared_exact, runShared_exact]
  exact (OpenExpr.cut argument body).inferAt_after_reindex env sub probe

namespace Example

open ComposedKanInference.Example (discreteFamily)

private abbrev scalars := discreteFamily Nat

private def empty : Environment [] d := fun {_} name => nomatch name

private def argument : OpenExpr [] scalars 1 :=
  .closed (.ordinary (.compose () (.given 7) (.cons .top (.given 7) .nil)))

private def body : OpenExpr [scalars] scalars 1 :=
  .compose () (.var .here)
    (.cons (.literal 0 true) (.system () (.cons (.literal 1 true) (.var .here) .nil)) .nil)

private def reverse : CubeSub 1 1 := fun i => .literal i false
private def endpoint : CubeSub 1 0 := fun _ => .bottom

#guard ((runShared argument body empty CubeSub.identity).map (·.2)) == some 7
#guard ((runShared argument body empty (reverse.thenDo endpoint)).map (·.2)) == some 7

private def missing : OpenExpr [] scalars 1 := .closed (.system () .nil)
private def unused : OpenExpr [scalars] scalars 1 := .closed (.ordinary (.given 9))

#guard (runShared missing unused empty CubeSub.identity).isNone
#guard (runShared argument (.system () .nil : OpenExpr [scalars] scalars 1) empty CubeSub.identity).isNone

end Example
end CutReadback
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
