import CubicalNativeUnifiedCCHMJudgements
import CubicalFormationPullReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeRussell

open FormationCompiler (Derivation PullFusion)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {kind : Kind} {host : Host} {recognizer : Recognizer}

/-- A standalone Russell program retains the checked formation or
code at its original scope and every actual written mixed cut.
The index preserves the original judgment kind. -/
inductive Program (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {kind : Kind}
      {term : Source (.russell kind) n scope.dimensionCount} (original : kind.Result c)
      (checked : Derives host recognizer (_decls := decls) term (.russell kind) original) :
      Program host recognizer (Written.raw term : Written scope decls (.russell kind))
  | cut (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
      {body : Written ctx.source ctx.sourceDecls goal} (inner : Program host recognizer body) :
      Program host recognizer (Written.cut ctx body)

def Program.readback : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → {written : Written scope decls goal} → Program host recognizer written → Output scope goal
  | _, _, _, _, _, _, _, .raw original _ => original
  | _, _, _, _, _, _, _, @Program.cut _ _ ctx _ goal _ inner => pullOutput ctx.target ctx.geometry.map goal (readback inner)

theorem Program.checked {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal} (program : Program host recognizer written) :
    Written.Checks host recognizer written program.readback := by
  induction program with
  | raw original accepted => exact .raw accepted
  | cut ctx inner ih => exact .cut ih

/-- The source checker runs at the raw node. Subsequent cut layers
retain their actual dependent geometry and are interpreted at
readback or by the native schedule. -/
noncomputable def compile (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) → Option (Program host recognizer written)
  | _, _, scope, decls, mode, goal, .raw term =>
    match mode, goal, term with
    | .russell _, .russell kind, term =>
      (run host recognizer scope decls term (.russell kind)).attach.map fun checked =>
        .raw checked.val ((run_iff host recognizer term _ _).mp checked.property)
    | .synth, .synth, _ | .check, .check _, _ => none
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (compile host recognizer body).map (.cut ctx)
termination_by structural _ _ _ _ _ _ written => written

private def keep {mode : Judgement} (goal : Goal c mode) (output : Output scope goal) : Option (Output scope goal) :=
  match goal with
  | .synth | .check _ => none
  | .russell _ => some output

private theorem compile_readback_all (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (compile host recognizer written).map Program.readback = (Written.read host recognizer written).bind (keep goal) := by
  induction written with
  | @raw mode c n scope decls goal term =>
    cases goal with
    | synth =>
      simp only [compile, Option.map_none, Written.read]
      cases run host recognizer scope decls term .synth <;> rfl
    | check type =>
      simp only [compile, Option.map_none, Written.read]
      cases run host recognizer scope decls term (.check type) <;> rfl
    | russell kind =>
      simp only [compile, Written.read, Option.map_map, Function.comp_def, Program.readback]
      cases run host recognizer scope decls term (.russell kind) <;> rfl
  | original term =>
    simp only [compile, Written.read, Option.map_none]
    cases CutSource.eliminate host term <;> rfl
  | @cut mode ctx goal body ih =>
    have lifted := congrArg (Option.map (pullOutput ctx.target ctx.geometry.map goal)) ih
    simp only [compile, Written.read, Option.map_map, Function.comp_def, Program.readback] at lifted ⊢
    refine lifted.trans ?_
    cases goal <;> cases Written.read host recognizer body <;> rfl

theorem compile_readback (host : Host) (recognizer : Recognizer) (written : Written scope decls (.russell kind)) :
    (compile host recognizer written).map Program.readback = Written.read host recognizer written := by
  rw [compile_readback_all]
  cases Written.read host recognizer written <;> rfl

theorem compile_complete {written : Written scope decls (.russell kind)} {entry : kind.Result c}
    (checked : Written.Checks host recognizer written entry) :
    ∃ program, compile host recognizer written = some program ∧ program.readback = entry := by
  have reads := compile_readback host recognizer written
  rw [Written.complete host recognizer checked] at reads
  exact Option.map_eq_some_iff.mp reads

theorem compile_sound {written : Written scope decls (.russell kind)} {program : Program host recognizer written}
    (_compiled : compile host recognizer written = some program) : Written.Checks host recognizer written program.readback :=
  program.checked

/-- The native scheduler returns the whole selected fibrant family
for a formation, and the actual universe member map for a code. -/
abbrev Observation (kind : Kind) (context : Presheaf.{0}) : Type 1 :=
  match kind with
  | .formation => Small context
  | .code => Map context russellUniverse.{0}

def observe : (kind : Kind) → kind.Result c → Observation kind c
  | .formation, entry => entry.expected.type
  | .code, entry => entry.code

def graph (kind : Kind) {type : Small c} (form : Derivation c type) : ReadyCuts.Rooted (Observation kind c) :=
  match kind with
  | .formation => form.decodedGraph
  | .code => form.codeGraph

theorem graph_canonical {entry : kind.Result c} (form : Derivation c (kind.formed entry).expected.type) :
    (graph kind form).canonical = observe kind entry := by
  cases kind with
  | formation => exact form.decodedGraph_canonical
  | code => exact form.codeGraph_canonical.trans entry.quote_exact

/-- The original literal result is the index of the execution. The
terminal formation derivation lies over that same chosen family,
with a genuine sequence of directed formation fusions. -/
structure Execution (kind : Kind) (literal : kind.Result c) where
  prepared : Derivation c (kind.formed literal).expected.type
  preparation : ReductionPath PullFusion (kind.formed literal).expected.form prepared
  noFusion : ∀ next, ¬ PullFusion prepared next
  scheduled : ReadyCuts.Run (ReadyCuts.initial (graph kind prepared).program)

def execute (kind : Kind) (literal : kind.Result c) : Execution kind literal :=
  let original := (kind.formed literal).expected.form
  ⟨original.prepare, PullFusion.reachesPrepared original, PullFusion.prepared_terminal original,
    ReadyCuts.run (ReadyCuts.initial (graph kind original.prepare).program)⟩

def Execution.result {literal : kind.Result c} (execution : Execution kind literal) : Option (Observation kind c) :=
  let chosen := graph kind execution.prepared
  (execution.scheduled.target.values chosen.root).map (cast chosen.resultType)

/-- Every terminal schedule has this exact read, so the ready-order
policy does not choose a different type or universe code. -/
theorem terminal_exact {literal : kind.Result c} {form : Derivation c (kind.formed literal).expected.type}
    (state : ReadyCuts.State (graph kind form).program)
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (graph kind form).program) state) (terminal : ReadyCuts.Terminal state) :
    (state.values (graph kind form).root).map (cast (graph kind form).resultType) = some (observe kind literal) :=
  ((graph kind form).terminal_value reached terminal).trans (congrArg some (graph_canonical form))

theorem Execution.result_exact {literal : kind.Result c} (execution : Execution kind literal) :
    execution.result = some (observe kind literal) :=
  terminal_exact execution.scheduled.target execution.scheduled.trace.reaches execution.scheduled.terminal

theorem Execution.steps_exact {literal : kind.Result c} (execution : Execution kind literal) :
    execution.scheduled.nodes.length = (graph kind execution.prepared).program.count :=
  (ReadyCuts.Run.nodes_length execution.scheduled).trans (by simp [ReadyCuts.initial])

theorem Execution.separated {literal : kind.Result c} (execution : Execution kind literal) : execution.prepared.separated :=
  (PullFusion.terminal_iff_separated execution.prepared).mp execution.noFusion

theorem Execution.prepared_exact {literal : kind.Result c} (execution : Execution kind literal) :
    execution.prepared = (kind.formed literal).expected.form.prepare := by
  rw [← execution.prepared.prepare_of_separated execution.separated]
  exact (PullFusion.path_prepare_eq execution.preparation).symm

theorem Execution.code_decodes {literal : Reading c} (execution : Execution .code literal) :
    execution.result.map Russell.decodeFibrant = some literal.formed.expected.type := by
  rw [execution.result_exact]
  exact congrArg some literal.decodes

/-- Execute a twice-cut result or its composed cut. Both give the
same prepared formation over the identical chosen family. -/
theorem prepare_compose {middle new : Presheaf.{0}} (kind : Kind) (literal : kind.Result c)
    (first : Map middle c) (next : Map new middle) :
    Derivation.withType (execute kind (MixedRussell.pullResult next kind (MixedRussell.pullResult first kind literal))).prepared =
      Derivation.withType (execute kind (MixedRussell.pullResult (next.thenMap first) kind literal)).prepared := by
  cases kind <;> exact Derivation.prepare_pull_compose _ first next

theorem code_compose {middle new : Presheaf.{0}} (literal : Reading c) (first : Map middle c) (next : Map new middle) :
    (execute .code ((literal.pull first).pull next)).result =
      (execute .code (literal.pull (next.thenMap first))).result := by
  rw [Execution.result_exact, Execution.result_exact]
  rfl

def Program.execute {written : Written scope decls (.russell kind)} (program : Program host recognizer written) :
    Execution kind program.readback := NativeRussell.execute kind program.readback

/-- Execution keeps both the literal accepted source program and
its scheduled native readback rooted in the same judgment. -/
structure Run (host : Host) (recognizer : Recognizer) (written : Written scope decls (.russell kind)) where
  program : Program host recognizer written
  execution : Execution kind program.readback

noncomputable def run (host : Host) (recognizer : Recognizer) (written : Written scope decls (.russell kind)) :
    Option (Run host recognizer written) := (compile host recognizer written).map fun program => ⟨program, program.execute⟩

theorem run_complete {written : Written scope decls (.russell kind)} {entry : kind.Result c}
    (checked : Written.Checks host recognizer written entry) :
    ∃ result, run host recognizer written = some result ∧ result.program.readback = entry ∧
      result.execution.result = some (observe kind entry) := by
  obtain ⟨program, compiled, exactRead⟩ := compile_complete checked
  refine ⟨⟨program, program.execute⟩, ?_, exactRead, ?_⟩
  · rw [run, compiled]
    rfl
  · exact program.execute.result_exact.trans (congrArg (fun output => some (observe kind output)) exactRead)

theorem Run.source_checked {written : Written scope decls (.russell kind)} (result : Run host recognizer written) :
    Written.Checks host recognizer written result.program.readback := result.program.checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeRussell
