import CubicalSignatureDynamicDisplayedElimination
import CubicalSignatureDynamicComputationCompilation
import CubicalSignatureGeneratedDeclarationProgramScript

namespace NatCubical.Glue.Sections.SignatureDeclarationScriptInduction

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureDynamicComputationSource (State Trace)
open SignatureDynamicComputationCompilation (historyOf history_unit)
open SignatureDynamicDisplayedElimination (Methods)
open SignatureGeneratedDeclarationProgram (DeclarationScript ScriptTrace CheckedScript)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Snapshot" => State C sorts sortEq VarLabel Token

variable {current terminal : Snapshot} {script : DeclarationScript.{m,u} current}
  (trace : ScriptTrace script terminal)

noncomputable abbrev history := historyOf trace.native.2

theorem unit_exact : (history trace).unit = trace.carrierMap :=
  history_unit trace.native.2

private theorem trace_separated {current terminal : Snapshot}
    {program : SignatureDynamicComputationSource.Program.{m,u} current}
    (native : Trace program terminal) (initial : RowImage.Separated current.rows) :
    RowImage.Separated terminal.rows := by
  induction native with
  | stop => exact initial
  | extend accepted tail ih => exact ih (State.advance_separated _ accepted)

/-- Only a script without any appends can end at a base model whose
fullness and separation were not produced by the compiler. -/
def ReadyBase : Prop :=
  trace.raw.length = 0 → current.stage.Full current.rows ∧ RowImage.Separated current.rows

theorem terminal_full (ready : ReadyBase trace) : terminal.stage.Full terminal.rows := by
  cases trace with
  | stop => exact (ready rfl).1
  | extend step tail => exact tail.native.2.terminal_full (State.advance_full _ step.accepted)

theorem terminal_separated (ready : ReadyBase trace) : RowImage.Separated terminal.rows := by
  cases trace with
  | stop => exact (ready rfl).2
  | extend step tail => exact trace_separated tail.native.2 (State.advance_separated _ step.accepted)

variable (methods : Methods (history trace))

noncomputable def eliminate (ready : ReadyBase trace) : Option methods.Elimination :=
  methods.compile (terminal_full trace ready) (terminal_separated trace ready)

theorem eliminate_replay (ready : ReadyBase trace) (value : methods.Elimination) :
    eliminate trace methods ready = some value :=
  methods.compile_replay (terminal_full trace ready) (terminal_separated trace ready) value

theorem eliminate_iff (ready : ReadyBase trace) :
    (eliminate trace methods ready).isSome ↔ Nonempty methods.Elimination :=
  methods.compile_iff (terminal_full trace ready) (terminal_separated trace ready)

theorem eliminate_seed (value : methods.Elimination) :
    composeMap trace.carrierMap value.sectionValue.graph = methods.seedLift :=
  (congrArg (fun map => composeMap map value.sectionValue.graph) (unit_exact trace)).symm.trans value.onSeed

section Earlier

variable {chosen : Snapshot} (earlier : ScriptTrace.Earlier trace chosen) (value : methods.Elimination)

/-- Every visited model has a strict map into the displayed total
model of the corresponding reduct, over its actual suffix unit. -/
noncomputable def earlierRows : DemandInterpretation.Map chosen.rows (earlier.raw.reduct methods.operations.totalRows)
    (composeMap earlier.carrierMap value.sectionValue.graph) :=
  composeRows earlier.rowMap (earlier.raw.restrictMap (methods.operations.graphRows value.computes))

/-- The dependent eliminator retains evaluations at every earlier
scope, including higher-dimensional output cubes. -/
theorem earlier_evaluation {scope : DemandScope.{m,m,m} J} {i d}
    {env : scope.Env chosen.carrier} {term : DemandTerm (chosen.stage.signature.profile C) scope i d}
    {output : (chosen.carrier.carrier i).At d} (evaluates : DemandTerm.Eval chosen.rows env term output) :
    DemandTerm.Eval (earlier.raw.reduct methods.operations.totalRows)
      (env.map (composeMap earlier.carrierMap value.sectionValue.graph)) term
      (((composeMap earlier.carrierMap value.sectionValue.graph).component i).apply output) :=
  evaluates.map (earlierRows trace methods earlier value)

end Earlier

end NatCubical.Glue.Sections.SignatureDeclarationScriptInduction
