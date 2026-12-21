import CubicalSignatureDynamicComputationSource
import CubicalSignatureDynamicComputationSemantics

namespace NatCubical.Glue.Sections.SignatureDynamicComputationCompilation

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureDynamicComputationSource (State Program Trace Checked)
open SignatureDynamicComputationSemantics (History Earlier)
open SignatureSequentialComputationSource (Request)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Snapshot" => State C sorts sortEq VarLabel Token

private theorem advance_model (current : Snapshot)
    {written : Request.{m,u} current.stage current.carrier} (accepted : written.Accepted) :
    SignatureDynamicComputationSemantics.advance accepted.step current.model accepted.batch =
      (current.advance accepted).model := rfl

private noncomputable def firstHistory (current : Snapshot)
    {written : Request.{m,u} current.stage current.carrier} (accepted : written.Accepted) :
    History current.model (current.advance accepted).stage (current.advance accepted).model :=
  advance_model current accepted ▸
    History.snoc (before := current.model) .nil accepted.step accepted.batch accepted.fresh

/-- The dynamic source trace gives a semantic history with exactly its
intermediate free carriers and its checked computation batches. -/
noncomputable def historyOf : ∀ {current terminal : Snapshot} {program : Program.{m,u} current},
    Trace program terminal → History current.model terminal.stage terminal.model
  | _, _, _, .stop => .nil
  | current, _, _, .extend accepted tail => (firstHistory current accepted).concat (historyOf tail)

theorem history_raw {current terminal : Snapshot} {program : Program.{m,u} current} (trace : Trace program terminal) :
    (historyOf trace).raw = trace.raw := by
  induction trace with
  | stop => rfl
  | extend accepted tail ih =>
    rw (config := { transparency := .default }) [historyOf, History.raw_concat]
    exact congrArg (fun chain => (AdaptiveSequential.Chain.snoc .nil accepted.step).concat chain) ih

theorem history_unit {current terminal : Snapshot} {program : Program.{m,u} current} (trace : Trace program terminal) :
    (historyOf trace).unit = trace.carrierMap := by
  induction trace with
  | stop => rfl
  | extend accepted tail ih =>
    rw (config := { transparency := .default }) [historyOf, History.unit_concat, ih]
    rfl

variable {current : Snapshot} {program : Program.{m,u} current}
  (accepted : Checked program) {Y : Diagram.{m,m,m} J}
  (target : accepted.terminal.stage.Rows Y) (map : DiagramMap current.carrier Y)

/-- Factor the actual source run through a proposed target over the
original carrier. At each step the solver tests the chosen intermediate
inputs and complete output cubes of the native trace. -/
noncomputable def solve (full : accepted.terminal.stage.Full target) (separated : RowImage.Separated target) :=
  (historyOf accepted.trace).solve target full separated map

theorem solve_exact (full : accepted.terminal.stage.Full target) (separated : RowImage.Separated target) :
    (solve accepted target map full separated).isSome ↔
      ∃ factor : RowImage.Strict accepted.terminal.rows target,
        composeMap accepted.carrierMap factor.1 = map := by
  have exactSolver := (historyOf accepted.trace).solve_iff target map full separated
  constructor
  · intro found
    obtain ⟨factor⟩ := exactSolver.mp found
    have agrees := congrArg (fun source => composeMap source factor.strict.1) (history_unit accepted.trace)
    exact ⟨factor.strict, agrees.symm.trans factor.onSeed⟩
  · rintro ⟨factor, onSeed⟩
    have agrees := congrArg (fun source => composeMap source factor.1) (history_unit accepted.trace)
    exact exactSolver.mpr ⟨⟨factor, agrees.trans onSeed⟩⟩

theorem solve_unique (full : accepted.terminal.stage.Full target) (separated : RowImage.Separated target)
    (first next : RowImage.Strict accepted.terminal.rows target)
    (before : composeMap accepted.carrierMap first.1 = map) (after : composeMap accepted.carrierMap next.1 = map) :
    first = next := by
  have same := (historyOf accepted.trace).factor_unique target map full separated
    ⟨first, (history_unit accepted.trace).symm ▸ before⟩ ⟨next, (history_unit accepted.trace).symm ▸ after⟩
  exact congrArg History.Factor.strict same

end NatCubical.Glue.Sections.SignatureDynamicComputationCompilation
