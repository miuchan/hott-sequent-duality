import CubicalSignatureSequentialComputationSource
import CubicalSignatureSequentialComputationComparison

namespace NatCubical.Glue.Sections.SignatureSequentialComputationCompilation

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureSequentialComputationSource (Request Program Trace Checked)
open SignatureSequentialComputationSemantics (Chain Earlier)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {X Y : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- The compiler trace supplies the batched chain. Each assignment
comes from the actual native append recorded by the source reader. -/
noncomputable def chainOf : ∀ {before terminal : StageType} {program : Program.{m,u} X before},
    Trace program terminal → Chain X before terminal
  | _, _, _, .stop => .nil
  | _, _, _, .extend accepted tail =>
    (Chain.snoc .nil accepted.step accepted.batch accepted.fresh).concat (chainOf tail)

theorem chain_raw {before terminal : StageType} {program : Program.{m,u} X before} (trace : Trace program terminal) :
    (chainOf trace).raw = trace.raw := by
  induction trace with
  | stop => rfl
  | extend accepted tail ih =>
    rw [chainOf, Chain.raw_concat]
    exact congrArg (fun tail => (AdaptiveSequential.Chain.snoc .nil accepted.step).concat tail) ih

/-- The first successful source request is a position in the actual
terminal chain, with its original batch and subsequent widened scope. -/
noncomputable def firstStage {before terminal : StageType} {written : Request.{m,u} before X}
    {rest : ∀ accepted : written.Accepted, Program.{m,u} X accepted.stage}
    (head : written.Accepted) (tail : Trace (rest head) terminal) :
    Earlier (chainOf (Trace.extend head tail)) head.stage :=
  Earlier.beforeConcat (Chain.snoc .nil head.step head.batch head.fresh) (chainOf tail)

theorem firstStage_suffix {before terminal : StageType} {written : Request.{m,u} before X}
    {rest : ∀ accepted : written.Accepted, Program.{m,u} X accepted.stage}
    (head : written.Accepted) (tail : Trace (rest head) terminal) :
    (firstStage head tail).suffix = tail.raw :=
  (Earlier.beforeConcat_suffix (Chain.snoc .nil head.step head.batch head.fresh) (chainOf tail)).trans (chain_raw tail)

variable {before : StageType} {program : Program.{m,u} X before}
  (accepted : Checked program) (seed : before.Rows X)

noncomputable abbrev model : AdaptiveSequential.Chain.Model accepted.terminal :=
  ⟨(chainOf accepted.trace).Free seed, (chainOf accepted.trace).rows seed⟩

/-- Return the actual accepted source and its free model over the
original rows together with all checked computation assignments. -/
noncomputable def compile (program : Program.{m,u} X before) :
    Option ((checked : Checked program) × AdaptiveSequential.Chain.Model checked.terminal) :=
  program.compile.map (fun checked => ⟨checked, model checked seed⟩)

theorem compile_replay : compile seed program = some ⟨accepted, model accepted seed⟩ := by
  rw [compile, Program.compile_replay accepted]
  rfl

theorem compile_iff : (compile seed program).isSome ↔ program.Ready := by
  rw [compile, Option.isSome_map]
  exact program.compile_iff

/-- The criterion applies to a successful source run. It preserves the
input rows at the starting stage and executes every full assigned cube. -/
theorem relative_factor (destination : accepted.terminal.Rows Y) (full : accepted.terminal.Full destination)
    (separated : RowImage.Separated destination) (map : DiagramMap X Y) :
    (∃ extension : RowImage.Strict (model accepted seed).rows destination,
      composeMap ((chainOf accepted.trace).unit seed) extension.1 = map) ↔
        Nonempty (DemandInterpretation.Map seed (accepted.raw.reduct destination) map) ∧
          (chainOf accepted.trace).Realizes destination map := by
  have exactFactor := (chainOf accepted.trace).factor_iff seed destination full separated map
  rw [chain_raw accepted.trace] at exactFactor
  exact exactFactor

theorem compare_stepwise :
    Nonempty (SignatureSequentialComputationComparison.Comparison (chainOf accepted.trace) seed) :=
  SignatureSequentialComputationComparison.compare (chainOf accepted.trace) seed

end NatCubical.Glue.Sections.SignatureSequentialComputationCompilation
