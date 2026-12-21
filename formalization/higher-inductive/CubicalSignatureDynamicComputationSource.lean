import CubicalSignatureSequentialComputationSource

namespace NatCubical.Glue.Sections.SignatureDynamicComputationSource

open SignatureSequentialComputationSource (Request)
open SignatureIdentityCompiler (Context)
open SignatureGeneratedComputations
open SignatureComputedBatches (Batch)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration ScheduledTarget

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- A dynamic state keeps the actual chosen rows together with their
    currently accepted signature and carrier. -/
structure State (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj)
    (VarLabel Token : Type m) where
  stage : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
  carrier : Diagram.{m,m,m} J
  rows : stage.Rows carrier

set_option hygiene false in
local notation "Snapshot" => State C sorts sortEq VarLabel Token

namespace State

variable (current : Snapshot)

def model : AdaptiveSequential.Chain.Model current.stage := ⟨current.carrier, current.rows⟩

variable {written : Request.{m,u} current.stage current.carrier} (accepted : written.Accepted)

noncomputable abbrev enlargedSeed := SignatureAppendedComputationSemantics.seed accepted.step current.rows accepted.batch

/-- Saturate the actual current rows after adding the native computation
    batch. The next state carries this free model, including its new rows. -/
noncomputable def advance : Snapshot :=
  ⟨accepted.stage, accepted.stage.compiled.Free (current.enlargedSeed accepted),
    accepted.stage.compiled.freeRows (current.enlargedSeed accepted)⟩

noncomputable def unit : DiagramMap current.carrier (current.advance accepted).carrier :=
  accepted.stage.compiled.unit (current.enlargedSeed accepted)

noncomputable def oldRows :
    DemandInterpretation.Map current.rows (accepted.step.reduct (current.advance accepted).rows) (current.unit accepted) :=
  SignatureAppendedComputationSemantics.priorOnFree accepted.step current.rows accepted.batch

theorem advance_full : (current.advance accepted).stage.Full (current.advance accepted).rows :=
  accepted.stage.compiled.free_is_source_model (current.enlargedSeed accepted)

theorem advance_separated : RowImage.Separated (current.advance accepted).rows :=
  accepted.stage.compiled.free_separated (current.enlargedSeed accepted)

/-- The continuation can select this actual free row and use its fields
    directly as new computation inputs on the new carrier. -/
noncomputable def generatedRow (site : accepted.batch.Site) (point : accepted.batch.Parameter site) :
    (current.advance accepted).rows.Row (accepted.batch.operation site) :=
  accepted.batch.generatedRow (accepted.step.seedRows current.rows) site point

theorem generated_exact (site : accepted.batch.Site) (point : accepted.batch.Parameter site) :
    let next := current.advance accepted
    let unit := current.unit accepted
    let row := current.generatedRow accepted site point
    (∀ slot, next.rows.input row slot = (unit.component _).apply (accepted.batch.inputs site point slot)) ∧
      next.rows.output row = (unit.component _).apply (accepted.batch.value site point) :=
  accepted.batch.generated_exact (accepted.step.seedRows current.rows) site point

/-- Use a runtime whose lexical operands are interpreted in the actual
    current checked model, using its table and its row witnesses. -/
def nativeRequest {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
    {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
    {external : SignatureExternalProducts.Host.{u}}
    {full : FullTarget current.rows (current.stage.written.domains.templates C)}
    {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
    {adapter : SignatureCompleteTerms.Adapter Value}
    {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (runtime : Runtime sites environment external full supplier adapter current.carrier)
    (additions : Additions (J := J) current.stage.table (Allocated.table sites)) : Request.{m,u} current.stage current.carrier :=
  Request.ofRuntime runtime additions

end State

/-- The continuation's next request is indexed by the carrier and rows
    just produced by the accepted append. Its new assignments can be
    calculated from witnesses in that model. -/
inductive Program : Snapshot → Type (max (m+1) (u+3)) where
  | stop {current : Snapshot} : Program current
  | extend {current : Snapshot} (written : Request.{m,u} current.stage current.carrier)
      (rest : ∀ accepted : written.Accepted, Program (current.advance accepted)) : Program current

inductive Trace : ∀ {current : Snapshot}, Program.{m,u} current → Snapshot → Type (max (m+1) (u+3)) where
  | stop {current : Snapshot} : Trace (.stop (current := current)) current
  | extend {current terminal : Snapshot} {written : Request.{m,u} current.stage current.carrier}
      {rest : ∀ accepted : written.Accepted, Program (current.advance accepted)}
      (accepted : written.Accepted) (tail : Trace (rest accepted) terminal) :
    Trace (.extend written rest) terminal

namespace Trace

noncomputable def raw : ∀ {current terminal : Snapshot} {program : Program.{m,u} current},
    Trace program terminal → AdaptiveSequential.Chain current.stage terminal.stage
  | _, _, _, .stop => .nil
  | _, _, _, .extend accepted tail => (AdaptiveSequential.Chain.snoc .nil accepted.step).concat (raw tail)

/-- The successive unit maps have the actual evolving carriers as
    domain and codomain at every step. -/
noncomputable def carrierMap : ∀ {current terminal : Snapshot} {program : Program.{m,u} current},
    Trace program terminal → DiagramMap current.carrier terminal.carrier
  | current, _, _, .stop => RowImage.identity current.carrier
  | current, _, _, .extend accepted tail => composeMap (current.unit accepted) (carrierMap tail)

/-- Original rows are transported to the literal old-signature reduct
    of the terminal rows, over the composite of the actual units. -/
noncomputable def rowMap : ∀ {current terminal : Snapshot} {program : Program.{m,u} current}
    (trace : Trace program terminal),
    DemandInterpretation.Map current.rows (trace.raw.reduct terminal.rows) trace.carrierMap
  | _, _, _, .stop => ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩
  | current, terminal, _, .extend accepted tail =>
    let first : AdaptiveSequential.Chain current.stage accepted.stage := .snoc .nil accepted.step
    let agrees := first.concat_reduct tail.raw terminal.rows
    let carried := composeRows (current.oldRows accepted) (accepted.step.restrictMap (rowMap tail))
    Eq.mp (congrArg (fun rows => DemandInterpretation.Map current.rows rows
      (composeMap (current.unit accepted) tail.carrierMap)) agrees.symm) carried

theorem terminal_replays {current terminal : Snapshot} {program : Program.{m,u} current} (_ : Trace program terminal) :
    AdaptiveSequential.check terminal.stage.body C sorts sortEq = some terminal.stage.compiled :=
  terminal.stage.replays

theorem terminal_full {current terminal : Snapshot} {program : Program.{m,u} current} (trace : Trace program terminal)
    (initial : current.stage.Full current.rows) : terminal.stage.Full terminal.rows := by
  induction trace with
  | stop => exact initial
  | extend accepted tail ih => exact ih (State.advance_full _ accepted)

theorem terminal_full_of_append {current terminal : Snapshot} {program : Program.{m,u} current}
    (trace : Trace program terminal) (positive : 0 < trace.raw.length) : terminal.stage.Full terminal.rows := by
  cases trace with
  | stop => cases positive
  | extend accepted tail => exact tail.terminal_full (State.advance_full _ accepted)

end Trace

structure Checked {current : Snapshot} (program : Program.{m,u} current) where
  terminal : Snapshot
  trace : Trace program terminal

namespace Program

/-- Execute the real lexical and guarded append checks, then let the
    continuation observe their actual free result. -/
noncomputable def compile : ∀ {current : Snapshot} (program : Program.{m,u} current), Option (Checked program)
  | current, .stop => some ⟨current, .stop⟩
  | _, .extend written rest =>
    match written.check with
    | none => none
    | some accepted => (compile (rest accepted)).map (fun tail => ⟨tail.terminal, .extend accepted tail.trace⟩)

def Ready : ∀ {current : Snapshot}, Program.{m,u} current → Prop
  | _, .stop => True
  | _, .extend written rest => ∃ accepted : written.Accepted, Ready (rest accepted)

theorem compile_replay {current : Snapshot} {program : Program.{m,u} current} (accepted : Checked program) :
    compile program = some accepted := by
  obtain ⟨terminal, trace⟩ := accepted
  induction trace with
  | stop => rfl
  | extend accepted tail ih =>
    simp only [compile, Request.check_replay _ accepted, ih, Option.map_some]

theorem compile_iff {current : Snapshot} (program : Program.{m,u} current) :
    program.compile.isSome ↔ program.Ready := by
  induction program with
  | stop => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | extend written rest ih =>
    cases found : written.check with
    | none =>
      constructor
      · simp [compile, found]
      · rintro ⟨accepted, _⟩
        rw [written.check_replay accepted] at found
        cases found
    | some accepted =>
      change ((compile (.extend written rest)).isSome ↔ ∃ reading, Ready (rest reading))
      rw [compile, found, Option.isSome_map, ih accepted]
      exact ⟨fun forward => ⟨accepted, forward⟩,
        fun ⟨reading, tail⟩ => Subsingleton.elim reading accepted ▸ tail⟩

end Program

namespace Checked

variable {current : Snapshot} {program : Program.{m,u} current} (accepted : Checked program)

noncomputable abbrev raw := accepted.trace.raw
noncomputable abbrev carrierMap := accepted.trace.carrierMap
noncomputable abbrev rowMap := accepted.trace.rowMap

theorem terminal_replays : AdaptiveSequential.check accepted.terminal.stage.body C sorts sortEq =
    some accepted.terminal.stage.compiled :=
  accepted.trace.terminal_replays

end Checked

end NatCubical.Glue.Sections.SignatureDynamicComputationSource
