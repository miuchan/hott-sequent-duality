import CubicalSignatureAppendedComputationAssembly

namespace NatCubical.Glue.Sections.SignatureSequentialComputationSource

open SignatureGeneratedComputations
open SignatureIdentityCompiler (Context)
open SignatureComputedBatches (Batch)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- A written stage chooses the lexical host of its occurrences and
    the new guarded clauses in the actual previously accepted scope. -/
structure Request (before : Stage) (X : Diagram.{m,m,m} J) where
  signature : InterleavedSignature J
  registry : HeadResolution.Registry signature
  hostDiagram : Diagram.{m,m,m} J
  domains : Signature.Domains signature.lower
  rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) hostDiagram
  environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows
  external : SignatureExternalProducts.Host.{u}
  full : FullTarget rows (domains.templates C)
  Value : Context.{u} → Type (u+2)
  supplier : SignatureCompleteTerms.Supplier registry environment Value
  adapter : SignatureCompleteTerms.Adapter Value
  Index : Type m
  sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry
  runtime : Runtime sites environment external full supplier adapter X
  additions : Additions (J := J) before.table (Allocated.table sites)

namespace Request

variable {before : Stage} {X : Diagram.{m,m,m} J}

/-- Package an existing generated computation runtime for a source step. -/
def ofRuntime {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
    {hostDiagram : Diagram.{m,m,m} J} {domains : Signature.Domains signature.lower}
    {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) hostDiagram}
    {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
    {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
    {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
    {adapter : SignatureCompleteTerms.Adapter Value} {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (runtime : Runtime sites environment external full supplier adapter X)
    (additions : Additions (J := J) before.table (Allocated.table sites)) : Request.{m,u} before X :=
  ⟨signature, registry, hostDiagram, domains, rows, environment, external, full, Value, supplier, adapter,
    Index, sites, runtime, additions⟩

variable (written : Request.{m,u} before X)

abbrev adaptive := Allocated.request written.sites before written.additions

/-- Each successful stage retains both actual local checks. All the
    generated input tuples and values are determined by these readings. -/
structure Accepted where
  evidence : written.adaptive.Evidence
  readings : written.runtime.Readings

namespace Accepted

variable {written} (accepted : written.Accepted)

def step : AdaptiveSequential.Step before := ⟨written.adaptive, accepted.evidence⟩

noncomputable abbrev stage := accepted.step.next

noncomputable def placement : Placement written.sites accepted.stage.compiled.headers :=
  Placement.appended written.sites before.compiled.headers accepted.stage.compiled.headers
    (Allocated.admitted_header written.sites before written.additions accepted.evidence)

noncomputable def batch : Batch accepted.stage.compiled X :=
  written.runtime.toBatch accepted.stage.compiled accepted.placement accepted.readings

theorem lexical_exact (position : written.Index) :
    SignatureCompleteTerms.elaborate written.registry written.environment written.external written.full written.supplier written.adapter
      (written.sites position).context (written.runtime.locals position) (written.sites position).source.raw =
    some ((accepted.readings position).lexicalValue) :=
  (accepted.readings position).lexical_exact

theorem guarded_replay : AdaptiveSequential.check written.adaptive.written C sorts sortEq = some accepted.stage.compiled :=
  written.adaptive.whole_replay accepted.evidence

theorem compiler_replay : SignatureAppendedComputationSemantics.compile written.runtime written.additions =
    some ⟨accepted.evidence, accepted.batch⟩ := by
  unfold SignatureAppendedComputationSemantics.compile
  rw [written.adaptive.admit_replay accepted.evidence]
  change (written.runtime.install accepted.stage.compiled accepted.placement).bind _ = _
  rw [written.runtime.install_replay accepted.stage.compiled accepted.placement accepted.readings]
  rfl

theorem fresh : SignatureAppendedComputationSemantics.FreshOnly accepted.step accepted.batch :=
  SignatureAppendedComputationSemantics.compile_fresh written.runtime written.additions accepted.evidence accepted.compiler_replay

theorem tagged_operation (position : written.Index) :
    accepted.batch.operation position = Allocated.appendedOp written.sites before.compiled.headers position := rfl

theorem tagged_lookup (position : written.Index) :
    accepted.stage.compiled.headers.names.lookup (accepted.placement.name position) = some (accepted.batch.operation position) :=
  (accepted.stage.compiled.headers.names.exact _ _).mpr (accepted.placement.reference position).property

/-- Refer to an operation of the preceding checked source under its
    actual old tag in the enlarged table. -/
def inheritedOperation (operation : before.signature.Operation) : accepted.stage.signature.Operation :=
  Table.oldTyped before.table (Allocated.table written.sites) sorts before.compiled.headers written.adaptive.headers operation

theorem inherited_lookup (name : Table.HeadName (RootLabel := before.Label) (Token := Token))
    (operation : before.signature.Operation) (reading : before.compiled.headers.names.lookup name = some operation) :
    accepted.stage.compiled.headers.names.lookup (Table.oldName name) = some (accepted.inheritedOperation operation) := by
  have beforeRead := Table.lookup_old_typed before.table (Allocated.table written.sites) sorts before.compiled.headers
    written.adaptive.headers name
  change accepted.stage.compiled.headers.names.lookup (Table.oldName name) =
    (before.compiled.headers.names.lookup name).map accepted.inheritedOperation at beforeRead
  rw [beforeRead, reading, Option.map_some]

theorem generated_inheritance {old : Stage} {previous : Request.{m,u} old X} (first : previous.Accepted)
    (next : Request.{m,u} first.stage X) (continued : next.Accepted) (position : previous.Index) :
    continued.stage.compiled.headers.names.lookup (Table.oldName (first.placement.name position)) =
      some (continued.inheritedOperation (first.batch.operation position)) :=
  continued.inherited_lookup (first.placement.name position) (first.batch.operation position) (first.tagged_lookup position)

end Accepted

instance : Subsingleton written.Accepted where
  allEq first next := by
    rcases first with ⟨left, original⟩
    rcases next with ⟨right, latest⟩
    obtain rfl := Option.some.inj ((written.adaptive.admit_replay left).symm.trans (written.adaptive.admit_replay right))
    obtain rfl := Option.some.inj ((written.runtime.check_replay original).symm.trans (written.runtime.check_replay latest))
    rfl

private theorem installed_readings
    {actual : (evidence : written.adaptive.Evidence) × Batch (written.adaptive.next evidence).compiled X}
    (found : SignatureAppendedComputationSemantics.compile written.runtime written.additions = some actual) :
    ∃ selected : written.runtime.Readings, written.runtime.check = some selected ∧
      actual.2 = (Accepted.mk actual.1 selected : written.Accepted).batch := by
  rcases actual with ⟨evidence, batch⟩
  unfold SignatureAppendedComputationSemantics.compile at found
  obtain ⟨accepted, _, installed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨assigned, given, same⟩ := Option.bind_eq_some_iff.mp installed
  obtain ⟨rfl, values⟩ := Sigma.mk.inj (Option.some.inj same)
  obtain rfl := eq_of_heq values
  let target := (written.adaptive.next accepted).compiled
  let placement := Placement.appended written.sites before.compiled.headers target.headers
    (Allocated.admitted_header written.sites before written.additions accepted)
  exact written.runtime.installed_readings target placement given

/-- Run the native append and recover the lexical readings of exactly
    the installed batch, without rerunning the runtime. -/
noncomputable def check : Option written.Accepted :=
  (SignatureAppendedComputationSemantics.compile written.runtime written.additions).attach.map fun found =>
    ⟨found.val.1, Classical.choose (written.installed_readings found.property)⟩

theorem check_replay (accepted : written.Accepted) : written.check = some accepted := by
  unfold check
  rw [Option.attach_eq_some _ ⟨⟨accepted.evidence, accepted.batch⟩, accepted.compiler_replay⟩]
  exact congrArg some (Subsingleton.elim _ _)

theorem check_iff : written.check.isSome ↔ Nonempty written.Accepted :=
  ⟨fun found => ⟨written.check.get found⟩, fun ⟨accepted⟩ => Option.isSome_of_eq_some (written.check_replay accepted)⟩

theorem check_obligations : written.check.isSome ↔ written.adaptive.admit.isSome ∧
    ∀ position, (SignatureCompleteTerms.elaborate written.registry written.environment written.external written.full
      written.supplier written.adapter (written.sites position).context (written.runtime.locals position)
      (written.sites position).source.raw).isSome := by
  rw [check, Option.isSome_map, Option.isSome_attach]
  exact (SignatureAppendedComputationSemantics.compile_iff written.runtime written.additions).trans
    (and_congr Iff.rfl written.runtime.check_iff)

end Request

/-- A dependent continuation can refer to the preceding compiled header,
    its generated names, and its actual assigned input and output cubes. -/
inductive Program (X : Diagram.{m,m,m} J) : Stage → Type (max (m+1) (u+3)) where
  | stop {before : Stage} : Program X before
  | extend {before : Stage} (written : Request.{m,u} before X)
      (rest : ∀ accepted : written.Accepted, Program X accepted.stage) : Program X before

variable {X : Diagram.{m,m,m} J}

inductive Trace : ∀ {before : Stage}, Program.{m,u} X before → Stage → Type (max (m+1) (u+3)) where
  | stop {before : Stage} : Trace (.stop (before := before)) before
  | extend {before terminal : Stage} {written : Request.{m,u} before X}
      {rest : ∀ accepted : written.Accepted, Program.{m,u} X accepted.stage}
      (accepted : written.Accepted) (tail : Trace (rest accepted) terminal) :
    Trace (.extend written rest) terminal

namespace Trace

/-- Forgetting only the assigned computation values gives the existing
    adaptive chain, with the identical accepted stages and requests. -/
noncomputable def raw : ∀ {before terminal : Stage} {program : Program.{m,u} X before},
    Trace program terminal → AdaptiveSequential.Chain before terminal
  | _, _, _, .stop => .nil
  | _, _, _, .extend accepted tail => (AdaptiveSequential.Chain.snoc .nil accepted.step).concat (raw tail)

theorem terminal_replays {before terminal : Stage} {program : Program.{m,u} X before} (_ : Trace program terminal) :
    AdaptiveSequential.check terminal.body C sorts sortEq = some terminal.compiled :=
  terminal.replays

end Trace

structure Checked {before : Stage} (program : Program.{m,u} X before) where
  terminal : Stage
  trace : Trace program terminal

namespace Program

/-- Run exactly the native computation append at each visited stage. -/
noncomputable def compile : ∀ {before : Stage} (program : Program.{m,u} X before), Option (Checked program)
  | before, .stop => some ⟨before, .stop⟩
  | _, .extend written rest =>
    match written.check with
    | none => none
    | some accepted => (compile (rest accepted)).map (fun tail => ⟨tail.terminal, .extend accepted tail.trace⟩)

/-- The independently supplied evidence is precisely one pair of native
    adaptive checks and actual lexical readings at each visited stage. -/
def Ready : ∀ {before : Stage}, Program.{m,u} X before → Prop
  | _, .stop => True
  | _, .extend written rest => ∃ accepted : written.Accepted, Ready (rest accepted)

theorem compile_replay {before : Stage} {program : Program.{m,u} X before} (accepted : Checked program) :
    compile program = some accepted := by
  obtain ⟨terminal, trace⟩ := accepted
  induction trace with
  | stop => rfl
  | extend accepted tail ih =>
    simp only [compile, Request.check_replay _ accepted, ih, Option.map_some]

theorem compile_iff {before : Stage} (program : Program.{m,u} X before) :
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
      exact ⟨fun forward => ⟨accepted, forward⟩, fun ⟨reading, tail⟩ => Subsingleton.elim reading accepted ▸ tail⟩

end Program

namespace Checked

variable {before : Stage} {program : Program.{m,u} X before} (accepted : Checked program)

noncomputable abbrev raw := accepted.trace.raw

theorem terminal_replays : AdaptiveSequential.check accepted.terminal.body C sorts sortEq = some accepted.terminal.compiled :=
  accepted.trace.terminal_replays

end Checked

end NatCubical.Glue.Sections.SignatureSequentialComputationSource
