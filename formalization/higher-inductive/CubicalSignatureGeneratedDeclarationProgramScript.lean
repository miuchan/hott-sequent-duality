import CubicalSignatureGeneratedDeclarationProgramDriver

namespace NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram

open SignatureLexicalTypeClosure (Value)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Snapshot" => SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token

/-- The written declaration and its native lexical host live over the
    exact signature and rows of the state seen by this script step. -/
structure DeclarationSource (current : Snapshot) where
  registry : HeadResolution.Registry current.stage.compiled.headers.interleaved
  environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows
  external : SignatureExternalProducts.Host.{u}
  full : FullTarget current.rows (current.stage.written.domains.templates C)
  supplier : SignatureCompleteTerms.Supplier registry environment Value
  initial : SignatureComputationScopes.State.{u} Value
  written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))
  root : SignatureCompleteTerms.Raw registry
  address : DeclarationAddress written root
  configure : ∀ located : LocatedRoot current (environment := environment) (external := external)
    (full := full) (supplier := supplier) initial address, Configuration current located.active located.lexical

namespace DeclarationSource

variable {current : Snapshot} (source : DeclarationSource.{m,u} current)

abbrev Located := LocatedRoot current (environment := source.environment) (external := source.external)
  (full := source.full) (supplier := source.supplier) source.initial source.address

structure Step where
  located : source.Located
  prepared : Prepared current located.active located.lexical (source.configure located)
  accepted : prepared.request.Accepted

noncomputable abbrev Step.next {source : DeclarationSource.{m,u} current} (step : source.Step) :=
  current.advance step.accepted

/-- Run the actual declaration checker, the generated profile/domain
    inference and the native computation append in that order. -/
noncomputable def check : Option source.Step :=
  match locateRoot current (environment := source.environment) (external := source.external)
    (full := source.full) (supplier := source.supplier) source.initial source.address with
  | none => none
  | some located =>
    match prepare current located.active located.lexical (source.configure located) with
    | none => none
    | some prepared => prepared.request.check.map (fun accepted => ⟨located, prepared, accepted⟩)

theorem check_replay (step : source.Step) : source.check = some step := by
  unfold check
  rw [locateRoot_replay current source.initial source.address step.located]
  dsimp only
  rw [prepare_replay current step.located.active step.located.lexical (source.configure step.located) step.prepared]
  dsimp only
  rw [step.prepared.request.check_replay step.accepted]
  cases step
  rfl

theorem check_iff : source.check.isSome ↔ Nonempty source.Step :=
  ⟨fun found => ⟨source.check.get found⟩, fun ⟨step⟩ => Option.isSome_of_eq_some (source.check_replay step)⟩

end DeclarationSource

/-- Every extension is itself a written declaration check. The
    continuation receives the exact intermediate native free model. -/
inductive DeclarationScript : Snapshot → Type (max (m+1) (u+3)) where
  | stop {current : Snapshot} : DeclarationScript current
  | extend {current : Snapshot} (source : DeclarationSource.{m,u} current)
      (rest : ∀ step : source.Step, DeclarationScript step.next) : DeclarationScript current

inductive ScriptTrace : ∀ {current : Snapshot}, DeclarationScript.{m,u} current → Snapshot → Type (max (m+1) (u+3)) where
  | stop {current : Snapshot} : ScriptTrace (.stop (current := current)) current
  | extend {current terminal : Snapshot} {source : DeclarationSource.{m,u} current}
      {rest : ∀ step : source.Step, DeclarationScript.{m,u} step.next}
      (step : source.Step) (tail : ScriptTrace (rest step) terminal) : ScriptTrace (.extend source rest) terminal

structure CheckedScript {current : Snapshot} (script : DeclarationScript.{m,u} current) where
  terminal : Snapshot
  trace : ScriptTrace script terminal

namespace DeclarationScript

noncomputable def compile : ∀ {current : Snapshot} (script : DeclarationScript.{m,u} current), Option (CheckedScript script)
  | current, .stop => some ⟨current, .stop⟩
  | _, .extend source rest =>
    match source.check with
    | none => none
    | some accepted => (compile (rest accepted)).map (fun suffix => ⟨suffix.terminal, .extend accepted suffix.trace⟩)

def Ready : ∀ {current : Snapshot}, DeclarationScript.{m,u} current → Prop
  | _, .stop => True
  | _, .extend source rest => ∃ step : source.Step, Ready (rest step)

theorem compile_replay {current : Snapshot} {script : DeclarationScript.{m,u} current} (actual : CheckedScript script) :
    compile script = some actual := by
  obtain ⟨terminal, trace⟩ := actual
  induction trace with
  | stop => rfl
  | extend step tail ih => simp only [compile, DeclarationSource.check_replay _ step, ih, Option.map_some]

theorem compile_iff {current : Snapshot} (script : DeclarationScript.{m,u} current) : script.compile.isSome ↔ script.Ready := by
  induction script with
  | stop => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | extend source rest ih =>
    cases read : source.check with
    | none =>
      constructor
      · simp [compile, read]
      · rintro ⟨accepted, _⟩
        rw [source.check_replay accepted] at read
        cases read
    | some accepted =>
      change (compile (.extend source rest)).isSome ↔ ∃ step, Ready (rest step)
      rw [compile, read, Option.isSome_map, ih accepted]
      constructor
      · exact fun tail => ⟨accepted, tail⟩
      · rintro ⟨next, tail⟩
        have same := Option.some.inj ((source.check_replay next).symm.trans read)
        exact same ▸ tail

end DeclarationScript

namespace ScriptTrace

private def continueAt {current : Snapshot} {source : DeclarationSource.{m,u} current}
    (step : source.Step) (tail : SignatureDynamicComputationSource.Program.{m,u} step.next)
    (accepted : step.prepared.request.Accepted) : SignatureDynamicComputationSource.Program.{m,u} (current.advance accepted) :=
  Eq.ndrec (motive := fun accepted => SignatureDynamicComputationSource.Program.{m,u} (current.advance accepted))
    tail (Subsingleton.elim step.accepted accepted)

/-- Recover the actual native program and trace, at the same evolving
    states and with the same accepted requests and computation batches. -/
noncomputable def native : ∀ {current terminal : Snapshot} {script : DeclarationScript.{m,u} current},
    ScriptTrace script terminal →
      (program : SignatureDynamicComputationSource.Program.{m,u} current) ×
        SignatureDynamicComputationSource.Trace program terminal
  | _, _, _, .stop => ⟨.stop, .stop⟩
  | _, _, _, .extend step tail =>
    let suffix := native tail
    ⟨.extend step.prepared.request (continueAt step suffix.1), .extend step.accepted suffix.2⟩

variable {current terminal : Snapshot} {script : DeclarationScript.{m,u} current}
  (trace : ScriptTrace script terminal)

theorem native_replay : trace.native.1.compile = some ⟨terminal, trace.native.2⟩ :=
  SignatureDynamicComputationSource.Program.compile_replay _

noncomputable abbrev raw := trace.native.2.raw
noncomputable abbrev carrierMap := trace.native.2.carrierMap

noncomputable def rowMap : DemandInterpretation.Map current.rows (trace.raw.reduct terminal.rows) trace.carrierMap :=
  trace.native.2.rowMap

/-- Select any earlier state actually seen by the declaration script. -/
inductive Earlier : ∀ {current terminal : Snapshot} {script : DeclarationScript.{m,u} current},
    ScriptTrace script terminal → Snapshot → Type (max (m+1) (u+3)) where
  | here {current terminal : Snapshot} {script : DeclarationScript.{m,u} current}
      (trace : ScriptTrace script terminal) : Earlier trace current
  | later {current terminal chosen : Snapshot} {source : DeclarationSource.{m,u} current}
      {rest : ∀ step : source.Step, DeclarationScript.{m,u} step.next}
      {step : source.Step} {tail : ScriptTrace (rest step) terminal} :
      Earlier tail chosen → Earlier (ScriptTrace.extend step tail) chosen

namespace Earlier

noncomputable def suffix : ∀ {current terminal chosen : Snapshot} {script : DeclarationScript.{m,u} current}
    {trace : ScriptTrace script terminal}, Earlier trace chosen →
      (script : DeclarationScript.{m,u} chosen) × ScriptTrace script terminal
  | _, _, _, _, _, .here trace => ⟨_, trace⟩
  | _, _, _, _, _, .later earlier => suffix earlier

variable {chosen : Snapshot} {trace : ScriptTrace script terminal} (earlier : Earlier trace chosen)

noncomputable abbrev raw := earlier.suffix.2.raw
noncomputable abbrev carrierMap := earlier.suffix.2.carrierMap

/-- Maps earlier row witnesses into the terminal reduct over the actual
    composite units of the steps following that earlier model. -/
noncomputable def rowMap : DemandInterpretation.Map chosen.rows (earlier.raw.reduct terminal.rows) earlier.carrierMap :=
  earlier.suffix.2.rowMap

end Earlier

end ScriptTrace

end NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram
