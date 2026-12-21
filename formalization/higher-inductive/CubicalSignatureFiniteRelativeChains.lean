import CubicalSignatureFiniteRelativeCompilation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- A finite dependent source program reads the actual accepted
    previous declaration before selecting its next raw append. -/
inductive FiniteProgram : StageType → Type (m+1) where
  | stop {earlier : StageType} : FiniteProgram earlier
  | extend {earlier : StageType} {Root Label : Type m} {new : Table SortLabel VarLabel Token Root Label}
      {added : Additions (J := J) earlier.table new}
      (fresh : AddedLayouts added)
      (rest : (accepted : Accepted added) → FiniteProgram (Accepted.stage accepted)) :
      FiniteProgram earlier

/-- Each edge stores the actual finite compiler certificate and its
    written layout. Its target is the literal next runtime stage. -/
inductive History : StageType → StageType → Type (m+1) where
  | stop {earlier : StageType} : History earlier earlier
  | prepend {earlier terminal : StageType} {Root Label : Type m}
      {new : Table SortLabel VarLabel Token Root Label} {added : Additions (J := J) earlier.table new}
      (fresh : AddedLayouts added) (accepted : Accepted added)
      (tail : History (Accepted.stage accepted) terminal) :
      History earlier terminal

namespace History

variable {earlier middle terminal : StageType}

def length : ∀ {earlier terminal : StageType}, History earlier terminal → Nat
  | _, _, .stop => 0
  | _, _, .prepend _ _ tail => length tail + 1

/-- Continue compilation with layouts for the exact terminal body. -/
def layouts : ∀ {earlier terminal : StageType}, History earlier terminal → WrittenLayouts earlier.body → WrittenLayouts terminal.body
  | _, _, .stop, written => written
  | _, _, .prepend fresh _ tail, written => layouts tail (fresh.append written)

def concat : ∀ {earlier middle terminal : StageType}, History earlier middle → History middle terminal → History earlier terminal
  | _, _, _, .stop, suffix => suffix
  | _, _, _, .prepend fresh accepted tail, suffix => .prepend fresh accepted (concat tail suffix)

theorem concat_layouts (before : History earlier middle) (suffix : History middle terminal)
    (written : WrittenLayouts earlier.body) :
    (before.concat suffix).layouts written = suffix.layouts (before.layouts written) := by
  induction before with
  | stop => rfl
  | prepend fresh accepted tail ih => exact ih suffix (fresh.append written)

theorem concat_assoc {top : StageType} (first : History earlier middle)
    (second : History middle terminal) (last : History terminal top) :
    (first.concat second).concat last = first.concat (second.concat last) := by
  induction first with
  | stop => rfl
  | prepend fresh accepted tail ih => exact congrArg (History.prepend fresh accepted) (ih second)

end History

section StagedRequest

variable {earlier : StageType} {Root Label : Type m} {new : Table SortLabel VarLabel Token Root Label}
  (added : Additions (J := J) earlier.table new)

private def requestAt (header : Table.Checked sorts new) : AdaptiveSequential.Request earlier :=
  ⟨Root, Label, new, header, added⟩

/-- Reference one append through the original header check and local
    staged reader, including rejection before there is a fresh header. -/
noncomputable def stagedAppend : Option (Accepted (earlier := earlier) added) :=
  (Table.check sorts new Assembly.classical).bind fun header =>
    ((requestAt (earlier := earlier) added header).admit).map
      (fun evidence => ((requestAt (earlier := earlier) added header).next evidence).compiled)

theorem stagedAppend_exact :
    stagedAppend (earlier := earlier) added =
      AdaptiveSequential.check (Body.append earlier.table new earlier.body added) C sorts sortEq := by
  unfold stagedAppend
  cases found : Table.check sorts new Assembly.classical with
  | none =>
    cases compiled : AdaptiveSequential.check (Body.append earlier.table new earlier.body added) C sorts sortEq with
    | none => rfl
    | some accepted =>
      have fresh := Table.check_replay sorts new Assembly.classical Assembly.classical_complete
        (Accepted.freshHeader (earlier := earlier) accepted)
      rw [found] at fresh
      cases fresh
  | some header =>
    let written := requestAt (earlier := earlier) added header
    change written.admit.map _ = _
    cases evidence : written.admit with
    | some accepted => exact (written.whole_replay accepted).symm
    | none =>
      cases compiled : AdaptiveSequential.check (Body.append earlier.table new earlier.body added) C sorts sortEq with
      | none => rfl
      | some accepted =>
        have success : (AdaptiveSequential.check written.written C sorts sortEq).isSome :=
          Option.isSome_of_eq_some compiled
        have finds := written.admit_iff.mpr success
        rw [evidence] at finds
        cases finds

theorem staged_evidence_exact (header : Table.Checked sorts new)
    (checked : (requestAt (earlier := earlier) added header).Evidence) :
    Accepted.step (((requestAt (earlier := earlier) added header).next checked).compiled) =
      ⟨requestAt (earlier := earlier) added header, checked⟩ := by
  let request := requestAt (earlier := earlier) added header
  let proof : request.Evidence := (Accepted.step (request.next checked).compiled).evidence
  have same := Option.some.inj ((request.admit_replay proof).symm.trans (request.admit_replay checked))
  exact congrArg (AdaptiveSequential.Step.mk request) same

end StagedRequest

namespace FiniteProgram

variable (arrows : ∀ i k, DecidableEq (J.Hom i k))

/-- Only the finite source reader runs here. The next program is
    called once the actual dependent append has succeeded. -/
def execute : ∀ {earlier : StageType}, FiniteProgram earlier → WrittenLayouts earlier.body →
    Option ((terminal : StageType) × History earlier terminal)
  | earlier, .stop, _ => some ⟨earlier, .stop⟩
  | _, .extend fresh rest, written => do
    let accepted ← RelativeCompilation.execute arrows written fresh
    let ⟨terminal, tail⟩ ← execute (rest accepted) (fresh.append written)
    return ⟨terminal, .prepend fresh accepted tail⟩

/-- Run the same raw continuation against the original staged checker.
    The accepted value passed to the continuation includes the whole
    exact upper certificate. -/
noncomputable def staged :
    ∀ {earlier : StageType}, FiniteProgram earlier → Option ((terminal : StageType) × History earlier terminal)
  | earlier, .stop => some ⟨earlier, .stop⟩
  | earlier, .extend (added := added) fresh rest => do
    let accepted ← stagedAppend (earlier := earlier) added
    let ⟨terminal, tail⟩ ← staged (rest accepted)
    return ⟨terminal, .prepend fresh accepted tail⟩

/-- All accepting prefixes and the terminal certificate agree
    literally with the original staged compiler. -/
theorem execute_exact {earlier : StageType} (program : FiniteProgram earlier) (written : WrittenLayouts earlier.body) :
    execute arrows program written = staged program := by
  induction program with
  | stop => rfl
  | @extend earlier Root Label new added fresh rest ih =>
    rw [execute, staged, RelativeCompilation.execute_exact, ← stagedAppend_exact (earlier := earlier) added]
    cases checked : stagedAppend (earlier := earlier) added with
    | none => rfl
    | some accepted =>
      change (execute arrows (rest accepted) (fresh.append written)).bind _ = (staged (rest accepted)).bind _
      let rebuild (run : Option ((terminal : StageType) × History (Accepted.stage accepted) terminal)) :
          Option ((terminal : StageType) × History earlier terminal) :=
        run.bind (fun ⟨terminal, tail⟩ => some ⟨terminal, History.prepend fresh accepted tail⟩)
      exact congrArg rebuild (ih accepted (fresh.append written))

theorem execute_independent {earlier : StageType} (program : FiniteProgram earlier)
    (otherArrows : ∀ i k, DecidableEq (J.Hom i k)) (first next : WrittenLayouts earlier.body) :
    execute arrows program first = execute otherArrows program next :=
  (execute_exact arrows program first).trans (execute_exact otherArrows program next).symm

/-- Choose a second source program using the literal terminal history
    of the first program. This operation builds raw programs. -/
def thenProgram : ∀ {earlier : StageType}, FiniteProgram earlier →
    (∀ terminal, History earlier terminal → FiniteProgram terminal) → FiniteProgram earlier
  | earlier, .stop, next => next earlier .stop
  | _, .extend fresh rest, next =>
    .extend fresh fun accepted =>
      thenProgram (rest accepted) (fun terminal tail => next terminal (.prepend fresh accepted tail))

/-- Grouping the executable program preserves its complete checked
    history and uses the finite layouts returned by the first run. -/
theorem execute_thenProgram {earlier : StageType} (program : FiniteProgram earlier)
    (next : ∀ terminal, History earlier terminal → FiniteProgram terminal) (written : WrittenLayouts earlier.body) :
    execute arrows (program.thenProgram next) written =
      (execute arrows program written).bind (fun ⟨terminal, before⟩ =>
        (execute arrows (next terminal before) (before.layouts written)).map
          (fun ⟨last, after⟩ => ⟨last, before.concat after⟩)) := by
  induction program with
  | stop =>
    change execute arrows (next _ .stop) written = (execute arrows (next _ .stop) written).map id
    exact congrFun Option.map_id (execute arrows (next _ .stop) written) |>.symm
  | @extend earlier Root Label new added fresh rest ih =>
    rw [thenProgram, execute, execute]
    cases checked : RelativeCompilation.execute arrows written fresh with
    | none => rfl
    | some accepted =>
      let remaining := fun terminal tail => next terminal (History.prepend fresh accepted tail)
      let input := fresh.append written
      let prepend (run : Option ((terminal : StageType) × History (Accepted.stage accepted) terminal)) :
          Option ((terminal : StageType) × History earlier terminal) :=
        run.bind fun ⟨terminal, tail⟩ => some ⟨terminal, .prepend fresh accepted tail⟩
      change prepend (execute arrows ((rest accepted).thenProgram remaining) input) = _
      rw [ih accepted remaining input]
      change prepend ((execute arrows (rest accepted) input).bind _) =
        (prepend (execute arrows (rest accepted) input)).bind _
      cases outcome : execute arrows (rest accepted) input with
      | none => rfl
      | some first =>
        rcases first with ⟨atStage, before⟩
        dsimp only [remaining, prepend, Option.bind, History.layouts]
        cases execute arrows (next atStage (.prepend fresh accepted before)) (before.layouts input) <;> rfl

end FiniteProgram

namespace History

variable {earlier middle terminal : StageType}

private noncomputable def elementary {Root Label : Type m} {new : Table SortLabel VarLabel Token Root Label}
    {added : Additions (J := J) earlier.table new} (accepted : Accepted added) :
    AdaptiveSequential.Chain earlier (Accepted.stage accepted) :=
  Accepted.step_stage accepted ▸ .snoc .nil (Accepted.step accepted)

private theorem elementary_length {Root Label : Type m} {new : Table SortLabel VarLabel Token Root Label}
    {added : Additions (J := J) earlier.table new} (accepted : Accepted added) :
    (elementary accepted).length = 1 := by
  have transportLength {A B : StageType} (move : A = B) (prior : AdaptiveSequential.Chain earlier A) :
      ((move ▸ prior : AdaptiveSequential.Chain earlier B)).length = prior.length := by
    cases move
    rfl
  exact transportLength (Accepted.step_stage accepted) _

/-- Reflect every stored runtime certificate to its exact original
    dependent append. Each constituent source remains literally the same. -/
noncomputable def semantic : ∀ {earlier terminal : StageType},
    History earlier terminal → AdaptiveSequential.Chain earlier terminal
  | _, _, .stop => .nil
  | _, _, .prepend _ accepted tail => (elementary accepted).concat (semantic tail)

theorem semantic_length (history : History earlier terminal) :
    history.semantic.length = history.length := by
  induction history with
  | stop => rfl
  | prepend fresh accepted tail ih =>
    change ((elementary accepted).concat tail.semantic).length = tail.length + 1
    rw [AdaptiveSequential.Chain.concat_length, elementary_length, ih, Nat.add_comm]

private theorem semantic_assoc {top : StageType} (first : AdaptiveSequential.Chain earlier middle)
    (next : AdaptiveSequential.Chain middle terminal) (last : AdaptiveSequential.Chain terminal top) :
    (first.concat next).concat last = first.concat (next.concat last) := by
  induction last with
  | nil => rfl
  | snoc prior step ih => exact congrArg (fun accepted => AdaptiveSequential.Chain.snoc accepted step) ih

private theorem semantic_leftIdentity (chain : AdaptiveSequential.Chain earlier terminal) :
    AdaptiveSequential.Chain.nil.concat chain = chain := by
  induction chain with
  | nil => rfl
  | snoc prior step ih => exact congrArg (fun accepted => AdaptiveSequential.Chain.snoc accepted step) ih

theorem semantic_concat (first : History earlier middle) (next : History middle terminal) :
    (first.concat next).semantic = first.semantic.concat next.semantic := by
  induction first with
  | stop => exact (semantic_leftIdentity next.semantic).symm
  | prepend fresh accepted tail ih =>
    change (elementary accepted).concat (tail.concat next).semantic =
      ((elementary accepted).concat tail.semantic).concat next.semantic
    exact (congrArg ((elementary accepted).concat) (ih next)).trans
      (semantic_assoc (elementary accepted) tail.semantic next.semantic).symm

/-- Retain the model and the actual map from its original seed carrier
    as a single dependent value. -/
structure WithUnit (X : Diagram.{m,m,m} J) (terminal : StageType) where
  model : AdaptiveSequential.Chain.Model terminal
  unit : DiagramMap X model.carrier

private noncomputable def pointed {X : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (chain : AdaptiveSequential.Chain earlier terminal) : WithUnit X terminal :=
  ⟨chain.successive seed, chain.successiveUnit seed⟩

private noncomputable def pointedAppend {X : Diagram.{m,m,m} J}
    (last : AdaptiveSequential.Step terminal) (initial : WithUnit X terminal) : WithUnit X last.next :=
  let accepted := last.evidence
  let source := initial.model.rows
  ⟨⟨AdaptiveSequential.relativeFree _ last.headers last.addition accepted.read accepted.guards source,
    AdaptiveSequential.relativeRows _ last.headers last.addition accepted.read accepted.guards source⟩,
    composeMap initial.unit (AdaptiveSequential.relativeUnit _ last.headers last.addition accepted.read accepted.guards source)⟩

private theorem pointed_concat {X : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (first : AdaptiveSequential.Chain earlier middle) (after : AdaptiveSequential.Chain middle terminal) :
    pointed seed (first.concat after) =
      let initial := pointed seed first
      let final := pointed initial.model.rows after
      ⟨final.model, composeMap initial.unit final.unit⟩ := by
  induction after with
  | nil => rfl
  | snoc before step ih =>
    change pointedAppend step (pointed seed (first.concat before)) = _
    rw [ih]
    rfl

section Models

variable {X Y : Diagram.{m,m,m} J} (history : History earlier terminal)

theorem reduct_full (model : terminal.Rows Y) (valid : terminal.Full model) :
    earlier.Full (history.semantic.reduct model) :=
  history.semantic.reduct_full model valid

theorem inherited_equation {i d} (law : earlier.written.Law i d) :
    ∃ retained : terminal.written.Law i d,
      terminal.written.equation retained = history.semantic.widenEquation (earlier.written.equation law) :=
  history.semantic.inherited_equation law

variable (seed : earlier.Rows X)

/-- Returning to the initial signature gives the literal original
    assignment, including its table of constructor rows. -/
theorem seed_exact :
    history.semantic.reduct (history.semantic.seedRows seed) = seed :=
  history.semantic.reduct_seedRows seed

theorem original_seed_row (op : earlier.signature.Operation) :
    (history.semantic.seedRows seed).Row (history.semantic.embedOperation op) = seed.Row op := by
  rw [AdaptiveSequential.Chain.seed_row_type, history.semantic.origin_embed]

/-- The successive and one-shot constructions have mutually inverse
    underlying maps over the original seed and strict row witnesses.
    An empty history requires its seed to be full. -/
theorem free_comparison (empty : history.length = 0 → earlier.Full seed) :
    Nonempty (AdaptiveSequential.Chain.Comparison seed history.semantic) :=
  history.semantic.compare seed (fun zero => empty (history.semantic_length.symm.trans zero))

theorem free_comparison_nonempty (positive : 0 < history.length) :
    Nonempty (AdaptiveSequential.Chain.Comparison seed history.semantic) :=
  history.semantic.compare_nonempty seed (history.semantic_length.symm ▸ positive)

theorem concat_reduct (first : History earlier middle) (next : History middle terminal) (model : terminal.Rows Y) :
    (first.concat next).semantic.reduct model = first.semantic.reduct (next.semantic.reduct model) := by
  rw [semantic_concat]
  exact first.semantic.concat_reduct next.semantic model

theorem concat_seed (first : History earlier middle) (next : History middle terminal) :
    (first.concat next).semantic.seedRows seed = next.semantic.seedRows (first.semantic.seedRows seed) := by
  rw [semantic_concat]
  exact first.semantic.concat_seedRows seed next.semantic

theorem concat_successive (first : History earlier middle) (next : History middle terminal) :
    (first.concat next).semantic.successive seed = next.semantic.successive (first.semantic.successive seed).rows := by
  rw [semantic_concat]
  exact first.semantic.concat_successive seed next.semantic

noncomputable def successiveWithUnit : WithUnit X terminal :=
  pointed seed history.semantic

/-- Grouping successive accepted appends preserves the terminal model
    and composes the exact maps from the initial seed carrier. -/
theorem concat_successiveWithUnit (first : History earlier middle) (next : History middle terminal) :
    (first.concat next).successiveWithUnit seed =
      let initial := first.successiveWithUnit seed
      let final := next.successiveWithUnit initial.model.rows
      ⟨final.model, composeMap initial.unit final.unit⟩ := by
  unfold successiveWithUnit
  rw [semantic_concat]
  exact pointed_concat seed first.semantic next.semantic

end Models

end History

namespace FiniteProgram

variable {earlier : StageType}

/-- After a successful finite run, convert its exact accepting history
    to the standard semantic chain used by the model constructions. -/
noncomputable def semanticResult (run : (terminal : StageType) × History earlier terminal) :
    (terminal : StageType) × AdaptiveSequential.Chain earlier terminal :=
  ⟨run.1, run.2.semantic⟩

theorem execute_semantic_exact (arrows : ∀ i k, DecidableEq (J.Hom i k))
    (program : FiniteProgram earlier) (written : WrittenLayouts earlier.body) :
    (program.execute arrows written).map semanticResult = program.staged.map semanticResult :=
  congrArg (Option.map semanticResult) (execute_exact arrows program written)

end FiniteProgram

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation
