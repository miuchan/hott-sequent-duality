import CubicalSignatureAppendTower
import CubicalSignaturePresentationEquivalence

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget Signature PresentationEquivalence

universe m

namespace FiniteAppendTower

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
  {SortLabel VarLabel Token : Type m} (sorts : Names SortLabel J.Obj)
  (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

/-- Only already compiled stages can appear in the chain. Each block
    may have its own small root type and arbitrary dependent slots. -/
structure Stage where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  body : Body (J := J) table
  policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C
  compiled : Compiled body sortEq solver policy

variable {C sorts sortEq solver}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

namespace Stage

variable (stage : StageType)

abbrev signature : Signature J := stage.compiled.headers.signature
abbrev written : Presentation stage.signature := stage.compiled.result.certificate.lower

abbrev Rows (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (stage.signature.profile C) X

def Full {X : Diagram.{m,m,m} J} (rows : stage.Rows X) : Prop :=
  FullTarget rows (stage.written.domains.templates C) ∧ stage.written.RowsCompute rows

theorem replays (complete : solver.Complete) :
    check stage.body sortEq solver stage.policy = some stage.compiled :=
  check_replay stage.body sortEq solver stage.policy complete stage.compiled

end Stage

/-- A step is the exact accepted append of an independent addition.
    The next stage is determined by that actual compiler certificate. -/
structure Step (earlier : StageType) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  addition : Additions (J := J) earlier.table table
  headers : Table.Checked sorts table
  complete : solver.Complete
  newPolicy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked earlier.table table sorts earlier.compiled.headers headers).signature) C
  overlays : SharedPolicy.SharedSupport earlier.compiled.headers headers solver complete
    (earlier.policy earlier.compiled.headers)
  coverage : SharedPolicy.Coverage
  accepted : AcceptedModel.Checked earlier.compiled headers addition complete newPolicy overlays coverage

namespace Step

variable {earlier : StageType} (step : Step earlier)

abbrev next : StageType where
  Root := earlier.Root ⊕ step.Root
  Label := earlier.Label ⊕ step.Label
  table := Table.append earlier.table step.table
  body := Body.append earlier.table step.table earlier.body step.addition
  policy := SharedPolicy.compilerPolicy earlier.compiled.headers step.headers solver step.complete
    (earlier.policy earlier.compiled.headers) step.newPolicy step.overlays step.coverage
  compiled := AcceptedModel.compiled step.accepted

variable {X Y : Diagram.{m,m,m} J}

def reduct (model : step.next.Rows X) : earlier.Rows X :=
  Relative.reduct earlier.compiled.headers step.headers model

def restrictMap {first : step.next.Rows X} {last : step.next.Rows Y} {map : DiagramMap X Y}
    (witness : DemandInterpretation.Map first last map) :
    DemandInterpretation.Map (step.reduct first) (step.reduct last) map :=
  AcceptedModel.restrictRows (original := earlier.compiled) (after := step.headers) witness

theorem reduct_full (model : step.next.Rows X) (full : step.next.Full model) : earlier.Full (step.reduct model) :=
  ⟨AcceptedModel.reduct_full step.accepted model full.1, Tower.reduct_computes step.accepted model full.2⟩

def seedRows (original : earlier.Rows X) : step.next.Rows X :=
  Relative.seedRows earlier.compiled.headers step.headers original

theorem reduct_seedRows (original : earlier.Rows X) : step.reduct (step.seedRows original) = original := rfl

def extendSeedMap {original : earlier.Rows X} {target : step.next.Rows Y} {map : DiagramMap X Y}
    (witness : DemandInterpretation.Map original (step.reduct target) map) :
    DemandInterpretation.Map (step.seedRows original) target map :=
  (Relative.liftSeed (whole := step.accepted.scope) (guards := step.accepted.guards) witness).rows

end Step

/-- An arbitrary finite chain of the actual accepted blocks, indexed
    by its generated terminal presentation. -/
inductive Chain (original : StageType) : StageType → Type (m+1) where
  | nil : Chain original original
  | snoc {earlier : StageType} (previous : Chain original earlier) (step : Step earlier) : Chain original step.next

namespace Chain

variable {original final : StageType}

def length : ∀ {last : StageType}, Chain original last → Nat
  | _, .nil => 0
  | _, .snoc previous _ => length previous + 1

variable {X Y : Diagram.{m,m,m} J}

def reduct : ∀ {last : StageType}, Chain original last → last.Rows X → original.Rows X
  | _, .nil, model => model
  | _, .snoc previous step, model => reduct previous (step.reduct model)

theorem reduct_full (chain : Chain original final) (model : final.Rows X) (full : final.Full model) :
    original.Full (chain.reduct model) := by
  induction chain with
  | nil => exact full
  | snoc previous step ih => exact ih (step.reduct model) (step.reduct_full model full)

def restrictMap : ∀ {last : StageType}, (chain : Chain original last) →
    {first : last.Rows X} → {next : last.Rows Y} → {map : DiagramMap X Y} →
    DemandInterpretation.Map first next map →
    DemandInterpretation.Map (chain.reduct first) (chain.reduct next) map
  | _, .nil, _, _, _, witness => witness
  | _, .snoc previous step, _, _, _, witness => restrictMap previous (step.restrictMap witness)

/-- Seed all the inherited rows and leave each newly introduced table
    empty at its point of inclusion into the final written signature. -/
def seedRows : ∀ {last : StageType}, Chain original last → original.Rows X → last.Rows X
  | _, .nil, originalRows => originalRows
  | _, .snoc previous step, originalRows => step.seedRows (seedRows previous originalRows)

theorem reduct_seedRows (chain : Chain original final) (model : original.Rows X) : chain.reduct (chain.seedRows model) = model := by
  induction chain with
  | nil => rfl
  | snoc previous step ih =>
    exact (congrArg previous.reduct (step.reduct_seedRows (previous.seedRows model))).trans ih

def extendSeedMap : ∀ {last : StageType}, (chain : Chain original last) →
    {old : original.Rows X} → {new : last.Rows Y} → {map : DiagramMap X Y} →
    DemandInterpretation.Map old (chain.reduct new) map →
    DemandInterpretation.Map (chain.seedRows old) new map
  | _, .nil, _, _, _, interpretation => interpretation
  | _, .snoc previous step, _, _, _, interpretation => step.extendSeedMap (extendSeedMap previous interpretation)

/-- Read back the origin of an actual final operation, including its
    external choice. An added operation has no original address. -/
def origin : ∀ {last : StageType}, Chain original last → last.signature.Operation → Option original.signature.Operation
  | _, .nil, op => some op
  | _, .snoc previous step, op =>
    match (op : step.next.signature.Operation) with
    | ⟨.inl root, tag⟩ => origin previous ⟨root,tag⟩
    | ⟨.inr _, _⟩ => none

theorem seed_row_type (chain : Chain original final) (model : original.Rows X) (op : final.signature.Operation) :
    (chain.seedRows model).Row op =
      match chain.origin op with
      | none => PEmpty
      | some actual => model.Row actual := by
  induction chain with
  | nil => rfl
  | snoc previous step ih =>
    rcases op with ⟨old | added, tag⟩
    · exact ih ⟨old,tag⟩
    · rfl

private def diagramIdentity {V : Diagram.{m,m,m} J} : DiagramMap V V where
  component i := Map.identityMap (V.carrier i)
  commutes _ _ := rfl

private def rowIdentity {stage : StageType} {V : Diagram.{m,m,m} J} (rows : stage.Rows V) :
    DemandInterpretation.Map rows rows diagramIdentity where
  row row := row
  input _ _ := rfl
  output _ := rfl

structure Model (stage : StageType) where
  carrier : Diagram.{m,m,m} J
  rows : stage.Rows carrier

variable (seed : original.Rows X)

/-- Perform the accepted append at every step in the given finite chain. -/
noncomputable def successive : ∀ {last : StageType}, Chain original last → Model last
  | _, .nil => ⟨X,seed⟩
  | _, .snoc previous step =>
    let earlier := successive previous
    ⟨AcceptedModel.Free step.accepted earlier.rows, AcceptedModel.rows step.accepted earlier.rows⟩

noncomputable def successiveUnit : ∀ {last : StageType}, (chain : Chain original last) →
    DiagramMap X (successive seed chain).carrier
  | _, .nil => diagramIdentity
  | _, .snoc previous step =>
    composeMap (successiveUnit previous) (AcceptedModel.unit step.accepted (successive seed previous).rows)

noncomputable def successiveUnitRows : ∀ {last : StageType}, (chain : Chain original last) →
    DemandInterpretation.Map seed (chain.reduct (successive seed chain).rows) (successiveUnit seed chain)
  | _, .nil => rowIdentity seed
  | _, .snoc previous step =>
    composeRows (successiveUnitRows previous) (previous.restrictMap (AcceptedModel.unitRows step.accepted (successive seed previous).rows))

theorem successive_full (chain : Chain original final) (empty : chain.length = 0 → original.Full seed) :
    final.Full (successive seed chain).rows := by
  cases chain with
  | nil => exact empty rfl
  | snoc previous step =>
    exact ⟨AcceptedModel.full step.accepted (successive seed previous).rows,
      AcceptedModel.computes step.accepted (successive seed previous).rows⟩

/-- Any strict interpretation of the original assigned rows factors
    through the successive free model of the actual checked chain. -/
theorem successive_initial (chain : Chain original final) (target : final.Rows Y) (full : final.Full target)
    (map : DiagramMap X Y) (seedMap : DemandInterpretation.Map seed (chain.reduct target) map) :
    ∃ result : DiagramMap (successive seed chain).carrier Y,
      Nonempty (DemandInterpretation.Map (successive seed chain).rows target result) ∧
      composeMap (successiveUnit seed chain) result = map ∧
      ∀ other, DemandInterpretation.Map (successive seed chain).rows target other →
        composeMap (successiveUnit seed chain) other = map → other = result := by
  induction chain with
  | nil => exact ⟨map, ⟨seedMap⟩, rfl, fun _ _ same => same⟩
  | snoc previous step ih =>
    let earlier := successive seed previous
    obtain ⟨through, ⟨carry⟩, originalAgrees, originalUnique⟩ := ih (step.reduct target) (step.reduct_full target full) seedMap
    obtain ⟨result, ⟨rows⟩, stepAgrees, stepUnique⟩ := Relative.initial (whole := step.accepted.scope) (guards := step.accepted.guards)
      target full.1 full.2 through carry
    refine ⟨result, ⟨rows⟩, ?_, ?_⟩
    · exact (congrArg (composeMap (successiveUnit seed previous)) stepAgrees).trans originalAgrees
    · intro other rowMap agrees
      have intermediate := composeRows (AcceptedModel.unitRows step.accepted earlier.rows) (step.restrictMap rowMap)
      have previousAgrees := originalUnique _ intermediate agrees
      exact stepUnique other rowMap previousAgrees

variable (chain : Chain original final)

/-- Use the final checked presentation directly, with no newly
    introduced tables populated at the original seed. -/
noncomputable def oneShot : Model final :=
  ⟨RelativeModel.Free final.written (chain.seedRows seed), RelativeModel.rows final.written (chain.seedRows seed)⟩

noncomputable def oneShotUnit : DiagramMap X (oneShot seed chain).carrier :=
  RelativeModel.unit final.written (chain.seedRows seed)

noncomputable def oneShotUnitRows :
    DemandInterpretation.Map seed (chain.reduct (oneShot seed chain).rows) (oneShotUnit seed chain) :=
  Eq.mp (congrArg (fun rows => DemandInterpretation.Map rows (chain.reduct (oneShot seed chain).rows) (oneShotUnit seed chain))
    (chain.reduct_seedRows seed)) (chain.restrictMap (RelativeModel.unitRows final.written (chain.seedRows seed)))

theorem oneShot_full : final.Full (oneShot seed chain).rows :=
  ⟨RelativeModel.full final.written (chain.seedRows seed),
    RelativeModel.computes final.written (chain.seedRows seed) final.compiled.result.certificate.typed⟩

theorem oneShot_initial (target : final.Rows Y) (full : final.Full target)
    (map : DiagramMap X Y) (seedMap : DemandInterpretation.Map seed (chain.reduct target) map) :
    ∃ result : DiagramMap (oneShot seed chain).carrier Y,
      Nonempty (DemandInterpretation.Map (oneShot seed chain).rows target result) ∧
      composeMap (oneShotUnit seed chain) result = map ∧
      ∀ other, DemandInterpretation.Map (oneShot seed chain).rows target other →
        composeMap (oneShotUnit seed chain) other = map → other = result :=
  RelativeModel.initial final.written (chain.seedRows seed) final.compiled.result.certificate.typed
    target full.1 full.2 map (chain.extendSeedMap seedMap)

structure Comparison where
  toOneShot : DiagramMap (successive seed chain).carrier (oneShot seed chain).carrier
  toSuccessive : DiagramMap (oneShot seed chain).carrier (successive seed chain).carrier
  toOneShotRows : DemandInterpretation.Map (successive seed chain).rows (oneShot seed chain).rows toOneShot
  toSuccessiveRows : DemandInterpretation.Map (oneShot seed chain).rows (successive seed chain).rows toSuccessive
  toOneShotUnit : composeMap (successiveUnit seed chain) toOneShot = oneShotUnit seed chain
  toSuccessiveUnit : composeMap (oneShotUnit seed chain) toSuccessive = successiveUnit seed chain
  successiveInverse : composeMap toOneShot toSuccessive = diagramIdentity
  oneShotInverse : composeMap toSuccessive toOneShot = diagramIdentity

/-- All finite accepted chains have the one-shot relative free model
    over the original rows. For a zero-length chain, the original seed
    itself must already be full for this comparison to be invertible. -/
theorem compare (empty : chain.length = 0 → original.Full seed) : Nonempty (Comparison seed chain) := by
  let successiveRows := (successive seed chain).rows
  let oneRows := (oneShot seed chain).rows
  let successiveIn := successiveUnit seed chain
  let oneIn := oneShotUnit seed chain
  have successiveFull := successive_full seed chain empty
  have oneFull := oneShot_full seed chain
  obtain ⟨forward, ⟨forwardRows⟩, forwardAgrees, _⟩ := successive_initial seed chain oneRows oneFull oneIn
    (oneShotUnitRows seed chain)
  obtain ⟨backward, ⟨backwardRows⟩, backwardAgrees, _⟩ := oneShot_initial seed chain successiveRows successiveFull successiveIn
    (successiveUnitRows seed chain)
  refine ⟨⟨forward, backward, forwardRows, backwardRows, forwardAgrees, backwardAgrees, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := successive_initial seed chain successiveRows successiveFull successiveIn
      (successiveUnitRows seed chain)
    have agrees : composeMap successiveIn (composeMap forward backward) = successiveIn :=
      (congrArg (fun map => composeMap map backward) forwardAgrees).trans backwardAgrees
    exact (unique _ (composeRows forwardRows backwardRows) agrees).trans
      (unique _ (rowIdentity (stage := final) successiveRows) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := oneShot_initial seed chain oneRows oneFull oneIn (oneShotUnitRows seed chain)
    have agrees : composeMap oneIn (composeMap backward forward) = oneIn :=
      (congrArg (fun map => composeMap map forward) backwardAgrees).trans forwardAgrees
    exact (unique _ (composeRows backwardRows forwardRows) agrees).trans
      (unique _ (rowIdentity (stage := final) oneRows) rfl).symm

/-- Each of the underlying diagram maps is determined by its
    agreement with the original seed. -/
theorem Comparison.unique_maps (empty : chain.length = 0 → original.Full seed) (first next : Comparison seed chain) :
    first.toOneShot = next.toOneShot ∧ first.toSuccessive = next.toSuccessive := by
  obtain ⟨_, _, _, uniqueForward⟩ := successive_initial seed chain (oneShot seed chain).rows (oneShot_full seed chain)
    (oneShotUnit seed chain) (oneShotUnitRows seed chain)
  obtain ⟨_, _, _, uniqueBack⟩ := oneShot_initial seed chain (successive seed chain).rows (successive_full seed chain empty)
    (successiveUnit seed chain) (successiveUnitRows seed chain)
  exact ⟨(uniqueForward _ first.toOneShotRows first.toOneShotUnit).trans (uniqueForward _ next.toOneShotRows next.toOneShotUnit).symm,
    (uniqueBack _ first.toSuccessiveRows first.toSuccessiveUnit).trans (uniqueBack _ next.toSuccessiveRows next.toSuccessiveUnit).symm⟩

theorem compare_nonempty (nonempty : 0 < chain.length) : Nonempty (Comparison seed chain) :=
  compare seed chain fun impossible => (Nat.ne_of_gt nonempty impossible).elim

section Concatenation

variable {middle : StageType} (before : Chain original middle)

/-- Concatenate chains at their exact common compiled presentation. -/
def concat : ∀ {last : StageType}, Chain middle last → Chain original last
  | _, .nil => before
  | _, .snoc previous step => .snoc (concat previous) step

theorem concat_length (after : Chain middle final) : (before.concat after).length = before.length + after.length := by
  induction after with
  | nil => exact (Nat.add_zero before.length).symm
  | snoc previous step ih => exact (congrArg (fun n => n + 1) ih).trans (Nat.add_assoc _ _ _)

theorem concat_reduct (after : Chain middle final) (model : final.Rows Y) :
    (before.concat after).reduct model = before.reduct (after.reduct model) := by
  induction after with
  | nil => rfl
  | snoc previous step ih => exact ih (step.reduct model)

theorem concat_seedRows (after : Chain middle final) :
    (before.concat after).seedRows seed = after.seedRows (before.seedRows seed) := by
  induction after with
  | nil => rfl
  | snoc previous step ih => exact congrArg step.seedRows ih

/-- Grouping stages into consecutive subchains produces the same
    successive model on the terminal compiled signature. -/
theorem concat_successive (after : Chain middle final) :
    successive seed (before.concat after) = successive (successive seed before).rows after := by
  induction after with
  | nil => rfl
  | @snoc earlier previous step ih =>
    exact congrArg (fun model : Model earlier =>
      (⟨AcceptedModel.Free step.accepted model.rows, AcceptedModel.rows step.accepted model.rows⟩ : Model step.next)) ih

end Concatenation

def embedOperation : ∀ {last : StageType}, Chain original last → original.signature.Operation → last.signature.Operation
  | _, .nil, op => op
  | _, .snoc previous step, op =>
    Table.oldTyped _ _ sorts _ step.headers (embedOperation previous op)

theorem origin_embed (chain : Chain original final) (op : original.signature.Operation) :
    chain.origin (chain.embedOperation op) = some op := by
  induction chain with
  | nil => rfl
  | snoc previous step ih => exact ih

theorem head_embed (chain : Chain original final) (op : original.signature.Operation) :
    (original.signature.head op) = final.signature.head (chain.embedOperation op) := by
  induction chain with
  | nil => rfl
  | snoc previous step ih => exact ih

def widenContext : ∀ {last : StageType}, Chain original last →
    ∀ {arity}, Signature.Context original.signature arity → Signature.Context last.signature arity
  | _, .nil, _, context => context
  | _, .snoc previous step, _, context => AppendCommutation.typedContext _ step.headers (widenContext previous context)

private theorem translate_context_retag {earlier : StageType} (step : Step earlier)
    {first next : Arity J} (same : first = next) (context : Signature.Context earlier.signature first) :
    AppendCommutation.typedContext earlier.compiled.headers step.headers
      (cast (congrArg (Signature.Context earlier.signature) same) context) =
    cast (congrArg (Signature.Context step.next.signature) same)
      (AppendCommutation.typedContext earlier.compiled.headers step.headers context) := by
  cases same
  rfl

/-- The complete checked context of any original operation is the
    context obtained by widening every computed field through the chain. -/
theorem inherited_context (chain : Chain original final) (op : original.signature.Operation) :
    final.written.domains.context (chain.embedOperation op) =
      cast (congrArg (Signature.Context final.signature) (congrArg (fun head => head.inputs) (chain.head_embed op)))
        (chain.widenContext (original.written.domains.context op)) := by
  induction chain with
  | nil => rfl
  | @snoc earlier previous step ih =>
    let before := previous.embedOperation op
    have marched := AppendCommutation.original_domains earlier.compiled.headers step.headers sortEq solver step.complete
      earlier.body step.addition earlier.compiled.bodyRead step.accepted.scope.lowered
      earlier.compiled.result.named step.accepted.scope.scope before
    exact marched.trans ((congrArg (AppendCommutation.typedContext earlier.compiled.headers step.headers) ih).trans
      (translate_context_retag step (congrArg (fun head => head.inputs) (previous.head_embed op))
        (previous.widenContext (original.written.domains.context op))))

/-- Widen the typed observation of a written equation through every
    actual header of the chain. -/
def widenEquation : ∀ {last : StageType}, Chain original last →
    ∀ {i d}, Signature.Equation original.signature i d → Signature.Equation last.signature i d
  | _, .nil, _, _, equation => equation
  | _, .snoc previous step, _, _, equation =>
    Tower.widenEquation _ step.headers (widenEquation previous equation)

/-- Every original indexed or endpoint equation occurs at the final
    scope with its exact inherited observation and widened code. -/
theorem inherited_equation (chain : Chain original final) {i d} (law : original.written.Law i d) :
    ∃ retained : final.written.Law i d,
      final.written.equation retained = chain.widenEquation (original.written.equation law) := by
  induction chain with
  | nil => exact ⟨law, rfl⟩
  | @snoc earlier previous step ih =>
    obtain ⟨middle, middleEq⟩ := ih
    obtain ⟨retained, finalEq⟩ := Tower.inherited_equation earlier.compiled.headers step.headers sortEq solver
      earlier.compiled.result (AcceptedModel.compiled step.accepted).result earlier.compiled.bodyRead
      step.accepted.scope.lowered step.complete middle
    exact ⟨retained, finalEq.trans (congrArg (Tower.widenEquation earlier.compiled.headers step.headers) middleEq)⟩

end Chain

end FiniteAppendTower

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
