import CubicalSignatureAdaptiveSequentialAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence DeclarativeRaw
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

def Stage.Full (stage : StageType) {X : Diagram.{m,m,m} J} (rows : stage.Rows X) : Prop :=
  FullTarget rows (stage.written.domains.templates C) ∧ stage.written.RowsCompute rows

/-- A raw append request supplies its own checked header and the written
    additions. Every fresh term may address the preceding whole table. -/
structure Request (earlier : StageType) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  headers : Table.Checked sorts table
  addition : Additions (J := J) earlier.table table

namespace Request

variable {earlier : StageType} (request : Request earlier)

abbrev joined := Table.appendChecked earlier.table request.table sorts earlier.compiled.headers request.headers
abbrev written := Body.append earlier.table request.table earlier.body request.addition

structure Evidence where
  read : NewRead earlier.compiled.headers request.headers request.addition sortEq Assembly.classical
  guards : AddedChecks earlier request.headers request.addition read

/-- Run only the fresh reader and the added adaptive guard obligations.
    All earlier clauses have already been checked in their actual scope. -/
noncomputable def admit : Option request.Evidence := by
  classical
  exact do
    let read ← NewRead.check earlier.compiled.headers request.headers request.addition sortEq Assembly.classical
    if guards : AddedChecks earlier request.headers request.addition read then
      some ⟨read, guards⟩
    else
      none

theorem admit_replay (evidence : request.Evidence) : request.admit = some evidence := by
  classical
  obtain ⟨read, guards⟩ := evidence
  unfold admit
  rw [NewRead.replay _ _ _ _ _ Assembly.classical_complete read]
  change (if found : AddedChecks earlier request.headers request.addition read then
    some (⟨read, found⟩ : request.Evidence) else none) = _
  exact dite_eq_left guards

theorem evidence_iff :
    Nonempty request.Evidence ↔ (check request.written C sorts sortEq).isSome := by
  rw [check_iff_reads_and_added earlier request.headers request.addition]
  exact ⟨fun ⟨⟨read, guards⟩⟩ => ⟨read, guards⟩, fun ⟨read, guards⟩ => ⟨⟨read, guards⟩⟩⟩

theorem admit_iff : request.admit.isSome ↔ (check request.written C sorts sortEq).isSome :=
  Iff.trans ⟨fun success => ⟨request.admit.get success⟩,
    fun ⟨proof⟩ => Option.isSome_of_eq_some (request.admit_replay proof)⟩ request.evidence_iff

noncomputable abbrev next (proof : request.Evidence) :=
  append earlier request.headers request.addition proof.read proof.guards

theorem whole_replay (proof : request.Evidence) :
    check request.written C sorts sortEq = some (request.next proof).compiled :=
  replay_append earlier request.headers request.addition proof.read proof.guards

end Request

structure Step (earlier : StageType) where
  request : Request earlier
  evidence : request.Evidence

namespace Step

variable {earlier : StageType} (step : Step earlier)

abbrev headers := step.request.headers
abbrev addition := step.request.addition
noncomputable abbrev next := step.request.next step.evidence

set_option hygiene false in
local notation "Base" => step.request.joined.signature
set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → (Base).Constructor)

variable {X Y : Diagram.{m,m,m} J}

noncomputable def reduct (model : step.next.Rows X) : earlier.Rows X :=
  Relative.reduct earlier.compiled.headers step.headers model

noncomputable def restrictMap {first : step.next.Rows X} {last : step.next.Rows Y} {map : DiagramMap X Y}
    (witness : DemandInterpretation.Map first last map) :
    DemandInterpretation.Map (step.reduct first) (step.reduct last) map :=
  OperationReindex.rowMap Base OldRoot first witness

noncomputable def seedRows (original : earlier.Rows X) : step.next.Rows X :=
  Relative.seedRows earlier.compiled.headers step.headers original

theorem reduct_seedRows (original : earlier.Rows X) : step.reduct (step.seedRows original) = original := rfl

noncomputable def extendSeedMap {original : earlier.Rows X} {target : step.next.Rows Y} {map : DiagramMap X Y}
    (witness : DemandInterpretation.Map original (step.reduct target) map) :
    DemandInterpretation.Map (step.seedRows original) target map where
  row {op} entry := by
    rcases op with ⟨root | root, choice⟩
    · exact witness.row (op := ⟨root, choice⟩) entry
    · exact entry.elim
  input {op} entry slot := by
    rcases op with ⟨root | root, choice⟩
    · exact witness.input (op := ⟨root, choice⟩) entry slot
    · exact entry.elim
  output {op} entry := by
    rcases op with ⟨root | root, choice⟩
    · exact witness.output (op := ⟨root, choice⟩) entry
    · exact entry.elim

theorem retained_context (op : earlier.signature.Operation) :
    step.next.written.domains.context (OperationReindex.operation Base OldRoot op) =
      OperationReindex.context Base OldRoot (earlier.written.domains.context op) :=
  original_domains_exact earlier step.headers step.addition step.evidence.read op

theorem original_valid (target : step.next.Rows X) (op : earlier.signature.Operation)
    (env : (earlier.signature.head op).inputs.scope.Env X) :
    (earlier.written.domains.context op).Valid (step.reduct target) env ↔
      (step.next.written.domains.context (OperationReindex.operation Base OldRoot op)).Valid target env := by
  rw [retained_context step op]
  exact OperationReindex.context_iff Base OldRoot target (earlier.written.domains.context op) env

theorem reduct_full_target (target : step.next.Rows X)
    (full : FullTarget target (step.next.written.domains.templates C)) :
    FullTarget (step.reduct target) (earlier.written.domains.templates C) := by
  let view := step.reduct target
  let functional : TargetEvaluation.Functional view := fun first next => full.functional first next
  refine ⟨functional, ?_, ?_⟩
  · intro op env reads
    let selected := OperationReindex.operation Base OldRoot op
    have source := ((earlier.written.domains.context op).valid_iff_checks view functional env).mpr reads
    have actual := (step.original_valid target op env).mp source
    exact full.eligible (op := selected) env
      (((step.next.written.domains.context selected).valid_iff_checks target full.functional env).mp actual)
  · intro op row
    let selected := OperationReindex.operation Base OldRoot op
    let env := fun slot => view.input row slot
    have actual := (((step.next.written.domains.context selected).valid_iff_checks
      target full.functional env).mpr (full.reverse (op := selected) row))
    exact ((earlier.written.domains.context op).valid_iff_checks view functional env).mp
      ((step.original_valid target op env).mpr actual)

private abbrev cellEquation {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {d} {written : Named.Cell VarLabel heads d} (checked : written.Checked)
    (width : (sig.head checked.op.val).cube = d + 1) (side : Bool) :
    Signature.Equation sig (sig.head checked.op.val).sort d :=
  (IdentityConstructor.mk width (fun side => (checked.ends side).code)).equation side

private theorem equation_cast {sig : Signature J} {written : Presentation sig} {i k d}
    (law : written.Law i d) (same : i = k) :
    written.equation (same ▸ law) = (same ▸ written.equation law) := by
  cases same
  rfl


section ExactObservations

variable {Old New OL NL : Type m} {old : Table SortLabel VarLabel Token Old OL}
  {new : Table SortLabel VarLabel Token New NL}
  (before : Table.Checked sorts old) (after : Table.Checked sorts new)

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before after

include sortEq in
private theorem index_exact {i d}
    {first : Named.Equation VarLabel before.names i d}
    {next : Named.Equation VarLabel (Joined).names i d}
    (same : next = AppendCommutation.namedEquation before after first)
    (oldProof : first.Checked) (newProof : next.Checked) :
    HeaderInclusion.indexObservation newProof =
      OperationReindex.equation (Joined).signature Sum.inl (HeaderInclusion.indexObservation oldProof) := by
  cases same
  rw [AppendCommutation.scoped_equation_exact before after sortEq Assembly.classical
    Assembly.classical_complete oldProof newProof]
  exact AppendCommutation.checkedEquation_eq_operationReindex before after oldProof

include sortEq in
private theorem cell_exact {d}
    {first : Named.Cell VarLabel before.names d}
    {next : Named.Cell VarLabel (Joined).names d}
    (same : next = AppendCommutation.namedCell before after first)
    (oldProof : first.Checked) (newProof : next.Checked)
    (oldWidth : (before.signature.head oldProof.op.val).cube = d + 1)
    (newWidth : ((Joined).signature.head newProof.op.val).cube = d + 1) (side : Bool) :
    ∃ sameSort : ((Joined).signature.head newProof.op.val).sort = (before.signature.head oldProof.op.val).sort,
      (sameSort ▸ cellEquation newProof newWidth side) =
        OperationReindex.equation (Joined).signature Sum.inl (cellEquation oldProof oldWidth side) := by
  cases same
  have selected := AppendCommutation.scoped_cell_exact before after sortEq
    Assembly.classical Assembly.classical_complete oldProof newProof
  subst newProof
  refine ⟨rfl, ?_⟩
  exact AppendCommutation.typedEquation_eq_operationReindex before after (cellEquation oldProof oldWidth side)

end ExactObservations

private theorem source_equation
    {Old New OL NL : Type m} {old : Table SortLabel VarLabel Token Old OL} {new : Table SortLabel VarLabel Token New NL}
    {firstHeader : Table.Checked sorts old} {secondHeader : Table.Checked sorts new}
    {body : Body (J := J) old} {added : Additions (J := J) old new}
    {first : Named.Source VarLabel firstHeader.names}
    {next : Named.Source VarLabel (Table.appendChecked old new sorts firstHeader secondHeader).names}
    (oldRead : body.lower firstHeader sortEq Assembly.classical = some first)
    (newRead : (Body.append old new body added).lower (Table.appendChecked old new sorts firstHeader secondHeader)
      sortEq Assembly.classical = some next)
    (oldScope : first.Scoped) (newScope : next.Scoped)
    (oldGuards : AdaptiveGuards.Scoped.Conditions oldScope.directShape C)
    (newGuards : AdaptiveGuards.Scoped.Conditions newScope.directShape C)
    {i d} (law : (AdaptiveGuards.Scoped.certify oldScope.directShape oldGuards).lower.Law i d) :
    let prior := (AdaptiveGuards.Scoped.certify oldScope.directShape oldGuards).lower
    let inherited := (AdaptiveGuards.Scoped.certify newScope.directShape newGuards).lower
    ∃ retained : inherited.Law i d, inherited.equation retained =
      OperationReindex.equation (Table.appendChecked old new sorts firstHeader secondHeader).signature
        Sum.inl (prior.equation law) := by
  dsimp only
  let joined := Table.appendChecked old new sorts firstHeader secondHeader
  obtain ⟨_, firstLaws, _, firstEach, prior⟩ := body.lower_exact firstHeader sortEq Assembly.classical oldRead
  obtain ⟨_, nextLaws, _, nextEach, inherited⟩ := (Body.append old new body added).lower_exact joined
    sortEq Assembly.classical newRead
  subst first next
  cases law with
  | @index i d name =>
    let firstLaw := firstLaws ⟨i,d,name⟩
    let nextLaw := nextLaws ⟨i,d,Sum.inl name⟩
    have same : nextLaw = AppendCommutation.namedEquation firstHeader secondHeader firstLaw :=
      Option.some.inj ((nextEach ⟨i,d,Sum.inl name⟩).symm.trans
        (AppendCommutation.equation_lower_replay firstHeader secondHeader sortEq (body.index name)
          firstLaw (firstEach ⟨i,d,name⟩)))
    let before := oldScope.indices ⟨i,d,name⟩
    let after := newScope.indices ⟨i,d,Sum.inl name⟩
    refine ⟨.index (.inl name), ?_⟩
    change HeaderInclusion.indexObservation after =
      OperationReindex.equation joined.signature Sum.inl (HeaderInclusion.indexObservation before)
    exact index_exact (sortEq := sortEq) firstHeader secondHeader same before after
  | endpoint name side =>
    let before : ((body.identity name).lower firstHeader).Checked := oldScope.cells name
    let after : (((body.identity name).embed old new).lower joined).Checked := newScope.cells (Sum.inl name)
    let full := (AdaptiveGuards.Scoped.certify newScope.directShape newGuards).lower
    have same := AppendCommutation.cell_lower_commutes firstHeader secondHeader (body.identity name)
    have widthBefore := oldGuards.2.2.1 name
    have widthAfter := newGuards.2.2.1 (Sum.inl name)
    obtain ⟨sameSort, readback⟩ := cell_exact (sortEq := sortEq) firstHeader secondHeader same before after
      widthBefore widthAfter side
    let exactLaw := Presentation.Law.endpoint (written := full) (Sum.inl name) side
    refine ⟨sameSort ▸ exactLaw, ?_⟩
    exact (equation_cast exactLaw sameSort).trans readback

theorem retained_equation {i d} (law : earlier.written.Law i d) :
    ∃ retained : step.next.written.Law i d, step.next.written.equation retained =
      OperationReindex.equation Base OldRoot (earlier.written.equation law) :=
  source_equation earlier.compiled.read step.next.compiled.read earlier.compiled.scope step.next.compiled.scope
    earlier.compiled.guards step.next.compiled.guards law

theorem reduct_computes (target : step.next.Rows X) (computes : step.next.written.RowsCompute target) :
    earlier.written.RowsCompute (step.reduct target) := by
  intro i d law
  obtain ⟨retained, exact⟩ := step.retained_equation law
  apply (OperationReindex.equation_iff Base OldRoot target (earlier.written.equation law)).mpr
  exact exact ▸ computes retained

theorem reduct_full (target : step.next.Rows X) (full : step.next.Full target) : earlier.Full (step.reduct target) :=
  ⟨step.reduct_full_target target full.1, step.reduct_computes target full.2⟩

end Step

/-- A finite chain of dependent raw additions, indexed by its actual
    adaptively checked terminal source. -/
inductive Chain (original : StageType) : StageType → Type (m+1) where
  | nil : Chain original original
  | snoc {earlier : StageType} (previous : Chain original earlier) (step : Step earlier) : Chain original step.next

namespace Chain

variable {original final : StageType}

def length : ∀ {last : StageType}, Chain original last → Nat
  | _, .nil => 0
  | _, .snoc previous _ => length previous + 1

variable {X Y : Diagram.{m,m,m} J}

noncomputable def reduct : ∀ {last : StageType}, Chain original last → last.Rows X → original.Rows X
  | _, .nil, model => model
  | _, .snoc previous step, model => reduct previous (step.reduct model)

theorem reduct_full (chain : Chain original final) (model : final.Rows X) (full : final.Full model) :
    original.Full (chain.reduct model) := by
  induction chain with
  | nil => exact full
  | snoc previous step ih => exact ih (step.reduct model) (step.reduct_full model full)

noncomputable def restrictMap : ∀ {last : StageType}, (chain : Chain original last) →
    {first : last.Rows X} → {next : last.Rows Y} → {map : DiagramMap X Y} →
    DemandInterpretation.Map first next map →
    DemandInterpretation.Map (chain.reduct first) (chain.reduct next) map
  | _, .nil, _, _, _, witness => witness
  | _, .snoc previous step, _, _, _, witness => restrictMap previous (step.restrictMap witness)

/-- Seed all the inherited rows and leave each newly introduced table
    empty at its point of inclusion into the final written signature. -/
noncomputable def seedRows : ∀ {last : StageType}, Chain original last → original.Rows X → last.Rows X
  | _, .nil, originalRows => originalRows
  | _, .snoc previous step, originalRows => step.seedRows (seedRows previous originalRows)

theorem reduct_seedRows (chain : Chain original final) (model : original.Rows X) : chain.reduct (chain.seedRows model) = model := by
  induction chain with
  | nil => rfl
  | snoc previous step ih =>
    exact (congrArg previous.reduct (step.reduct_seedRows (previous.seedRows model))).trans ih

noncomputable def extendSeedMap : ∀ {last : StageType}, (chain : Chain original last) →
    {old : original.Rows X} → {new : last.Rows Y} → {map : DiagramMap X Y} →
    DemandInterpretation.Map old (chain.reduct new) map →
    DemandInterpretation.Map (chain.seedRows old) new map
  | _, .nil, _, _, _, interpretation => interpretation
  | _, .snoc previous step, _, _, _, interpretation => step.extendSeedMap (extendSeedMap previous interpretation)

/-- Read back the origin of an actual final operation, including its
    external choice. An added operation has no original address. -/
noncomputable def origin : ∀ {last : StageType}, Chain original last → last.signature.Operation → Option original.signature.Operation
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
    ⟨relativeFree _ step.headers step.addition step.evidence.read step.evidence.guards earlier.rows, relativeRows _ step.headers step.addition step.evidence.read step.evidence.guards earlier.rows⟩

noncomputable def successiveUnit : ∀ {last : StageType}, (chain : Chain original last) →
    DiagramMap X (successive seed chain).carrier
  | _, .nil => diagramIdentity
  | _, .snoc previous step =>
    composeMap (successiveUnit previous) (relativeUnit _ step.headers step.addition step.evidence.read step.evidence.guards (successive seed previous).rows)

noncomputable def successiveUnitRows : ∀ {last : StageType}, (chain : Chain original last) →
    DemandInterpretation.Map seed (chain.reduct (successive seed chain).rows) (successiveUnit seed chain)
  | _, .nil => rowIdentity seed
  | _, .snoc previous step =>
    composeRows (successiveUnitRows previous) (previous.restrictMap (relativeUnitRows _ step.headers step.addition step.evidence.read step.evidence.guards (successive seed previous).rows))

theorem successive_full (chain : Chain original final) (empty : chain.length = 0 → original.Full seed) :
    final.Full (successive seed chain).rows := by
  cases chain with
  | nil => exact empty rfl
  | snoc previous step =>
    exact relative_model _ step.headers step.addition step.evidence.read step.evidence.guards (successive seed previous).rows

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
    obtain ⟨result, ⟨rows⟩, stepAgrees, stepUnique⟩ := relative_initial _ step.headers step.addition step.evidence.read step.evidence.guards earlier.rows
      target full.1 full.2 through carry
    refine ⟨result, ⟨rows⟩, ?_, ?_⟩
    · exact (congrArg (composeMap (successiveUnit seed previous)) stepAgrees).trans originalAgrees
    · intro other rowMap agrees
      have intermediate := composeRows (relativeUnitRows _ step.headers step.addition step.evidence.read step.evidence.guards earlier.rows) (step.restrictMap rowMap)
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
    RelativeModel.computes final.written (chain.seedRows seed) final.certificate.typed⟩

theorem oneShot_initial (target : final.Rows Y) (full : final.Full target)
    (map : DiagramMap X Y) (seedMap : DemandInterpretation.Map seed (chain.reduct target) map) :
    ∃ result : DiagramMap (oneShot seed chain).carrier Y,
      Nonempty (DemandInterpretation.Map (oneShot seed chain).rows target result) ∧
      composeMap (oneShotUnit seed chain) result = map ∧
      ∀ other, DemandInterpretation.Map (oneShot seed chain).rows target other →
        composeMap (oneShotUnit seed chain) other = map → other = result :=
  RelativeModel.initial final.written (chain.seedRows seed) final.certificate.typed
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
      (⟨relativeFree _ step.headers step.addition step.evidence.read step.evidence.guards model.rows, relativeRows _ step.headers step.addition step.evidence.read step.evidence.guards model.rows⟩ : Model step.next)) ih

end Concatenation

noncomputable def embedOperation : ∀ {last : StageType}, Chain original last → original.signature.Operation → last.signature.Operation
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

noncomputable def widenContext : ∀ {last : StageType}, Chain original last →
    ∀ {arity}, Signature.Context original.signature arity → Signature.Context last.signature arity
  | _, .nil, _, context => context
  | _, .snoc previous step, _, context => OperationReindex.context step.request.joined.signature Sum.inl (widenContext previous context)

private theorem translate_context_retag {earlier : StageType} (step : Step earlier)
    {first next : Arity J} (same : first = next) (context : Signature.Context earlier.signature first) :
    OperationReindex.context step.request.joined.signature Sum.inl
      (cast (congrArg (Signature.Context earlier.signature) same) context) =
    cast (congrArg (Signature.Context step.next.signature) same)
      (OperationReindex.context step.request.joined.signature Sum.inl context) := by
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
    have marched := step.retained_context before
    exact marched.trans ((congrArg (OperationReindex.context step.request.joined.signature Sum.inl) ih).trans
      (translate_context_retag step (congrArg (fun head => head.inputs) (previous.head_embed op))
        (previous.widenContext (original.written.domains.context op))))

/-- Widen the typed observation of a written equation through every
    actual header of the chain. -/
noncomputable def widenEquation : ∀ {last : StageType}, Chain original last →
    ∀ {i d}, Signature.Equation original.signature i d → Signature.Equation last.signature i d
  | _, .nil, _, _, equation => equation
  | _, .snoc previous step, _, _, equation =>
    OperationReindex.equation step.request.joined.signature Sum.inl (widenEquation previous equation)

/-- Every original indexed or endpoint equation occurs at the final
    scope with its exact inherited observation and widened code. -/
theorem inherited_equation (chain : Chain original final) {i d} (law : original.written.Law i d) :
    ∃ retained : final.written.Law i d,
      final.written.equation retained = chain.widenEquation (original.written.equation law) := by
  induction chain with
  | nil => exact ⟨law, rfl⟩
  | @snoc earlier previous step ih =>
    obtain ⟨middle, middleEq⟩ := ih
    obtain ⟨retained, finalEq⟩ := step.retained_equation middle
    exact ⟨retained, finalEq.trans (congrArg (OperationReindex.equation step.request.joined.signature Sum.inl) middleEq)⟩


noncomputable def widenCode : ∀ {last : StageType}, Chain original last →
    ∀ {scope : DemandScope.{m,m,m} J} {i d}, Code original.signature scope i d → Code last.signature scope i d
  | _, .nil, _, _, _, value => value
  | _, .snoc previous step, _, _, _, value =>
    OperationReindex.code step.request.joined.signature Sum.inl (widenCode previous value)

/-- An old derivation in any typed prefix, including a prefix used
    only inside a newly written clause, can be transported through
    the entire chain of actual checked operation domains. -/
theorem transport_licensed (chain : Chain original final) {arity : Arity J}
    (context : Signature.Context original.signature arity) {i d}
    (value : Code original.signature arity.scope i d)
    (derived : value.Licensed original.written.domains C (AdaptiveGuards.Writer context)) :
    (chain.widenCode value).Licensed final.written.domains C (AdaptiveGuards.Writer (chain.widenContext context)) := by
  induction chain with
  | nil => exact derived
  | snoc previous step ih =>
    exact AdaptiveGuards.licensed_reindex step.request.joined.signature Sum.inl _ _
      step.retained_context (previous.widenContext context) (previous.widenCode value) ih

theorem transport_prefixes (chain : Chain original final) {arity : Arity J}
    (context : Signature.Context original.signature arity)
    (derived : AdaptiveGuards.PrefixReads (C := C) original.written.domains context) :
    AdaptiveGuards.PrefixReads (C := C) final.written.domains (chain.widenContext context) := by
  induction chain with
  | nil => exact derived
  | snoc previous step ih =>
    exact AdaptiveGuards.prefixes_reindex step.request.joined.signature Sum.inl _ _
      step.retained_context (previous.widenContext context) ih

end Chain

/-- A finite raw program chooses each next addition over the actual
    previous accepted scope. Its dependent continuation starts only
    once that raw request has been admitted. -/
inductive Program : StageType → Type (m+1) where
  | stop {source} : Program source
  | extend {source} (written : Request source)
      (rest : ∀ evidence : written.Evidence, Program (written.next evidence)) : Program source

namespace Program

/-- Run the local reader and guard test at every actual prefix. -/
noncomputable def compile : ∀ {source : StageType}, Program source →
    Option ((terminal : StageType) × Chain source terminal)
  | source, .stop => some ⟨source, .nil⟩
  | _, .extend written rest => do
    let evidence ← written.admit
    let ⟨terminal, tail⟩ ← compile (rest evidence)
    pure ⟨terminal, (Chain.snoc .nil ⟨written, evidence⟩).concat tail⟩

/-- An independently assembled certificate for each request in the
    program consists only of its local reading and fresh guards. -/
def Ready : ∀ {source : StageType}, Program source → Prop
  | _, .stop => True
  | _, .extend written rest => ∃ evidence : written.Evidence, Ready (rest evidence)

theorem compile_iff {source : StageType} (program : Program source) :
    program.compile.isSome ↔ program.Ready := by
  induction program with
  | stop => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | extend written rest ih =>
    cases chosen : written.admit with
    | none =>
      constructor
      · simp [compile, chosen]
      · rintro ⟨proof, _⟩
        rw [written.admit_replay proof] at chosen
        cases chosen
    | some proof =>
      have actual : (compile (.extend written rest)).isSome = (compile (rest proof)).isSome := by
        cases suffix : compile (rest proof) <;> simp [compile, chosen, suffix]
      rw [actual, ih proof]
      constructor
      · exact fun ready => ⟨proof, ready⟩
      · rintro ⟨other, ready⟩
        have equal := Option.some.inj ((written.admit_replay other).symm.trans chosen)
        subst other
        exact ready

end Program

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential
