import CubicalSignatureCheckedOperationTransport
import CubicalSignatureOrderedUnion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CheckedOperationTransport

open Signature
open LedgerIteration
open OrderedUnion.CoherentRows (AtHead rowData ofData data_ext)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {source target : Signature J} {X Y : Diagram.{m,m,m} J}

/-- A change of operation indices retains an actual row table at each
head, including its inputs at the declared sorts and cube dimensions. -/
def records (move : CheckedOperationTransport source target)
    (model : DemandInterpretation (target.profile C) X) : DemandInterpretation (source.profile C) X :=
  ofData fun op => move.head_eq op ▸ rowData model (move.operation op)

private theorem atHead_reindex (model : DemandInterpretation (source.profile C) X)
    {first next : source.Operation} (same : first = next) :
    (congrArg source.head same ▸ rowData model first) = rowData model next := by
  cases same
  rfl

private theorem cast_head_trans {A B D : Head J} (ab : A = B) (bd : B = D) (data : AtHead (Z := X) A) :
    (bd ▸ (ab ▸ data : AtHead (Z := X) B) : AtHead (Z := X) D) = (ab.trans bd ▸ data) := by
  cases ab
  cases bd
  rfl

/-- Inverse operation translations recover the literal row table. -/
theorem records_roundTrip (forward : CheckedOperationTransport source target)
    (backward : CheckedOperationTransport target source)
    (retraces : ∀ op, backward.operation (forward.operation op) = op)
    (model : DemandInterpretation (source.profile C) X) :
    forward.records (backward.records model) = model := by
  apply data_ext
  intro op
  change (forward.head_eq op ▸ (backward.head_eq (forward.operation op) ▸ rowData model
    (backward.operation (forward.operation op)) : AtHead (Z := X) (target.head (forward.operation op)))) = rowData model op
  rw [cast_head_trans]
  exact atHead_reindex model (retraces op)

private structure MapAtHead (base : DiagramMap X Y) {head : Head J}
    (initial : AtHead (Z := X) head) (result : AtHead (Z := Y) head) where
  row : initial.Row → result.Row
  input : ∀ entry slot, result.input (row entry) slot =
    (base.component (head.inputs.scope.sort slot)).apply (initial.input entry slot)
  output : ∀ entry, result.output (row entry) = (base.component head.sort).apply (initial.output entry)

private def castMapAtHead {A B : Head J} (eq : A = B) {base : DiagramMap X Y}
    {initial : AtHead (Z := X) A} {result : AtHead (Z := Y) A} (map : MapAtHead base initial result) :
    MapAtHead base (eq ▸ initial) (eq ▸ result) := by
  cases eq
  exact map

variable {left : DemandInterpretation (target.profile C) X} {right : DemandInterpretation (target.profile C) Y}
  {base : DiagramMap X Y}

private def reindexMapAt (move : CheckedOperationTransport source target)
    (map : DemandInterpretation.Map left right base) (op : source.Operation) :
    MapAtHead base (rowData (move.records left) op) (rowData (move.records right) op) :=
  castMapAtHead (move.head_eq op) (initial := rowData left (move.operation op))
    (result := rowData right (move.operation op)) ⟨map.row, map.input, map.output⟩

/-- The same base map transports strict row maps, with their actual
input and output equations. -/
def rowMap (move : CheckedOperationTransport source target) (map : DemandInterpretation.Map left right base) :
    DemandInterpretation.Map (move.records left) (move.records right) base where
  row {op} := (reindexMapAt move map op).row
  input {op} := (reindexMapAt move map op).input
  output {op} := (reindexMapAt move map op).output

theorem rowMap_nonempty_iff (forward : CheckedOperationTransport source target)
    (backward : CheckedOperationTransport target source)
    (retraces : ∀ op, forward.operation (backward.operation op) = op) :
    Nonempty (DemandInterpretation.Map (forward.records left) (forward.records right) base) ↔
      Nonempty (DemandInterpretation.Map left right base) := by
  constructor
  · rintro ⟨map⟩
    have moved := backward.rowMap map
    rw [records_roundTrip backward forward retraces left, records_roundTrip backward forward retraces right] at moved
    exact ⟨moved⟩
  · rintro ⟨map⟩
    exact ⟨forward.rowMap map⟩

section Evaluation

variable (move : CheckedOperationTransport source target) (model : DemandInterpretation (target.profile C) X)
  {scope : DemandScope.{m,m,m} J} {env : scope.Env X}

private theorem eval_at_head (op : target.Operation) {head : Head J} (same : target.head op = head)
    (args : Arguments head (DemandTerm (target.profile C) scope)) (out : (X.carrier head.sort).At head.cube) :
    let data : AtHead (Z := X) head := same ▸ rowData model op
    DemandTerm.Eval model env (termApplication C op same args) out ↔
      ∃ row : data.Row, (∀ slot, DemandTerm.Eval model env (args slot) (data.input row slot)) ∧ data.output row = out := by
  cases same
  constructor
  · exact TargetEvaluation.inspect model env
  · rintro ⟨row, inputs, observed⟩
    exact observed ▸ DemandTerm.Eval.call (records := model) (env := env) (op := op) args row inputs

/-- Exact evaluation is invariant under checked operation transport.
Each call sees the same actual row and the same family of arguments. -/
theorem eval_iff {i d} (written : DemandTerm (source.profile C) scope i d) (out : (X.carrier i).At d) :
    DemandTerm.Eval (move.records model) env written out ↔
      DemandTerm.Eval model env (move.term C written) out := by
  induction written with
  | var name =>
    exact ⟨fun read => (TargetEvaluation.inspect _ _ read) ▸ .var name,
      fun read => (TargetEvaluation.inspect _ _ read) ▸ .var name⟩
  | restrict face child ih =>
    constructor
    · intro read
      obtain ⟨value, present, rfl⟩ := TargetEvaluation.inspect _ _ read
      exact .restrict face ((ih value).mp present)
    · intro read
      obtain ⟨value, present, rfl⟩ := TargetEvaluation.inspect _ _ read
      exact .restrict face ((ih value).mpr present)
  | project arrow child ih =>
    constructor
    · intro read
      obtain ⟨value, present, rfl⟩ := TargetEvaluation.inspect _ _ read
      exact .project arrow ((ih value).mp present)
    · intro read
      obtain ⟨value, present, rfl⟩ := TargetEvaluation.inspect _ _ read
      exact .project arrow ((ih value).mpr present)
  | call op args ih =>
    have atHead := eval_at_head (env := env) model (move.operation op) (move.head_eq op)
      (fun slot => move.term C (args slot)) out
    constructor
    · intro read
      obtain ⟨row, inputs, exactOutput⟩ := TargetEvaluation.inspect _ _ read
      exact atHead.mpr ⟨row, fun slot => (ih slot _).mp (inputs slot), exactOutput⟩
    · intro read
      obtain ⟨row, inputs, exactOutput⟩ := atHead.mp read
      exact exactOutput ▸ DemandTerm.Eval.call (records := move.records model) (env := env) args row
        (fun slot => (ih slot _).mpr (inputs slot))

theorem code_eval_iff {i d} (written : Code source scope i d) (out : (X.carrier i).At d) :
    DemandTerm.Eval (move.records model) env (written.lower C) out ↔
      DemandTerm.Eval model env ((move.code written).lower C) out := by
  rw [move.lower_code C written]
  exact move.eval_iff model _ out

theorem substituted_code_eval_iff {prior : DemandScope.{m,m,m} J} {i d}
    (entries : Code.Substitution source prior scope) (written : Code source prior i d) (out : (X.carrier i).At d) :
    DemandTerm.Eval (move.records model) env ((written.substitute entries).lower C) out ↔
      DemandTerm.Eval model env (((move.code written).substitute (fun slot => move.code (entries slot))).lower C) out := by
  refine (move.code_eval_iff model (written.substitute entries) out).trans ?_
  simp only [Code.lower_substitute, move.lower_code, move.term_substitute]

theorem test_iff (written : DemandTest (source.profile C) scope) :
    written.Holds (move.records model) env ↔ (move.test C written).Holds model env := by
  cases written with
  | defined child => exact exists_congr (move.eval_iff model child)
  | equal before after => exact exists_congr fun out => and_congr (move.eval_iff model before out) (move.eval_iff model after out)

/-- Membership in every computed dependent index fibre is preserved
and reflected, including fibres indexed by arbitrary small types. -/
theorem context_iff {arity : Arity J} (written : Context source arity) (values : arity.scope.Env X) :
    written.Valid (move.records model) values ↔ (move.context written).Valid model values := by
  induction written with
  | empty => exact Iff.rfl
  | @extend prior slots sorts cubes context fields ih =>
    let translated := fun slot => (fields slot).map move.index
    let earlier : prior.scope.Env X := fun name => values (.inl name)
    change (context.Valid (move.records model) earlier ∧ _) ↔ ((move.context context).Valid model earlier ∧ _)
    apply and_congr (ih earlier)
    constructor
    · intro holds moved
      let original : {tag // (fields tag).isSome} := ⟨moved.val, by simpa only [Option.isSome_map] using moved.property⟩
      have read := holds original
      have field : (translated moved.val).get moved.property =
          move.index ((fields original.val).get original.property) := Option.get_map
      dsimp only at read ⊢
      rw [field]
      exact (move.code_eval_iff (env := earlier) model _ _).mp read
    · intro holds original
      let moved : {tag // (translated tag).isSome} := ⟨original.val, by simpa only [translated, Option.isSome_map] using original.property⟩
      have read := holds moved
      have field : (translated moved.val).get moved.property =
          move.index ((fields original.val).get original.property) := Option.get_map
      dsimp only at read ⊢
      rw [field] at read
      exact (move.code_eval_iff (env := earlier) model _ _).mpr read

end Evaluation

section Fullness

open ConstructorCharts ScheduledTarget

private structure FullAt {head : Head J} (data : AtHead (Z := X) head)
    (allowed : head.inputs.scope.Env X → Prop) : Prop where
  functional : ∀ left right : data.Row, (∀ slot, data.input left slot = data.input right slot) →
    data.output left = data.output right
  eligible : ∀ values, allowed values → ∃ row, ∀ slot, data.input row slot = values slot
  reverse : ∀ row, allowed (data.input row)

private theorem fullAt_congr {head : Head J} {data : AtHead (Z := X) head}
    {p q : head.inputs.scope.Env X → Prop} (agrees : ∀ values, p values ↔ q values) : FullAt data p ↔ FullAt data q :=
  ⟨fun left => ⟨left.functional, fun values checked => left.eligible values ((agrees values).mpr checked),
    fun row => (agrees _).mp (left.reverse row)⟩,
   fun right => ⟨right.functional, fun values checked => right.eligible values ((agrees values).mp checked),
    fun row => (agrees _).mpr (right.reverse row)⟩⟩

private theorem full_iff_each {sig : Signature J} (domains : Domains sig)
    (model : DemandInterpretation (sig.profile C) X) :
    FullTarget model (domains.templates C) ↔ ∀ op, FullAt (rowData model op) ((domains.context op).Valid model) := by
  constructor
  · intro full op
    let checks := (domains.context op).valid_iff_checks model full.functional
    exact ⟨full.functional, fun values proof => full.eligible (op := op) values ((checks values).mp proof),
      fun row => (checks _).mpr (full.reverse (op := op) row)⟩
  · intro all
    have functional : TargetEvaluation.Functional model := fun {op} => (all op).functional
    exact ⟨functional, fun {op} values checks =>
      (all op).eligible values (((domains.context op).valid_iff_checks model functional values).mpr checks),
      fun {op} row => ((domains.context op).valid_iff_checks model functional _).mp ((all op).reverse row)⟩

private theorem fullAt_context_cast (model : DemandInterpretation (target.profile C) X)
    (op : target.Operation) {head : Head J} (same : target.head op = head) (context : Context target head.inputs) :
    FullAt (same ▸ rowData model op) (context.Valid model) ↔
      FullAt (rowData model op) ((cast (congrArg (fun head => Context target head.inputs) same.symm) context).Valid model) := by
  cases same
  exact Iff.rfl

variable (move : CheckedOperationTransport source target) (model : DemandInterpretation (target.profile C) X)
  {before : Domains source} {after : Domains target}

/-- Full models satisfy exactly the transported dependent domains.
Surjectivity ensures that every target operation is tested. -/
theorem full_iff (domains : ∀ op, after.context (move.operation op) = move.targetContext op (before.context op))
    (covers : ∀ op, ∃ original, move.operation original = op) :
    FullTarget (move.records model) (before.templates C) ↔ FullTarget model (after.templates C) := by
  rw [full_iff_each, full_iff_each]
  have atOperation (op : source.Operation) :
      FullAt (rowData (move.records model) op) ((before.context op).Valid (move.records model)) ↔
        FullAt (rowData model (move.operation op)) ((after.context (move.operation op)).Valid model) := by
    refine (fullAt_congr (move.context_iff model (before.context op))).trans ?_
    rw [domains op]
    exact fullAt_context_cast model (move.operation op) (move.head_eq op) (move.context (before.context op))
  constructor
  · intro full op
    obtain ⟨original, rfl⟩ := covers op
    exact (atOperation original).mp (full original)
  · intro full op
    exact (atOperation op).mpr (full (move.operation op))

end Fullness

section Laws

open PresentationEquivalence

variable (move : CheckedOperationTransport source target) (model : DemandInterpretation (target.profile C) X)

private theorem computes_at_head {i d} (op : target.Operation) {head : Head J} (same : target.head op = head)
    (face : BoundSides.CubeSub head.cube d) (arrow : J.Hom head.sort i) (term : Code target head.inputs.scope i d) :
    let data := (same ▸ rowData model op : AtHead (Z := X) head)
    Observation.Computes model (equationAt op same face arrow term) ↔
      ∀ row : data.Row, DemandTerm.Eval model (data.input row) (term.lower C)
        ((X.arrow arrow).apply ((X.carrier head.sort).restrict (data.output row) face)) := by
  cases same
  exact Iff.rfl

/-- The observed output and the law's right-hand side are transported
at the same actual row and the same restriction and sort projection. -/
theorem equation_iff {i d} (written : Equation source i d) :
    Observation.Computes (move.records model) written ↔ Observation.Computes model (move.equation written) := by
  rcases written with ⟨op,face,arrow,term⟩
  change _ ↔ Observation.Computes model (equationAt (move.operation op) (move.head_eq op) face arrow (move.code term))
  have compares := computes_at_head model (move.operation op) (move.head_eq op) face arrow (move.code term)
  dsimp only at compares
  rw [compares]
  exact forall_congr' (fun row => move.code_eval_iff (env := (move.records model).input row) model term _)

end Laws

/-- A typed presentation comparison retains every operation's context
and matches the typed observation at each law in both directions. -/
structure PresentationAlignment (move : CheckedOperationTransport source target)
    (before : Presentation source) (after : Presentation target) : Prop where
  domains : ∀ op, after.domains.context (move.operation op) = move.targetContext op (before.domains.context op)
  forward : ∀ {i d} (law : before.Law i d),
    ∃ moved : after.Law i d, after.equation moved = move.equation (before.equation law)
  backward : ∀ {i d} (law : after.Law i d),
    ∃ original : before.Law i d, after.equation law = move.equation (before.equation original)

namespace PresentationAlignment

open ConstructorCharts PresentationEquivalence

variable {move : CheckedOperationTransport source target} {before : Presentation source} {after : Presentation target}
  (alignment : PresentationAlignment move before after) (model : DemandInterpretation (target.profile C) X)

include alignment in
theorem laws_iff : before.RowsCompute (move.records model) ↔ after.RowsCompute model := by
  constructor
  · intro holds _ _ law
    obtain ⟨origin, exactLaw⟩ := alignment.backward law
    rw [exactLaw]
    exact (move.equation_iff model (before.equation origin)).mp (holds origin)
  · intro holds _ _ law
    obtain ⟨moved, exactLaw⟩ := alignment.forward law
    apply (move.equation_iff model (before.equation law)).mpr
    rw [← exactLaw]
    exact holds moved

include alignment in
theorem full_models_iff (covers : ∀ op, ∃ origin, move.operation origin = op) :
    (FullTarget (move.records model) (before.domains.templates C) ∧ before.RowsCompute (move.records model)) ↔
      (FullTarget model (after.domains.templates C) ∧ after.RowsCompute model) :=
  and_congr (move.full_iff model alignment.domains covers) (alignment.laws_iff model)

end PresentationAlignment

section FreeModels

open ConstructorCharts ScheduledTarget PresentationEquivalence
open ConstructorCharts.DefinitionalInterpretation (identityDiagram)

variable (forward : CheckedOperationTransport source target) (before : Presentation source) (after : Presentation target)
  (seed : DemandInterpretation (target.profile C) X)

local notation "Seed" => forward.records seed
local notation "LeftRows" => RelativeModel.rows before Seed
local notation "RightRows" => RelativeModel.rows after seed
local notation "LeftUnit" => RelativeModel.unit before Seed
local notation "RightUnit" => RelativeModel.unit after seed

/-- Strict comparison of the actual relative free algebras, over the
original seed and at all the checked constructor rows. -/
structure FreeComparison where
  toTarget : DiagramMap (RelativeModel.Free before Seed) (RelativeModel.Free after seed)
  toSource : DiagramMap (RelativeModel.Free after seed) (RelativeModel.Free before Seed)
  targetRows : DemandInterpretation.Map LeftRows (forward.records RightRows) toTarget
  sourceRows : DemandInterpretation.Map (forward.records RightRows) LeftRows toSource
  targetUnit : composeMap LeftUnit toTarget = RightUnit
  sourceUnit : composeMap RightUnit toSource = LeftUnit
  sourceInverse : composeMap toTarget toSource = identityDiagram _
  targetInverse : composeMap toSource toTarget = identityDiagram _

theorem compare_free (backward : CheckedOperationTransport target source)
    (sourceInverse : ∀ op, backward.operation (forward.operation op) = op)
    (targetInverse : ∀ op, forward.operation (backward.operation op) = op)
    (alignment : PresentationAlignment forward before after)
    (sourceTyped : ConsequentLaws.Typed (C := C) before) (targetTyped : ConsequentLaws.Typed (C := C) after) :
    Nonempty (FreeComparison forward before after seed) := by
  let copiedRight := forward.records RightRows
  let restoredLeft := backward.records LeftRows
  have reflects : ∀ op, ∃ original, forward.operation original = op := fun op => ⟨backward.operation op, targetInverse op⟩
  have actualLeft : FullTarget LeftRows (before.domains.templates C) ∧ before.RowsCompute LeftRows :=
    ⟨RelativeModel.full before Seed, RelativeModel.computes before Seed sourceTyped⟩
  have actualRight : FullTarget RightRows (after.domains.templates C) ∧ after.RowsCompute RightRows :=
    ⟨RelativeModel.full after seed, RelativeModel.computes after seed targetTyped⟩
  have rightModel := (alignment.full_models_iff RightRows reflects).mpr actualRight
  have recovered : forward.records restoredLeft = LeftRows := records_roundTrip forward backward sourceInverse LeftRows
  have leftModel := (alignment.full_models_iff restoredLeft reflects).mp (recovered.symm ▸ actualLeft)
  obtain ⟨there, ⟨thereRows⟩, thereUnit, _⟩ := RelativeModel.initial before Seed sourceTyped copiedRight
    rightModel.1 rightModel.2 RightUnit (forward.rowMap (RelativeModel.unitRows after seed))
  have leftSeed : DemandInterpretation.Map seed restoredLeft LeftUnit :=
    Classical.choice ((rowMap_nonempty_iff forward backward targetInverse).mp
      ⟨recovered.symm ▸ RelativeModel.unitRows before Seed⟩)
  obtain ⟨back, ⟨backRows⟩, backUnit, _⟩ := RelativeModel.initial after seed targetTyped restoredLeft
    leftModel.1 leftModel.2 LeftUnit leftSeed
  have backAtSource : DemandInterpretation.Map copiedRight LeftRows back := recovered ▸ forward.rowMap backRows
  refine ⟨⟨there, back, thereRows, backAtSource, thereUnit, backUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial before Seed sourceTyped LeftRows actualLeft.1 actualLeft.2
      LeftUnit (RelativeModel.unitRows before Seed)
    have agree : composeMap LeftUnit (composeMap there back) = LeftUnit :=
      (congrArg (fun map => composeMap map back) thereUnit).trans backUnit
    exact (unique _ (composeRows thereRows backAtSource) agree).trans (unique _ ⟨id, fun _ _ => rfl, fun _ => rfl⟩ rfl).symm
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial after seed targetTyped RightRows actualRight.1 actualRight.2
      RightUnit (RelativeModel.unitRows after seed)
    have agree : composeMap RightUnit (composeMap back there) = RightUnit :=
      (congrArg (fun map => composeMap map there) backUnit).trans thereUnit
    obtain ⟨rows⟩ := (rowMap_nonempty_iff forward backward targetInverse).mp ⟨composeRows backAtSource thereRows⟩
    exact (unique _ rows agree).trans (unique _ ⟨id, fun _ _ => rfl, fun _ => rfl⟩ rfl).symm

end FreeModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CheckedOperationTransport
