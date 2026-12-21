import CubicalSignaturePresentationEquivalence
import CubicalSignatureIndependentAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts
open BoundSides (CubeSub)

universe m

namespace OperationReindex

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

/-- Reindex the root labels and retain each entire declaration, including
    its external choices and the actual dependent argument profile. -/
def indexed : Signature J where
  Constructor := Label
  declare label := base.declare (lookup label)

set_option hygiene false in
local notation "Indexed" => indexed base lookup

def operation (op : (Indexed).Operation) : base.Operation := ⟨lookup op.1, op.2⟩

theorem operation_head (op : (Indexed).Operation) :
    base.head (operation base lookup op) = (Indexed).head op := rfl

section Syntax

variable {scope : DemandScope.{m,m,m} J}

def code : ∀ {i d}, Code (Indexed) scope i d → Code base scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub child => .restrict sub (code child)
  | _, _, .project arrow child => .project arrow (code child)
  | _, _, .apply op children => .apply (operation base lookup op) (fun place => code (children place))

def rawTerm : DeclarativeRaw.Expr (Indexed) scope → DeclarativeRaw.Expr base scope
  | .var name => .var name
  | .restrict sub child => .restrict sub (rawTerm child)
  | .project arrow child => .project arrow (rawTerm child)
  | .call op children => .call (operation base lookup op) (fun place => rawTerm (children place))

def term (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i d}, DemandTerm ((Indexed).profile C) scope i d → DemandTerm (base.profile C) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub child => .restrict sub (term C child)
  | _, _, .project arrow child => .project arrow (term C child)
  | _, _, .call op children =>
    DemandTerm.call (R := base.profile C) (scope := scope) (operation base lookup op)
      (fun (place : ((Indexed).profile C).Slot op) => term C (children place))

def test (C : DiagramChain.{m,m,m,m} S J) : DemandTest ((Indexed).profile C) scope → DemandTest (base.profile C) scope
  | .defined body => .defined (term base lookup C body)
  | .equal left right => .equal (term base lookup C left) (term base lookup C right)

theorem lower_code {i d} (value : Code (Indexed) scope i d) :
    (code base lookup value).lower C = term base lookup C (value.lower C) := by
  induction value with
  | var _ => rfl
  | restrict sub _ ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | apply op _ ih =>
    exact congrArg (DemandTerm.call (R := base.profile C) (operation base lookup op)) (funext ih)

theorem raw_reads {i d} {raw : DeclarativeRaw.Expr (Indexed) scope} {value : Code (Indexed) scope i d}
    (checked : raw.Reads value) : (rawTerm base lookup raw).Reads (code base lookup value) := by
  induction checked with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call op _ ih => exact .call (operation base lookup op) ih

theorem substitute_code {dest : DemandScope.{m,m,m} J}
    (entries : Code.Substitution (Indexed) scope dest) {i d} (value : Code (Indexed) scope i d) :
    code base lookup (value.substitute entries) =
      (code base lookup value).substitute (fun place => code base lookup (entries place)) := by
  induction value with
  | var _ => rfl
  | restrict sub _ ih => exact congrArg (Code.restrict sub) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply (operation base lookup op)) (funext ih)

end Syntax

section Models

variable {X Y : Diagram.{m,m,m} J}
  (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)

def records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Indexed).profile C) X where
  Row op := model.Row (operation base lookup op)
  input row slot := model.input row slot
  output row := model.output row

def rowMap {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) Y}
    {map : DiagramMap X Y} (carries : DemandInterpretation.Map model target map) :
    DemandInterpretation.Map (records base lookup model) (records base lookup target) map where
  row row := carries.row row
  input row slot := carries.input row slot
  output row := carries.output row

variable {scope : DemandScope.{m,m,m} J} {env : scope.Env X}

theorem eval_iff {i d} (written : DemandTerm ((Indexed).profile C) scope i d) (value : (X.carrier i).At d) :
    DemandTerm.Eval (records base lookup model) env written value ↔
      DemandTerm.Eval model env (term base lookup C written) value := by
  constructor
  · intro read
    induction read with
    | var name => exact .var name
    | restrict sub _ ih => exact .restrict sub ih
    | project arrow _ ih => exact .project arrow ih
    | @call op children row _ ih =>
      exact DemandTerm.Eval.call (records := model) (env := env) (op := operation base lookup op)
        (fun place => term base lookup C (children place)) row ih
  · induction written with
    | var name =>
      intro read
      exact (TargetEvaluation.inspect model env read) ▸ DemandTerm.Eval.var name
    | restrict sub child ih =>
      intro read
      obtain ⟨point, earlier, rfl⟩ := TargetEvaluation.inspect model env read
      exact .restrict sub (ih point earlier)
    | project arrow child ih =>
      intro read
      obtain ⟨point, earlier, rfl⟩ := TargetEvaluation.inspect model env read
      exact .project arrow (ih point earlier)
    | call op children ih =>
      intro read
      obtain ⟨row, each, rfl⟩ := TargetEvaluation.inspect model env read
      exact DemandTerm.Eval.call (records := records base lookup model) (env := env) children row
        (fun place => ih place _ (each place))

theorem code_eval_iff {i d} (written : Code (Indexed) scope i d) (value : (X.carrier i).At d) :
    DemandTerm.Eval (records base lookup model) env (written.lower C) value ↔
      DemandTerm.Eval model env ((code base lookup written).lower C) value := by
  rw [lower_code]
  exact eval_iff base lookup model _ _

theorem test_iff (written : DemandTest ((Indexed).profile C) scope) :
    written.Holds (records base lookup model) env ↔ (test base lookup C written).Holds model env := by
  cases written with
  | defined body => exact exists_congr (eval_iff base lookup model body)
  | equal left right =>
    exact exists_congr fun value => and_congr (eval_iff base lookup model left value) (eval_iff base lookup model right value)

end Models

section Scopes

def index {prior : Arity J} {sort cube} (written : IndexAt (Indexed) prior.scope sort cube) :
    IndexAt base prior.scope sort cube :=
  ⟨written.parent, written.indexCube, written.project, written.restrict, code base lookup written.expected⟩

def context : ∀ {arity}, Context (Indexed) arity → Context base arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (context earlier) (fun place => (fields place).map (index base lookup))

def rawIndex {prior : Arity J} {sort cube} (written : DeclarativeRaw.Index (Indexed) prior sort cube) :
    DeclarativeRaw.Index base prior sort cube :=
  ⟨written.parent, written.dimension, written.arrow, written.face, rawTerm base lookup written.expected⟩

def telescope : ∀ {arity}, DeclarativeRaw.Telescope (Indexed) arity → DeclarativeRaw.Telescope base arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (telescope earlier) (fun place => (fields place).map (rawIndex base lookup))

theorem raw_erase {scope : DemandScope.{m,m,m} J} {i d} (written : Code (Indexed) scope i d) :
    rawTerm base lookup (DeclarativeRaw.Expr.erase written) = DeclarativeRaw.Expr.erase (code base lookup written) :=
  DeclarativeRaw.Expr.reads_iff_erasure.mp (raw_reads base lookup (DeclarativeRaw.Expr.reads_erasure written))

private theorem index_erase {prior : Arity J} {sort cube} (written : IndexAt (Indexed) prior.scope sort cube) :
    rawIndex base lookup (DeclarativeRaw.Index.erase written) = DeclarativeRaw.Index.erase (index base lookup written) := by
  exact congrArg (DeclarativeRaw.Index.mk written.parent written.indexCube written.project written.restrict)
    (raw_erase base lookup written.expected)

/-- Renamed dependent telescopes keep their entire checked reading, at
    every small slot, including computed indices in earlier prefixes. -/
theorem telescope_reads {arity} {written : DeclarativeRaw.Telescope (Indexed) arity} {typed : Context (Indexed) arity}
    (read : written.Reads typed) : (telescope base lookup written).Reads (context base lookup typed) := by
  induction read with
  | empty => exact .empty
  | @extend prior I sort cube raw decodedCtx fields decoded earlier each ih =>
    apply DeclarativeRaw.Telescope.Reads.extend ih
    intro slot
    rw [each slot]
    cases decoded slot <;> simp only [Option.map_none, Option.map_some, index_erase]

variable {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)

private theorem fields_iff {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (fields : ∀ place, Option (IndexAt (Indexed) prior.scope (sort place) (cube place)))
    (env : (Arity.extend prior I sort cube).scope.Env X) :
    (∀ place : {place // (fields place).isSome},
      let fibre := (fields place.val).get place.property
      DemandTerm.Eval (records base lookup model) (fun name => env (.inl name)) (fibre.expected.lower C)
        ((X.arrow fibre.project).apply ((X.carrier (sort place.val)).restrict (env (.inr place.val)) fibre.restrict))) ↔
    (∀ place : {place // ((fields place).map (index base lookup)).isSome},
      let fibre := ((fields place.val).map (index base lookup)).get place.property
      DemandTerm.Eval model (fun name => env (.inl name)) (fibre.expected.lower C)
        ((X.arrow fibre.project).apply ((X.carrier (sort place.val)).restrict (env (.inr place.val)) fibre.restrict))) := by
  constructor
  · intro holds place
    let prior : {tag // (fields tag).isSome} := ⟨place.val, by simpa only [Option.isSome_map] using place.property⟩
    have read := holds prior
    have exactField : ((fields place.val).map (index base lookup)).get place.property =
        index base lookup ((fields prior.val).get prior.property) := Option.get_map
    dsimp only
    rw [exactField]
    exact (code_eval_iff base lookup model _ _).mp read
  · intro holds place
    let mapped : {tag // ((fields tag).map (index base lookup)).isSome} :=
      ⟨place.val, by simpa only [Option.isSome_map] using place.property⟩
    have read := holds mapped
    have exactField : ((fields mapped.val).map (index base lookup)).get mapped.property =
        index base lookup ((fields place.val).get place.property) := Option.get_map
    dsimp only at read ⊢
    rw [exactField] at read
    exact (code_eval_iff base lookup model _ _).mpr read

theorem context_iff {arity} (written : Context (Indexed) arity) (env : arity.scope.Env X) :
    written.Valid (records base lookup model) env ↔ (context base lookup written).Valid model env := by
  induction written with
  | empty => exact Iff.rfl
  | extend earlier fields ih =>
    exact and_congr (ih (fun slot => env (.inl slot))) (fields_iff base lookup model fields env)

end Scopes

def equation {i d} (written : Equation (Indexed) i d) : Equation base i d :=
  ⟨operation base lookup written.op, written.face, written.project, code base lookup written.result⟩

theorem equation_iff {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)
    {i d} (written : Equation (Indexed) i d) :
    PresentationEquivalence.Observation.Computes (records base lookup model) written ↔
      PresentationEquivalence.Observation.Computes model (equation base lookup written) :=
  forall_congr' fun row => code_eval_iff base lookup model written.result
    ((written.lower C).observe ((records base lookup model).output row))

theorem operation_onto (onto : ∀ root, ∃ label, lookup label = root) :
    ∀ op : base.Operation, ∃ earlier : (Indexed).Operation, operation base lookup earlier = op := by
  rintro ⟨root, instanceName⟩
  obtain ⟨label, rfl⟩ := onto root
  exact ⟨⟨label, instanceName⟩, rfl⟩

/-- Each operation retains its complete typed context. Every law in
    either source has a matching typed observation in the other. -/
structure Alignment (written : Presentation (Indexed)) (target : Presentation base) : Prop where
  domains : ∀ op : (Indexed).Operation,
    target.domains.context (operation base lookup op) = context base lookup (written.domains.context op)
  forward : ∀ {i d} (law : written.Law i d),
    ∃ matched : target.Law i d, target.equation matched = equation base lookup (written.equation law)
  backward : ∀ {i d} (law : target.Law i d),
    ∃ original : written.Law i d, target.equation law = equation base lookup (written.equation original)

namespace Alignment

variable {written : Presentation (Indexed)} {target : Presentation base}
  (align : Alignment base lookup written target)
  {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)

include align in
theorem valid_iff (op : (Indexed).Operation) (env : ((Indexed).head op).inputs.scope.Env X) :
    (written.domains.context op).Valid (records base lookup model) env ↔
      (target.domains.context (operation base lookup op)).Valid model env := by
  have exactContext := align.domains op
  exact (context_iff base lookup model (written.domains.context op) env).trans
    (Iff.of_eq (congrArg (fun ctx => ctx.Valid model env) exactContext.symm))

include align in
theorem computes_iff : (written.RowsCompute (records base lookup model)) ↔ target.RowsCompute model := by
  constructor
  · intro checked i d law
    obtain ⟨original, exactEquation⟩ := align.backward law
    have holds := (equation_iff base lookup model (written.equation original)).mp (checked original)
    exact Eq.mp (congrArg (PresentationEquivalence.Observation.Computes model) exactEquation.symm) holds
  · intro checked i d law
    obtain ⟨matched, exactEquation⟩ := align.forward law
    apply (equation_iff base lookup model (written.equation law)).mpr
    exact (congrArg (PresentationEquivalence.Observation.Computes model) exactEquation) ▸ checked matched

include align in
/-- Exact domains and evaluation are reflected when every base label is
    covered, and preservation needs no injectivity of the label map. -/
theorem full_iff (onto : ∀ root, ∃ label, lookup label = root) :
    FullTarget (records base lookup model) (written.domains.templates C) ↔
      FullTarget model (target.domains.templates C) := by
  let read := records base lookup model
  constructor
  · intro full
    have functional : TargetEvaluation.Functional model := by
      intro op left right inputs
      obtain ⟨earlier, rfl⟩ := operation_onto base lookup onto op
      exact full.functional (op := earlier) left right inputs
    refine ⟨functional, ?_, ?_⟩
    · intro op env checks
      obtain ⟨earlier, rfl⟩ := operation_onto base lookup onto op
      have valid := ((target.domains.context (operation base lookup earlier)).valid_iff_checks model functional env).mpr checks
      have before := (valid_iff base lookup align model earlier env).mpr valid
      exact full.eligible (op := earlier) env
        (((written.domains.context earlier).valid_iff_checks read full.functional env).mp before)
    · intro op row guard
      obtain ⟨earlier, rfl⟩ := operation_onto base lookup onto op
      let env := fun slot => model.input row slot
      have valid := ((written.domains.context earlier).valid_iff_checks read full.functional env).mpr
        (full.reverse (op := earlier) row)
      have after := (valid_iff base lookup align model earlier env).mp valid
      exact ((target.domains.context (operation base lookup earlier)).valid_iff_checks model functional env).mp after guard
  · intro full
    let functional : TargetEvaluation.Functional read := fun left right => full.functional left right
    refine ⟨functional, ?_, ?_⟩
    · intro op env checks
      have valid := ((written.domains.context op).valid_iff_checks read functional env).mpr checks
      have after := (valid_iff base lookup align model op env).mp valid
      exact full.eligible (op := operation base lookup op) env
        (((target.domains.context (operation base lookup op)).valid_iff_checks model full.functional env).mp after)
    · intro op row guard
      let env := fun slot => read.input row slot
      have valid := ((target.domains.context (operation base lookup op)).valid_iff_checks model full.functional env).mpr
        (full.reverse (op := operation base lookup op) row)
      have before := (valid_iff base lookup align model op env).mpr valid
      exact ((written.domains.context op).valid_iff_checks read functional env).mp before guard

include align in
theorem full_models_iff (onto : ∀ root, ∃ label, lookup label = root) :
    (FullTarget (records base lookup model) (written.domains.templates C) ∧ written.RowsCompute (records base lookup model)) ↔
      (FullTarget model (target.domains.templates C) ∧ target.RowsCompute model) :=
  and_congr (full_iff base lookup align model onto) (computes_iff base lookup align model)

end Alignment

/-- A bijective label assignment can be inverted on the literal
    constructor instances, including their externally selected tags. -/
structure Inverse where
  label : base.Constructor → Label
  left : ∀ indexed, label (lookup indexed) = indexed
  right : ∀ root, lookup (label root) = root

namespace Inverse

variable (inverse : Inverse base lookup)

def restoreOp (op : base.Operation) : (Indexed).Operation :=
  ⟨inverse.label op.1, cast (congrArg (fun root => (base.declare root).Instance) (inverse.right op.1).symm) op.2⟩

theorem operation_restoreOp (op : base.Operation) :
    operation base lookup (restoreOp base lookup inverse op) = op :=
  Sigma.ext (inverse.right op.1) (cast_heq _ op.2)

theorem restoreOp_operation (op : (Indexed).Operation) :
    restoreOp base lookup inverse (operation base lookup op) = op :=
  Sigma.ext (inverse.left op.1) (cast_heq _ op.2)

theorem onto (inverse : Inverse base lookup) : ∀ root, ∃ label, lookup label = root :=
  fun root => ⟨inverse.label root, inverse.right root⟩

end Inverse

section RowEquivalence

variable {X : Diagram.{m,m,m} J}

/-- One operation's actual row records at its full head. Packaging
    the data by head keeps all dependent input transports coordinated. -/
private structure AtHead (head : Head J) where
  Row : Type m
  input : Row → (place : head.inputs.scope.Variable) → (X.carrier (head.inputs.scope.sort place)).At (head.inputs.scope.cube place)
  output : Row → (X.carrier head.sort).At head.cube

private def dataAt {sig : Signature J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X) (op : sig.Operation) :
    AtHead (X := X) (sig.head op) :=
  ⟨model.Row op, model.input, model.output⟩

private def ofHeadData {sig : Signature J} (data : ∀ op : sig.Operation, AtHead (X := X) (sig.head op)) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X where
  Row op := (data op).Row
  input {op} := (data op).input
  output {op} := (data op).output

private theorem model_ext {sig : Signature J}
    {first next : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
    (agrees : ∀ op, dataAt first op = dataAt next op) : first = next :=
  congrArg ofHeadData (funext agrees)

private theorem data_transport {sig : Signature J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X) {first next : sig.Operation}
    (same : first = next) :
    (congrArg (fun op => sig.head op) same ▸ dataAt model first) = dataAt model next := by
  cases same
  rfl

variable (inverse : Inverse base lookup)

/-- Push actual rows back along the inverse without choosing any new
    row or changing its arguments. -/
def restore (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Indexed).profile C) X) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X :=
  ofHeadData fun op =>
    congrArg (fun operation => base.head operation) (inverse.operation_restoreOp base lookup op) ▸
      dataAt model (inverse.restoreOp base lookup op)

theorem restore_records (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X) :
    restore base lookup inverse (records base lookup model) = model := by
  apply model_ext
  intro op
  exact data_transport model (inverse.operation_restoreOp base lookup op)

theorem records_restore (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Indexed).profile C) X) :
    records base lookup (restore base lookup inverse model) = model := by
  apply model_ext
  intro op
  exact data_transport model (inverse.restoreOp_operation base lookup op)

end RowEquivalence

section MapEquivalence

variable {X Y : Diagram.{m,m,m} J}
  {source : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X}
  {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) Y}
  {map : DiagramMap X Y}

private structure MapAt (source : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) Y) (map : DiagramMap X Y)
    (op : base.Operation) where
  row : source.Row op → target.Row op
  inputs : ∀ record slot, target.input (row record) slot =
    (map.component ((base.head op).inputs.scope.sort slot)).apply (source.input record slot)
  output : ∀ record, target.output (row record) = (map.component (base.head op).sort).apply (source.output record)

private def reflectAt (inverse : Inverse base lookup)
    (carry : DemandInterpretation.Map (records base lookup source) (records base lookup target) map)
    (op : base.Operation) : MapAt base source target map op :=
  let placed := inverse.restoreOp base lookup op
  let data : MapAt base source target map (operation base lookup placed) :=
    ⟨carry.row (op := placed), carry.input (op := placed), carry.output (op := placed)⟩
  inverse.operation_restoreOp base lookup op ▸ data

/-- A strict map of indexed row interpretations is a strict map of
    the corresponding original interpretations under inverse labels. -/
def reflectRowMap (inverse : Inverse base lookup)
    (carry : DemandInterpretation.Map (records base lookup source) (records base lookup target) map) :
    DemandInterpretation.Map source target map where
  row {op} := (reflectAt base lookup inverse carry op).row
  input {op} := (reflectAt base lookup inverse carry op).inputs
  output {op} := (reflectAt base lookup inverse carry op).output

end MapEquivalence

section FreeComparison

open ScheduledTarget PresentationEquivalence

variable {X : Diagram.{m,m,m} J}
  (original : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (base.profile C) X)
  (written : Presentation (Indexed)) (target : Presentation base)

set_option hygiene false in
local notation "Old" => records base lookup original
set_option hygiene false in
local notation "SourceRows" => RelativeModel.rows written Old
set_option hygiene false in
local notation "TargetRows" => RelativeModel.rows target original
set_option hygiene false in
local notation "SourceUnit" => RelativeModel.unit written Old
set_option hygiene false in
local notation "TargetUnit" => RelativeModel.unit target original

private def identity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component i := Map.identityMap (Y.carrier i)
  commutes _ _ := rfl

private def identityRows {sig : Signature J} {Y : Diagram.{m,m,m} J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y) :
    DemandInterpretation.Map model model identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- Each direction preserves the actual rows after matching operation
    labels. The units and inverses are equations of diagram maps. -/
structure FreeComparison where
  forward : DiagramMap (RelativeModel.Free written Old) (RelativeModel.Free target original)
  backward : DiagramMap (RelativeModel.Free target original) (RelativeModel.Free written Old)
  forwardRows : DemandInterpretation.Map SourceRows (records base lookup TargetRows) forward
  backwardRows : DemandInterpretation.Map (records base lookup TargetRows) SourceRows backward
  forwardUnit : composeMap SourceUnit forward = TargetUnit
  backwardUnit : composeMap TargetUnit backward = SourceUnit
  sourceInverse : composeMap forward backward = identity
  targetInverse : composeMap backward forward = identity

/-- Renaming bijectively, with aligned independently typed presentations,
    commutes with the relative free construction over actual seed rows. -/
theorem compare_free (inverse : Inverse base lookup) (align : Alignment base lookup written target)
    (sourceTyped : ConsequentLaws.Typed (C := C) written) (targetTyped : ConsequentLaws.Typed (C := C) target) :
    Nonempty (FreeComparison base lookup original written target) := by
  let viewTarget := records base lookup TargetRows
  let restoreSource := restore base lookup inverse SourceRows
  have modelSource : FullTarget SourceRows (written.domains.templates C) ∧ written.RowsCompute SourceRows :=
    ⟨RelativeModel.full written Old, RelativeModel.computes written Old sourceTyped⟩
  have modelTarget : FullTarget TargetRows (target.domains.templates C) ∧ target.RowsCompute TargetRows :=
    ⟨RelativeModel.full target original, RelativeModel.computes target original targetTyped⟩
  have viewModel := (align.full_models_iff base lookup TargetRows (inverse.onto base lookup)).mpr modelTarget
  have recovered : records base lookup restoreSource = SourceRows := records_restore base lookup inverse SourceRows
  have restoreModel := (align.full_models_iff base lookup restoreSource (inverse.onto base lookup)).mp
    (recovered.symm ▸ modelSource)
  obtain ⟨forward, ⟨fRows⟩, fUnit, _⟩ := RelativeModel.initial written Old sourceTyped viewTarget
    viewModel.1 viewModel.2 TargetUnit (rowMap base lookup original (RelativeModel.unitRows target original))
  have liftedSeed : DemandInterpretation.Map original restoreSource SourceUnit :=
    reflectRowMap base lookup inverse (recovered.symm ▸ RelativeModel.unitRows written Old)
  obtain ⟨backward, ⟨bRows⟩, bUnit, _⟩ := RelativeModel.initial target original targetTyped restoreSource
    restoreModel.1 restoreModel.2 SourceUnit liftedSeed
  have indicesBack : DemandInterpretation.Map viewTarget SourceRows backward :=
    recovered ▸ rowMap base lookup TargetRows bRows
  refine ⟨⟨forward, backward, fRows, indicesBack, fUnit, bUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial written Old sourceTyped SourceRows modelSource.1 modelSource.2
      SourceUnit (RelativeModel.unitRows written Old)
    have agree : composeMap SourceUnit (composeMap forward backward) = SourceUnit :=
      (congrArg (fun map => composeMap map backward) fUnit).trans bUnit
    exact (unique _ (composeRows fRows indicesBack) agree).trans (unique _ (identityRows SourceRows) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial target original targetTyped TargetRows modelTarget.1 modelTarget.2
      TargetUnit (RelativeModel.unitRows target original)
    have agree : composeMap TargetUnit (composeMap backward forward) = TargetUnit :=
      (congrArg (fun map => composeMap map forward) bUnit).trans fUnit
    have rowsRound : DemandInterpretation.Map TargetRows TargetRows (composeMap backward forward) :=
      reflectRowMap base lookup inverse (composeRows indicesBack fRows)
    exact (unique _ rowsRound agree).trans (unique _ (identityRows TargetRows) rfl).symm

theorem compare_checked_sources {left : DeclarativeRaw.Source (Indexed)} {right : DeclarativeRaw.Source base}
    (source : left.Certificate C) (target : right.Certificate C) (inverse : Inverse base lookup)
    (align : Alignment base lookup source.lower target.lower) :
    Nonempty (FreeComparison base lookup original source.lower target.lower) :=
  compare_free base lookup original source.lower target.lower inverse align source.typed target.typed

end FreeComparison

namespace DisjointAppend

def toLeft {A B D : Type m} : A ⊕ (B ⊕ D) → (A ⊕ B) ⊕ D
  | .inl first => .inl (.inl first)
  | .inr (.inl middle) => .inl (.inr middle)
  | .inr (.inr last) => .inr last

def toRight {A B D : Type m} : (A ⊕ B) ⊕ D → A ⊕ (B ⊕ D)
  | .inl (.inl first) => .inl first
  | .inl (.inr middle) => .inr (.inl middle)
  | .inr last => .inr (.inr last)

theorem right_left {A B D : Type m} (address : A ⊕ (B ⊕ D)) : toRight (toLeft address) = address := by
  rcases address with a | b | c <;> rfl

theorem left_right {A B D : Type m} (address : (A ⊕ B) ⊕ D) : toLeft (toRight address) = address := by
  rcases address with (a | b) | c <;> rfl

open ProfileCompiler (Table)
open DeclarativeRaw.Named (Names)

variable {SortLabel VarLabel Token A B D AL BL DL : Type m}
  (a : Table SortLabel VarLabel Token A AL) (b : Table SortLabel VarLabel Token B BL)
  (d : Table SortLabel VarLabel Token D DL)

local notation "Left" => Table.append (Table.append a b) d
local notation "Right" => Table.append a (Table.append b d)

/-- The selected instances and their external choices can be replayed
    verbatim at the reassociated root address. -/
def rawOperation : (Right).RawOperation → (Left).RawOperation
  | ⟨.inl label, choice⟩ => ⟨.inl (.inl label), choice⟩
  | ⟨.inr (.inl label), choice⟩ => ⟨.inl (.inr label), choice⟩
  | ⟨.inr (.inr label), choice⟩ => ⟨.inr label, choice⟩

theorem raw_layout (op : (Right).RawOperation) :
    (Left).rawLayout (rawOperation a b d op) = (Right).rawLayout op := by
  rcases op with ⟨label | label | label, choice⟩ <;> rfl

/-- The actual independently written head lookup commutes with root
    and nominal address reassociation, retaining the external token path. -/
theorem raw_lookup (name : Table.HeadName (Token := Token) (RootLabel := AL ⊕ (BL ⊕ DL))) :
    (Left).rawLookup (toLeft name.1, name.2) = ((Right).rawLookup name).map (rawOperation a b d) := by
  rcases name with ⟨label | label | label, trail⟩
  · change (((a.names.lookup label).map Sum.inl).map Sum.inl).bind _ =
      (((a.names.lookup label).map Sum.inl).bind _).map _
    cases a.names.lookup label with
    | none => rfl
    | some root =>
      change ((a.declare root).readChoice trail).map _ = (((a.declare root).readChoice trail).map _).map _
      cases (a.declare root).readChoice trail <;> rfl
  · change (((b.names.lookup label).map Sum.inr).map Sum.inl).bind _ =
      (((((b.names.lookup label).map Sum.inl).map Sum.inr).bind _)).map _
    cases b.names.lookup label with
    | none => rfl
    | some root =>
      change ((b.declare root).readChoice trail).map _ = (((b.declare root).readChoice trail).map _).map _
      cases (b.declare root).readChoice trail <;> rfl
  · change ((d.names.lookup label).map Sum.inr).bind _ =
      (((((d.names.lookup label).map Sum.inr).map Sum.inr).bind _)).map _
    cases d.names.lookup label with
    | none => rfl
    | some root =>
      change ((d.declare root).readChoice trail).map _ = (((d.declare root).readChoice trail).map _).map _
      cases (d.declare root).readChoice trail <;> rfl

variable {sorts : Names SortLabel J.Obj} (aChecked : Table.Checked sorts a) (bChecked : Table.Checked sorts b)
  (dChecked : Table.Checked sorts d)

local notation "LeftChecked" => Table.appendChecked (Table.append a b) d sorts
  (Table.appendChecked a b sorts aChecked bChecked) dChecked
local notation "RightChecked" => Table.appendChecked a (Table.append b d) sorts
  aChecked (Table.appendChecked b d sorts bChecked dChecked)

/-- The actual compiled header tables have exactly the reindexed
    signature, with every decoded head profile preserved. -/
theorem checked_headers :
    indexed (LeftChecked).signature toLeft = (RightChecked).signature := by
  change Signature.mk (A ⊕ (B ⊕ D)) _ = Signature.mk (A ⊕ (B ⊕ D)) _
  apply congrArg (Signature.mk (A ⊕ (B ⊕ D)))
  funext root
  rcases root with left | middle | right <;> rfl

def inverse_headers : Inverse (LeftChecked).signature toLeft :=
  ⟨toRight, right_left, left_right⟩

def typedOperation : (RightChecked).signature.Operation → (LeftChecked).signature.Operation
  | ⟨.inl label, choice⟩ => ⟨.inl (.inl label), choice⟩
  | ⟨.inr (.inl label), choice⟩ => ⟨.inl (.inr label), choice⟩
  | ⟨.inr (.inr label), choice⟩ => ⟨.inr label, choice⟩

theorem typed_head (op : (RightChecked).signature.Operation) :
    (LeftChecked).signature.head (typedOperation a b d aChecked bChecked dChecked op) = (RightChecked).signature.head op := by
  rcases op with ⟨label | label | label, choice⟩ <;> rfl

/-- The checked resolver selects the exact reassociated operation,
    including the arguments chosen by the original external tokens. -/
theorem checked_lookup (name : Table.HeadName (Token := Token) (RootLabel := AL ⊕ (BL ⊕ DL))) :
    (LeftChecked).names.lookup (toLeft name.1, name.2) =
      ((RightChecked).names.lookup name).map (typedOperation a b d aChecked bChecked dChecked) := by
  rcases name with ⟨label | label | label, trail⟩
  · change ((((a.names.lookup label).map Sum.inl).map Sum.inl).bind _).map _ =
      ((((a.names.lookup label).map Sum.inl).bind _).map _).map _
    cases a.names.lookup label with
    | none => rfl
    | some root =>
      change (((aChecked.declarations root).reader.read trail).map _).map _ =
        ((((aChecked.declarations root).reader.read trail).map _).map _).map _
      cases (aChecked.declarations root).reader.read trail <;> rfl
  · change ((((b.names.lookup label).map Sum.inr).map Sum.inl).bind _).map _ =
      (((((b.names.lookup label).map Sum.inl).map Sum.inr).bind _).map _).map _
    cases b.names.lookup label with
    | none => rfl
    | some root =>
      change (((bChecked.declarations root).reader.read trail).map _).map _ =
        ((((bChecked.declarations root).reader.read trail).map _).map _).map _
      cases (bChecked.declarations root).reader.read trail <;> rfl
  · change (((d.names.lookup label).map Sum.inr).bind _).map _ =
      (((((d.names.lookup label).map Sum.inr).map Sum.inr).bind _).map _).map _
    cases d.names.lookup label with
    | none => rfl
    | some root =>
      change (((dChecked.declarations root).reader.read trail).map _).map _ =
        ((((dChecked.declarations root).reader.read trail).map _).map _).map _
      cases (dChecked.declarations root).reader.read trail <;> rfl

end DisjointAppend

end OperationReindex

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
