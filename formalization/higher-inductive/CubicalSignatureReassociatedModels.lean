import CubicalSignatureReassociationPolicy

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration ScheduledTarget Signature PresentationEquivalence
open OperationReindex.DisjointAppend (typedOperation)
open ScopedReassociation (rightOperation)
open BoundSides (CubeSub)

universe m

namespace ReassociatedModels

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token A B D AL BL DL : Type m}
  (a : Table SortLabel VarLabel Token A AL) (b : Table SortLabel VarLabel Token B BL) (d : Table SortLabel VarLabel Token D DL)
  {sorts : Names SortLabel J.Obj} (checkedA : Table.Checked sorts a) (checkedB : Table.Checked sorts b)
  (checkedD : Table.Checked sorts d)

set_option hygiene false in
local notation "Left" => Table.append (Table.append a b) d
set_option hygiene false in
local notation "LHeader" => Table.appendChecked (Table.append a b) d sorts
  (Table.appendChecked a b sorts checkedA checkedB) checkedD
set_option hygiene false in
local notation "RHeader" => Table.appendChecked a (Table.append b d) sorts
  checkedA (Table.appendChecked b d sorts checkedB checkedD)
set_option hygiene false in
local notation "LeftOp" => typedOperation a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "RightOp" => rightOperation a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "LP" => (LHeader).signature.profile C
set_option hygiene false in
local notation "RP" => (RHeader).signature.profile C
set_option hygiene false in
local notation "Term" => ScopedReassociation.term a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "Test" => ScopedReassociation.test a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "Code" => ScopedReassociation.code a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Context" => ScopedReassociation.context a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Domains" => ScopedReassociation.domains a b d checkedA checkedB checkedD

section Records

variable {X Y : Diagram.{m,m,m} J}

set_option quotPrecheck false in
set_option hygiene false in
local notation "LRows" => DemandInterpretation.{m,m,m,m,m,m,m,m,m} LP
set_option quotPrecheck false in
set_option hygiene false in
local notation "RRows" => DemandInterpretation.{m,m,m,m,m,m,m,m,m} RP

/-- Take the actual left records at the reassociated constructor. -/
def rightRows (model : LRows X) : RRows X where
  Row op := model.Row (LeftOp op)
  input {op} row slot := by
    rcases op with ⟨root | root | root, choice⟩ <;> exact model.input row slot
  output {op} row := by
    rcases op with ⟨root | root | root, choice⟩ <;> exact model.output row

def leftRows (model : RRows X) : LRows X where
  Row op := model.Row (RightOp op)
  input {op} row slot := by
    rcases op with ⟨(root | root) | root, choice⟩ <;> exact model.input row slot
  output {op} row := by
    rcases op with ⟨(root | root) | root, choice⟩ <;> exact model.output row

set_option hygiene false in
local notation "MoveRight" => rightRows a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "MoveLeft" => leftRows a b d checkedA checkedB checkedD

private structure AtHead (head : Head J) where
  Row : Type m
  input : Row → (slot : head.inputs.scope.Variable) → (X.carrier (head.inputs.scope.sort slot)).At (head.inputs.scope.cube slot)
  output : Row → (X.carrier head.sort).At head.cube

private def dataAt {sig : Signature J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X) (op : sig.Operation) :
    AtHead (X := X) (sig.head op) := ⟨model.Row op, model.input, model.output⟩

private def fromData {sig : Signature J}
    (data : ∀ op : sig.Operation, AtHead (X := X) (sig.head op)) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X where
  Row op := (data op).Row
  input {op} := (data op).input
  output {op} := (data op).output

private theorem rows_ext {sig : Signature J}
    {first next : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
    (agrees : ∀ op, dataAt first op = dataAt next op) : first = next :=
  congrArg fromData (funext agrees)

@[simp] theorem left_right_rows (model : LRows X) : MoveLeft (MoveRight model) = model := by
  apply rows_ext
  intro op
  rcases op with ⟨(root | root) | root, choice⟩ <;> rfl

@[simp] theorem right_left_rows (model : RRows X) : MoveRight (MoveLeft model) = model := by
  apply rows_ext
  intro op
  rcases op with ⟨root | root | root, choice⟩ <;> rfl

def rightMap {first : LRows X} {next : LRows Y} {map : DiagramMap X Y}
    (carry : DemandInterpretation.Map first next map) :
    DemandInterpretation.Map (MoveRight first) (MoveRight next) map where
  row row := carry.row row
  input {op} row slot := by
    rcases op with ⟨root | root | root, choice⟩ <;> exact carry.input row slot
  output {op} row := by
    rcases op with ⟨root | root | root, choice⟩ <;> exact carry.output row

def leftMap {first : RRows X} {next : RRows Y} {map : DiagramMap X Y}
    (carry : DemandInterpretation.Map first next map) :
    DemandInterpretation.Map (MoveLeft first) (MoveLeft next) map where
  row row := carry.row row
  input {op} row slot := by
    rcases op with ⟨(root | root) | root, choice⟩ <;> exact carry.input row slot
  output {op} row := by
    rcases op with ⟨(root | root) | root, choice⟩ <;> exact carry.output row

variable (model : LRows X) {scope : DemandScope.{m,m,m} J} {env : scope.Env X}

/-- Every translated call evaluates on the exact rekeyed old row,
    including its entire table of dependent arguments. -/
theorem eval_iff {i e} (value : DemandTerm LP scope i e) (point : (X.carrier i).At e) :
    DemandTerm.Eval (MoveRight model) env (Term value) point ↔ DemandTerm.Eval model env value point := by
  constructor
  · induction value with
    | var name =>
      intro read
      exact (TargetEvaluation.inspect (MoveRight model) env read) ▸ DemandTerm.Eval.var name
    | restrict sub _ ih =>
      intro read
      obtain ⟨point, before, rfl⟩ := TargetEvaluation.inspect (MoveRight model) env read
      exact .restrict sub (ih point before)
    | project arrow _ ih =>
      intro read
      obtain ⟨point, before, rfl⟩ := TargetEvaluation.inspect (MoveRight model) env read
      exact .project arrow (ih point before)
    | call op children ih =>
      rcases op with ⟨(root | root) | root, choice⟩
      all_goals
        intro read
        obtain ⟨row, inputs, rfl⟩ := TargetEvaluation.inspect (MoveRight model) env read
        exact DemandTerm.Eval.call children row (fun slot => ih slot _ (inputs slot))
  · intro read
    induction read with
    | var name => exact .var name
    | restrict sub _ ih => exact .restrict sub ih
    | project arrow _ ih => exact .project arrow ih
    | @call op children row _ ih =>
      rcases op with ⟨(root | root) | root, choice⟩
      all_goals
        exact DemandTerm.Eval.call (records := MoveRight model) (env := env) (op := RightOp ⟨_, choice⟩)
          (fun slot => Term (children slot)) row ih

theorem code_eval_iff {i e} (value : Signature.Code (LHeader).signature scope i e) (point : (X.carrier i).At e) :
    DemandTerm.Eval (MoveRight model) env ((Code value).lower C) point ↔ DemandTerm.Eval model env (value.lower C) point := by
  rw [ScopedReassociation.code_lower]
  exact eval_iff a b d checkedA checkedB checkedD model _ _

theorem test_iff (query : DemandTest LP scope) :
    (Test query).Holds (MoveRight model) env ↔ query.Holds model env := by
  cases query with
  | defined body => exact exists_congr fun point => eval_iff a b d checkedA checkedB checkedD model body point
  | equal lhs rhs =>
    exact exists_congr fun point =>
      and_congr (eval_iff a b d checkedA checkedB checkedD model lhs point)
        (eval_iff a b d checkedA checkedB checkedD model rhs point)

theorem context_tests_iff {arity} (ctx : Signature.Context (LHeader).signature arity) (input : arity.scope.Env X) :
    (∀ tag, ((Context ctx).test C tag).Holds (MoveRight model) input) ↔
      (∀ tag, (ctx.test C tag).Holds model input) := by
  constructor
  · intro read old
    have belongs : DeclarativeRaw.PrefixAssumptions C ctx (ctx.test C old) := ⟨old, rfl⟩
    obtain ⟨next, same⟩ := ScopedReassociation.prefix_assumption a b d checkedA checkedB checkedD C ctx belongs
    exact (test_iff a b d checkedA checkedB checkedD model _).mp
      (Eq.mp (congrArg (DemandTest.Holds (MoveRight model) input) same) (read next))
  · intro read tag
    have holds := (test_iff a b d checkedA checkedB checkedD model _).mpr
      (read (ScopedReassociation.backGuard a b d checkedA checkedB checkedD ctx tag))
    exact Eq.mpr (congrArg (DemandTest.Holds (MoveRight model) input)
      (ScopedReassociation.context_test a b d checkedA checkedB checkedD C ctx tag)) holds

theorem full_iff (dom : Signature.Domains (LHeader).signature) :
    FullTarget (MoveRight model) ((Domains dom).templates C) ↔ FullTarget model (dom.templates C) := by
  constructor
  · intro full
    refine ⟨?_, ?_, ?_⟩
    · intro op first next eq
      rcases op with ⟨(root | root) | root, choice⟩
      all_goals exact full.functional (op := RightOp ⟨_, choice⟩) first next eq
    · intro op inputs satisfied
      rcases op with ⟨(root | root) | root, choice⟩
      all_goals
        first
        | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
        | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
        | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
        exact full.eligible (op := RightOp op) inputs
          ((context_tests_iff a b d checkedA checkedB checkedD model (dom.context op) inputs).mpr satisfied)
    · intro op row
      rcases op with ⟨(root | root) | root, choice⟩
      all_goals
        first
        | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
        | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
        | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
        exact (context_tests_iff a b d checkedA checkedB checkedD model (dom.context op)
          (fun slot => model.input row slot)).mp (full.reverse (op := RightOp op) row)
  · intro full
    refine ⟨?_, ?_, ?_⟩
    · intro op first next eq
      rcases op with ⟨root | root | root, choice⟩
      all_goals exact full.functional first next eq
    · intro op inputs satisfied
      rcases op with ⟨root | root | root, choice⟩
      all_goals
        first
        | let op : (RHeader).signature.Operation := ⟨.inl root, choice⟩
        | let op : (RHeader).signature.Operation := ⟨.inr (.inl root), choice⟩
        | let op : (RHeader).signature.Operation := ⟨.inr (.inr root), choice⟩
        exact full.eligible (op := LeftOp op) inputs
          ((context_tests_iff a b d checkedA checkedB checkedD model (dom.context (LeftOp op)) inputs).mp satisfied)
    · intro op row
      rcases op with ⟨root | root | root, choice⟩
      all_goals
        first
        | let op : (RHeader).signature.Operation := ⟨.inl root, choice⟩
        | let op : (RHeader).signature.Operation := ⟨.inr (.inl root), choice⟩
        | let op : (RHeader).signature.Operation := ⟨.inr (.inr root), choice⟩
        exact (context_tests_iff a b d checkedA checkedB checkedD model (dom.context (LeftOp op))
          (fun slot => model.input row slot)).mpr (full.reverse (op := LeftOp op) row)

end Records

set_option quotPrecheck false in
set_option hygiene false in
local notation "LRows" => DemandInterpretation.{m,m,m,m,m,m,m,m,m} LP
set_option quotPrecheck false in
set_option hygiene false in
local notation "RRows" => DemandInterpretation.{m,m,m,m,m,m,m,m,m} RP
set_option hygiene false in
local notation "MoveRight" => rightRows a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "MoveLeft" => leftRows a b d checkedA checkedB checkedD

section LawObservations

variable {X : Diagram.{m,m,m} J} (model : LRows X)

private abbrev indexEquation {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation} {i e}
    (written : DeclarativeRaw.Named.Equation VarLabel heads i e) (found : written.Checked) : Signature.Equation sig i e :=
  ⟨found.op.val, written.face found.op, written.arrow found.op, found.body.code⟩

private theorem index_computes_iff {i e} {written : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e}
    (found : written.Checked) :
    Observation.Computes (MoveRight model)
      (indexEquation (BodyReassociation.namedEquation a b d checkedA checkedB checkedD written)
        (ScopedReassociation.checkedEquation a b d checkedA checkedB checkedD found)) ↔
      Observation.Computes model (indexEquation written found) := by
  rcases found with ⟨⟨⟨(root | root) | root, choice⟩, lookedUp⟩, body⟩
  all_goals
    exact forall_congr' fun row => code_eval_iff a b d checkedA checkedB checkedD model body.code _

private abbrev endpointEquation {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation} {e}
    {written : DeclarativeRaw.Named.Cell VarLabel heads e} (found : written.Checked)
    (dimension : (sig.head found.op.val).cube = e+1) (side : Bool) : Signature.Equation sig (sig.head found.op.val).sort e :=
  (IdentityConstructor.mk dimension (fun branch => (found.ends branch).code)).equation side

private theorem endpoint_computes_iff {e} {written : DeclarativeRaw.Named.Cell VarLabel (LHeader).names e}
    (found : written.Checked) (beforeDim : ((LHeader).signature.head found.op.val).cube = e+1)
    (afterDim : ((RHeader).signature.head (ScopedReassociation.checkedCell a b d checkedA checkedB checkedD found).op.val).cube = e+1)
    (side : Bool) :
    Observation.Computes (MoveRight model) (endpointEquation
      (ScopedReassociation.checkedCell a b d checkedA checkedB checkedD found) afterDim side) ↔
      Observation.Computes model (endpointEquation found beforeDim side) := by
  rcases found with ⟨⟨⟨(root | root) | root, choice⟩, lookedUp⟩, ends⟩
  all_goals exact forall_congr' fun row => code_eval_iff a b d checkedA checkedB checkedD model (ends side).code _

variable {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C}
  (accepted : source.Accepted policy)

set_option hygiene false in
local notation "After" => ReassociationPolicy.transportAccepted a b d checkedA checkedB checkedD policy accepted
set_option hygiene false in
local notation "LawsLeft" => accepted.certificate.lower
set_option hygiene false in
local notation "LawsRight" => (After).certificate.lower

/-- Inherited observation maps and RHSs are transported for each
    index equation and each of the two written cell boundaries. -/
theorem computes_iff : (LawsRight).RowsCompute (MoveRight model) ↔ (LawsLeft).RowsCompute model := by
  constructor
  · intro computes i e law
    cases law with
    | index name =>
      exact (index_computes_iff a b d checkedA checkedB checkedD model (accepted.named.indices ⟨i,e,name⟩)).mp
        (computes (Presentation.Law.index (written := LawsRight) name))
    | endpoint name side =>
      exact (endpoint_computes_iff a b d checkedA checkedB checkedD model (accepted.named.cells name)
        (accepted.certificate.dimension name) ((After).certificate.dimension name) side).mp
        (computes (Presentation.Law.endpoint (written := LawsRight) name side))
  · intro computes i e law
    cases law with
    | index name =>
      exact (index_computes_iff a b d checkedA checkedB checkedD model (accepted.named.indices ⟨i,e,name⟩)).mpr
        (computes (Presentation.Law.index (written := LawsLeft) name))
    | endpoint name side =>
      exact (endpoint_computes_iff a b d checkedA checkedB checkedD model (accepted.named.cells name)
        (accepted.certificate.dimension name) ((After).certificate.dimension name) side).mpr
        (computes (Presentation.Law.endpoint (written := LawsLeft) name side))

theorem checked_domains : (LawsRight).domains = Domains (LawsLeft).domains :=
  ScopedReassociation.scoped_domains a b d checkedA checkedB checkedD accepted.named

/-- Full models of the two actual checked presentations correspond
    by rekeying the literal assigned rows, even for infinitary slots. -/
theorem models_iff :
    (FullTarget (MoveRight model) ((LawsRight).domains.templates C) ∧ (LawsRight).RowsCompute (MoveRight model)) ↔
      (FullTarget model ((LawsLeft).domains.templates C) ∧ (LawsLeft).RowsCompute model) := by
  refine and_congr ?_ (computes_iff a b d checkedA checkedB checkedD model accepted)
  rw [checked_domains a b d checkedA checkedB checkedD accepted]
  exact full_iff a b d checkedA checkedB checkedD model _

end LawObservations

section RelativeFree

variable {X : Diagram.{m,m,m} J} (seed : LRows X)
  {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C}
  (accepted : source.Accepted policy)

set_option hygiene false in
local notation "After" => ReassociationPolicy.transportAccepted a b d checkedA checkedB checkedD policy accepted
set_option hygiene false in
local notation "LeftWritten" => accepted.certificate.lower
set_option hygiene false in
local notation "RightWritten" => (After).certificate.lower
set_option hygiene false in
local notation "LeftFree" => RelativeModel.Free (LeftWritten) seed
set_option hygiene false in
local notation "RightFree" => RelativeModel.Free (RightWritten) (MoveRight seed)
set_option hygiene false in
local notation "LeftModel" => RelativeModel.rows (LeftWritten) seed
set_option hygiene false in
local notation "RightModel" => RelativeModel.rows (RightWritten) (MoveRight seed)
set_option hygiene false in
local notation "LeftUnit" => RelativeModel.unit (LeftWritten) seed
set_option hygiene false in
local notation "RightUnit" => RelativeModel.unit (RightWritten) (MoveRight seed)

private def diagramIdentity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component sort := Map.identityMap (Y.carrier sort)
  commutes _ _ := rfl

private def identityRows {sig : Signature J} {Y : Diagram.{m,m,m} J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y) :
    DemandInterpretation.Map model model diagramIdentity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- The comparison keeps the original input and output tables with the
    selected constructor reassociated. Inverses are diagram-map equations. -/
structure Comparison where
  toRight : DiagramMap LeftFree RightFree
  toLeft : DiagramMap RightFree LeftFree
  keepRight : DemandInterpretation.Map (MoveRight LeftModel) RightModel toRight
  keepLeft : DemandInterpretation.Map (MoveLeft RightModel) LeftModel toLeft
  rightUnit : composeMap LeftUnit toRight = RightUnit
  leftUnit : composeMap RightUnit toLeft = LeftUnit
  leftInverse : composeMap toRight toLeft = diagramIdentity
  rightInverse : composeMap toLeft toRight = diagramIdentity

/-- The free models of the two checked bodies are isomorphic over the
    original seed, with strict interpretations in both directions. -/
theorem compare_free : Nonempty (Comparison a b d checkedA checkedB checkedD seed accepted) := by
  let left := LeftModel
  let right := RightModel
  let leftIn := LeftUnit
  let rightIn := RightUnit
  let seedL := RelativeModel.unitRows (LeftWritten) seed
  let seedR := RelativeModel.unitRows (RightWritten) (MoveRight seed)
  have leftChecked : FullTarget left ((LeftWritten).domains.templates C) ∧ (LeftWritten).RowsCompute left :=
    ⟨RelativeModel.full (LeftWritten) seed, RelativeModel.computes (LeftWritten) seed accepted.certificate.typed⟩
  have rightChecked : FullTarget right ((RightWritten).domains.templates C) ∧ (RightWritten).RowsCompute right :=
    ⟨RelativeModel.full (RightWritten) (MoveRight seed), RelativeModel.computes (RightWritten) (MoveRight seed) (After).certificate.typed⟩
  have viewedRight := (models_iff a b d checkedA checkedB checkedD left accepted).mpr leftChecked
  have inverseR := right_left_rows a b d checkedA checkedB checkedD right
  have inverseL := left_right_rows a b d checkedA checkedB checkedD left
  have viewedLeft := (models_iff a b d checkedA checkedB checkedD (MoveLeft right) accepted).mp (inverseR.symm ▸ rightChecked)
  have seedRightView : DemandInterpretation.Map seed (MoveLeft right) rightIn :=
    Eq.mp (congrArg (fun original => DemandInterpretation.Map original (MoveLeft right) rightIn)
      (left_right_rows a b d checkedA checkedB checkedD seed)) (leftMap a b d checkedA checkedB checkedD seedR)
  have seedLeftView : DemandInterpretation.Map (MoveRight seed) (MoveRight left) leftIn :=
    rightMap a b d checkedA checkedB checkedD seedL
  obtain ⟨forward, ⟨forwards⟩, forwardUnit, _⟩ := RelativeModel.initial (LeftWritten) seed accepted.certificate.typed
    (MoveLeft right) viewedLeft.1 viewedLeft.2 rightIn seedRightView
  obtain ⟨backward, ⟨backwards⟩, backwardUnit, _⟩ := RelativeModel.initial (RightWritten) (MoveRight seed) (After).certificate.typed
    (MoveRight left) viewedRight.1 viewedRight.2 leftIn seedLeftView
  have rightRowsPreserved : DemandInterpretation.Map (MoveRight left) right forward :=
    inverseR ▸ rightMap a b d checkedA checkedB checkedD forwards
  have leftRowsPreserved : DemandInterpretation.Map (MoveLeft right) left backward :=
    inverseL ▸ leftMap a b d checkedA checkedB checkedD backwards
  refine ⟨⟨forward, backward, rightRowsPreserved, leftRowsPreserved, forwardUnit, backwardUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial (LeftWritten) seed accepted.certificate.typed left
      leftChecked.1 leftChecked.2 leftIn seedL
    have agrees : composeMap leftIn (composeMap forward backward) = leftIn :=
      (congrArg (fun map => composeMap map backward) forwardUnit).trans backwardUnit
    exact (unique _ (composeRows forwards leftRowsPreserved) agrees).trans (unique _ (identityRows left) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := RelativeModel.initial (RightWritten) (MoveRight seed) (After).certificate.typed right
      rightChecked.1 rightChecked.2 rightIn seedR
    have agrees : composeMap rightIn (composeMap backward forward) = rightIn :=
      (congrArg (fun map => composeMap map forward) backwardUnit).trans forwardUnit
    exact (unique _ (composeRows backwards rightRowsPreserved) agrees).trans (unique _ (identityRows right) rfl).symm

/-- Agreement on the seed determines the underlying maps of any
    strict comparison between the two checked free models. -/
theorem Comparison.unique_maps (first next : Comparison a b d checkedA checkedB checkedD seed accepted) :
    first.toRight = next.toRight ∧ first.toLeft = next.toLeft := by
  let left := LeftModel
  let right := RightModel
  let seedLeft := RelativeModel.unitRows (LeftWritten) seed
  let seedRight := RelativeModel.unitRows (RightWritten) (MoveRight seed)
  have reflected := (models_iff a b d checkedA checkedB checkedD (MoveLeft right) accepted).mp
    ((right_left_rows a b d checkedA checkedB checkedD right).symm ▸
      (show FullTarget right ((RightWritten).domains.templates C) ∧ (RightWritten).RowsCompute right from
        ⟨RelativeModel.full (RightWritten) (MoveRight seed),
          RelativeModel.computes (RightWritten) (MoveRight seed) (After).certificate.typed⟩))
  have carried := (models_iff a b d checkedA checkedB checkedD left accepted).mpr
    ⟨RelativeModel.full (LeftWritten) seed, RelativeModel.computes (LeftWritten) seed accepted.certificate.typed⟩
  have seedRightView : DemandInterpretation.Map seed (MoveLeft right) RightUnit :=
    Eq.mp (congrArg (fun original => DemandInterpretation.Map original (MoveLeft right) RightUnit)
      (left_right_rows a b d checkedA checkedB checkedD seed)) (leftMap a b d checkedA checkedB checkedD seedRight)
  obtain ⟨_, _, _, rightUnique⟩ := RelativeModel.initial (LeftWritten) seed accepted.certificate.typed
    (MoveLeft right) reflected.1 reflected.2 RightUnit seedRightView
  obtain ⟨_, _, _, leftUnique⟩ := RelativeModel.initial (RightWritten) (MoveRight seed) (After).certificate.typed
    (MoveRight left) carried.1 carried.2 LeftUnit (rightMap a b d checkedA checkedB checkedD seedLeft)
  have forward (comparison : Comparison a b d checkedA checkedB checkedD seed accepted) :
      DemandInterpretation.Map left (MoveLeft right) comparison.toRight :=
    (left_right_rows a b d checkedA checkedB checkedD left) ▸ leftMap a b d checkedA checkedB checkedD comparison.keepRight
  have backward (comparison : Comparison a b d checkedA checkedB checkedD seed accepted) :
      DemandInterpretation.Map right (MoveRight left) comparison.toLeft :=
    (right_left_rows a b d checkedA checkedB checkedD right) ▸ rightMap a b d checkedA checkedB checkedD comparison.keepLeft
  exact ⟨(rightUnique _ (forward first) first.rightUnit).trans (rightUnique _ (forward next) next.rightUnit).symm,
    (leftUnique _ (backward first) first.leftUnit).trans (leftUnique _ (backward next) next.leftUnit).symm⟩

/-- The independently compiled result has the presentation used in
    the comparison, with the same transported scope and proofs. -/
theorem compiled_presentation (body : Body (J := J) (Left))
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower (LHeader) sortEq solver = some source) :
    (ReassociationPolicy.compiled a b d checkedA checkedB checkedD policy sortEq solver complete body accepted lowered).result.certificate.lower =
      (RightWritten) := rfl

/-- The actual compiler replay and relative comparison use the same
    right result, including its accepted typed scope and laws. -/
theorem compiler_and_comparison (body : Body (J := J) (Left))
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (lowered : body.lower (LHeader) sortEq solver = some source) :
    let rightPolicy := ReassociationPolicy.compilerPolicy a b d checkedA checkedB checkedD policy solver complete
    let result := ReassociationPolicy.compiled a b d checkedA checkedB checkedD policy sortEq solver complete body accepted lowered
    check (BodyReassociation.rightBody a b d body) sortEq solver rightPolicy = some result ∧
      Nonempty (Comparison a b d checkedA checkedB checkedD seed accepted) :=
  ⟨ReassociationPolicy.compiler_replay a b d checkedA checkedB checkedD policy sortEq solver complete body accepted lowered,
    compare_free a b d checkedA checkedB checkedD seed accepted⟩

end RelativeFree

end ReassociatedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
