import CubicalSignatureOperationReindexTyping

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts

universe m u

variable {J : SortCategory.{m,m}}

/-- An operation map identifies the entire checked head, including the
dependent argument index, input sorts and cube degrees. -/
structure CheckedOperationTransport (source target : Signature J) where
  operation : source.Operation → target.Operation
  head_eq : ∀ op, target.head (operation op) = source.head op

namespace CheckedOperationTransport

variable {source target : Signature J} (move : CheckedOperationTransport source target)

abbrev Arguments (head : Head J) (value : J.Obj → Nat → Type u) :=
  ∀ slot : head.inputs.scope.Variable, value (head.inputs.scope.sort slot) (head.inputs.scope.cube slot)

def applyArgs (op : source.Operation) {value : J.Obj → Nat → Type u}
    (args : Arguments (source.head op) value) : Arguments (target.head (move.operation op)) value :=
  cast (congrArg (fun head => Arguments head value) (move.head_eq op).symm) args

def codeApplication {scope : DemandScope.{m,m,m} J} (op : target.Operation)
    {head : Head J} (same : target.head op = head) (args : Arguments head (Code target scope)) :
    Code target scope head.sort head.cube := by
  cases same
  exact .apply op args

def code {scope : DemandScope.{m,m,m} J} : ∀ {i d}, Code source scope i d → Code target scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face child => .restrict face (code child)
  | _, _, .project arrow child => .project arrow (code child)
  | _, _, .apply op args => codeApplication (move.operation op) (move.head_eq op) (fun slot => code (args slot))

variable {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)

def termApplication {scope : DemandScope.{m,m,m} J} (op : target.Operation)
    {head : Head J} (same : target.head op = head) (args : Arguments head (DemandTerm (target.profile C) scope)) :
    DemandTerm (target.profile C) scope head.sort head.cube := by
  cases same
  exact DemandTerm.call (R := target.profile C) (scope := scope) op args

def term {scope : DemandScope.{m,m,m} J} : ∀ {i d}, DemandTerm (source.profile C) scope i d → DemandTerm (target.profile C) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face child => .restrict face (term child)
  | _, _, .project arrow child => .project arrow (term child)
  | _, _, .call op args => termApplication C (move.operation op) (move.head_eq op) (fun slot => term (args slot))

def test {scope : DemandScope.{m,m,m} J} : DemandTest (source.profile C) scope → DemandTest (target.profile C) scope
  | .defined child => .defined (move.term C child)
  | .equal before after => .equal (move.term C before) (move.term C after)

def index {scope : DemandScope.{m,m,m} J} {sort cube} (entry : IndexAt source scope sort cube) : IndexAt target scope sort cube :=
  ⟨entry.parent, entry.indexCube, entry.project, entry.restrict, move.code entry.expected⟩

def context : ∀ {arity}, Context source arity → Context target arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (context earlier) (fun slot => (fields slot).map move.index)

def targetContext (op : source.Operation) (ctx : Context source (source.head op).inputs) :
    Context target (target.head (move.operation op)).inputs :=
  cast (congrArg (fun head => Context target head.inputs) (move.head_eq op).symm) (move.context ctx)

def targetCode (op : source.Operation) {i d} (written : Code source (source.head op).inputs.scope i d) :
    Code target (target.head (move.operation op)).inputs.scope i d :=
  cast (congrArg (fun head => Code target head.inputs.scope i d) (move.head_eq op).symm) (move.code written)

def targetCellCode (op : source.Operation) {d}
    (written : Code source (source.head op).inputs.scope (source.head op).sort d) :
    Code target (target.head (move.operation op)).inputs.scope (target.head (move.operation op)).sort d :=
  cast (congrArg (fun head => Code target head.inputs.scope head.sort d) (move.head_eq op).symm) (move.code written)

def equationAt {i d} (op : target.Operation) {head : Head J} (same : target.head op = head)
    (face : BoundSides.CubeSub head.cube d) (arrow : J.Hom head.sort i)
    (result : Code target head.inputs.scope i d) : Equation target i d := by
  cases same
  exact ⟨op, face, arrow, result⟩

def equation {i d} (written : Equation source i d) : Equation target i d :=
  equationAt (move.operation written.op) (move.head_eq written.op) written.face written.project (move.code written.result)

theorem equation_operation {i d} (written : Equation source i d) :
    (move.equation written).op = move.operation written.op := by
  have atHead (op : target.Operation) {head : Head J} (same : target.head op = head)
      (face : BoundSides.CubeSub head.cube d) (arrow : J.Hom head.sort i) (result : Code target head.inputs.scope i d) :
      (equationAt op same face arrow result).op = op := by
    cases same
    rfl
  exact atHead _ _ _ _ _

theorem equation_eq_of_fields {i d} (written : Equation source i d) (candidate : Equation target i d)
    (operation_eq : candidate.op = move.operation written.op)
    (face_eq : HEq candidate.face written.face)
    (arrow_eq : HEq candidate.project written.project)
    (term_eq : HEq candidate.result (move.code written.result)) :
    candidate = move.equation written := by
  have atHead (op : target.Operation) {head : Head J} (same : target.head op = head)
      (face : BoundSides.CubeSub head.cube d) (arrow : J.Hom head.sort i) (result : Code target head.inputs.scope i d)
      (selected : Equation target i d) (op_eq : selected.op = op)
      (face_eq : HEq selected.face face) (arrow_eq : HEq selected.project arrow) (term_eq : HEq selected.result result) :
      selected = equationAt op same face arrow result := by
    cases same
    rcases selected with ⟨selected, actualFace, actualArrow, actualResult⟩
    dsimp only at op_eq
    cases op_eq
    cases eq_of_heq face_eq
    cases eq_of_heq arrow_eq
    cases eq_of_heq term_eq
    rfl
  exact atHead _ _ _ _ _ candidate operation_eq face_eq arrow_eq term_eq

def targetIdentity (op : source.Operation) {d} (cell : IdentityConstructor source op d) :
    IdentityConstructor target (move.operation op) d :=
  ⟨(congrArg Head.cube (move.head_eq op)).trans cell.dimension, fun side => move.targetCellCode op (cell.endpoint side)⟩

theorem targetIdentity_equation (op : source.Operation) {d} (cell : IdentityConstructor source op d) (side : Bool) :
    HEq ((move.targetIdentity op cell).equation side) (move.equation (cell.equation side)) := by
  have atHead (candidate : target.Operation) {head : Head J} (same : target.head candidate = head)
      (dimension : head.cube = d + 1) (ends : Bool → Code target head.inputs.scope head.sort d) :
      HEq ((⟨(congrArg Head.cube same).trans dimension,
        fun upper => cast (congrArg (fun h => Code target h.inputs.scope h.sort d) same.symm) (ends upper)⟩ :
          IdentityConstructor target candidate d).equation side)
        (equationAt candidate same (dimension.symm ▸ BoundSides.CubeSub.close side) (J.id head.sort) (ends side)) := by
    cases same
    rfl
  exact atHead _ _ cell.dimension (fun upper => move.code (cell.endpoint upper))

private theorem lower_application {scope : DemandScope.{m,m,m} J} (op : target.Operation)
    {head : Head J} (same : target.head op = head) (args : Arguments head (Code target scope)) :
    (codeApplication op same args).lower C = termApplication C op same (fun slot => (args slot).lower C) := by
  cases same
  rfl

theorem lower_code {scope : DemandScope.{m,m,m} J} {i d} (written : Code source scope i d) :
    (move.code written).lower C = move.term C (written.lower C) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | apply op args ih =>
    change (codeApplication (move.operation op) (move.head_eq op) (fun slot => move.code (args slot))).lower C = _
    rw [lower_application]
    exact congrArg (termApplication C (move.operation op) (move.head_eq op)) (funext ih)

private theorem substitute_application {scope dest : DemandScope.{m,m,m} J} (op : target.Operation)
    {head : Head J} (same : target.head op = head) (entries : DemandSubstitution (target.profile C) scope dest)
    (args : Arguments head (DemandTerm (target.profile C) scope)) :
    (termApplication C op same args).substitutePositive entries =
      termApplication C op same (fun slot => (args slot).substitutePositive entries) := by
  cases same
  rfl

theorem term_substitute {scope dest : DemandScope.{m,m,m} J}
    (entries : DemandSubstitution (source.profile C) scope dest) {i d} (written : DemandTerm (source.profile C) scope i d) :
    move.term C (written.substitutePositive entries) = (move.term C written).substitutePositive (fun slot => move.term C (entries slot)) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op args ih =>
    change _ = (termApplication C (move.operation op) (move.head_eq op) (fun slot => move.term C (args slot))).substitutePositive _
    rw [substitute_application]
    exact congrArg (termApplication C (move.operation op) (move.head_eq op)) (funext ih)

theorem test_substitute {scope dest : DemandScope.{m,m,m} J}
    (entries : DemandSubstitution (source.profile C) scope dest) (written : DemandTest (source.profile C) scope) :
    move.test C (written.substitutePositive entries) = (move.test C written).substitutePositive (fun slot => move.term C (entries slot)) := by
  cases written with
  | defined child => exact congrArg DemandTest.defined (move.term_substitute C entries child)
  | equal before after =>
    exact (congrArg (fun lhs => DemandTest.equal lhs (move.term C (after.substitutePositive entries)))
      (move.term_substitute C entries before)).trans
      (congrArg (DemandTest.equal ((move.term C before).substitutePositive (fun slot => move.term C (entries slot))))
        (move.term_substitute C entries after))

def identity (sig : Signature J) : CheckedOperationTransport sig sig := ⟨id, fun _ => rfl⟩

def comp {final : Signature J} (next : CheckedOperationTransport target final) : CheckedOperationTransport source final :=
  ⟨fun op => next.operation (move.operation op), fun op => (next.head_eq (move.operation op)).trans (move.head_eq op)⟩

theorem ext_operation (next : CheckedOperationTransport source target) (same : move.operation = next.operation) : move = next := by
  cases move
  cases next
  cases same
  rfl

private theorem code_application_comp {scope : DemandScope.{m,m,m} J}
    (op : source.Operation) {head : Head J} (same : source.head op = head) (args : Arguments head (Code source scope)) :
    move.code (codeApplication op same args) =
      codeApplication (move.operation op) ((move.head_eq op).trans same) (fun slot => move.code (args slot)) := by
  cases same
  rfl

theorem code_comp {final : Signature J} (next : CheckedOperationTransport target final)
    {scope : DemandScope.{m,m,m} J} {i d} (written : Code source scope i d) :
    (move.comp next).code written = next.code (move.code written) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op args ih =>
    change codeApplication (next.operation (move.operation op)) ((next.head_eq (move.operation op)).trans (move.head_eq op))
      (fun slot => (move.comp next).code (args slot)) =
      next.code (codeApplication (move.operation op) (move.head_eq op) (fun slot => move.code (args slot)))
    rw [code_application_comp]
    exact congrArg (codeApplication _ _) (funext ih)

theorem code_identity {scope : DemandScope.{m,m,m} J} {i d} (written : Code source scope i d) :
    (identity source).code written = written := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply op) (funext ih)

private theorem index_comp {final : Signature J} (next : CheckedOperationTransport target final)
    {scope : DemandScope.{m,m,m} J} {i d} (entry : IndexAt source scope i d) :
    (move.comp next).index entry = next.index (move.index entry) :=
  congrArg (IndexAt.mk entry.parent entry.indexCube entry.project entry.restrict) (move.code_comp next entry.expected)

theorem context_comp {final : Signature J} (next : CheckedOperationTransport target final)
    {arity} (ctx : Context source arity) : (move.comp next).context ctx = next.context (move.context ctx) := by
  induction ctx with
  | empty => rfl
  | extend earlier fields ih =>
    simp only [context, ih, Option.map_map]
    apply congrArg (Context.extend (next.context (move.context earlier)))
    funext slot
    cases fields slot with
    | none => simp only [Option.map_none]
    | some entry => simp only [Option.map_some, Function.comp_apply, move.index_comp next]

theorem context_identity {arity} (ctx : Context source arity) : (identity source).context ctx = ctx := by
  induction ctx with
  | empty => rfl
  | extend earlier fields ih =>
    simp only [context, ih]
    apply congrArg (Context.extend earlier)
    funext slot
    cases fields slot with
    | none => rfl
    | some entry =>
      exact congrArg some (congrArg (IndexAt.mk entry.parent entry.indexCube entry.project entry.restrict)
        (code_identity entry.expected))

private theorem term_application_comp {scope : DemandScope.{m,m,m} J}
    (op : source.Operation) {head : Head J} (same : source.head op = head)
    (args : Arguments head (DemandTerm (source.profile C) scope)) :
    move.term C (termApplication C op same args) =
      termApplication C (move.operation op) ((move.head_eq op).trans same) (fun slot => move.term C (args slot)) := by
  cases same
  rfl

theorem term_comp {final : Signature J} (next : CheckedOperationTransport target final)
    {scope : DemandScope.{m,m,m} J} {i d} (written : DemandTerm (source.profile C) scope i d) :
    (move.comp next).term C written = next.term C (move.term C written) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op args ih =>
    change termApplication C (next.operation (move.operation op)) ((next.head_eq (move.operation op)).trans (move.head_eq op))
      (fun slot => (move.comp next).term C (args slot)) =
      next.term C (termApplication C (move.operation op) (move.head_eq op) (fun slot => move.term C (args slot)))
    rw [term_application_comp]
    exact congrArg (termApplication C _ _) (funext ih)

theorem term_identity {scope : DemandScope.{m,m,m} J} {i d} (written : DemandTerm (source.profile C) scope i d) :
    (identity source).term C written = written := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih => exact congrArg (DemandTerm.call (R := source.profile C) op) (funext ih)

private theorem context_cast {before after : Head J} (same : before = after) (value : Context source before.inputs) :
    move.context (cast (congrArg (fun head => Context source head.inputs) same) value) =
      cast (congrArg (fun head => Context target head.inputs) same) (move.context value) := by
  cases same
  rfl

private theorem code_cast {before after : Head J} (same : before = after) {i d} (value : Code source before.inputs.scope i d) :
    move.code (cast (congrArg (fun head => Code source head.inputs.scope i d) same) value) =
      cast (congrArg (fun head => Code target head.inputs.scope i d) same) (move.code value) := by
  cases same
  rfl

private theorem cell_code_cast {before after : Head J} (same : before = after) {d}
    (value : Code source before.inputs.scope before.sort d) :
    move.code (cast (congrArg (fun head => Code source head.inputs.scope head.sort d) same) value) =
      cast (congrArg (fun head => Code target head.inputs.scope head.sort d) same) (move.code value) := by
  cases same
  rfl

theorem targetContext_comp {final : Signature J} (next : CheckedOperationTransport target final)
    (op : source.Operation) (ctx : Context source (source.head op).inputs) :
    (move.comp next).targetContext op ctx = next.targetContext (move.operation op) (move.targetContext op ctx) := by
  unfold targetContext
  rw [next.context_cast (move.head_eq op).symm, move.context_comp, cast_cast]
  rfl

theorem targetCode_comp {final : Signature J} (next : CheckedOperationTransport target final)
    (op : source.Operation) {i d} (value : Code source (source.head op).inputs.scope i d) :
    (move.comp next).targetCode op value = next.targetCode (move.operation op) (move.targetCode op value) := by
  unfold targetCode
  rw [next.code_cast (move.head_eq op).symm, move.code_comp, cast_cast]
  rfl

theorem targetCellCode_comp {final : Signature J} (next : CheckedOperationTransport target final)
    (op : source.Operation) {d} (value : Code source (source.head op).inputs.scope (source.head op).sort d) :
    (move.comp next).targetCellCode op value = next.targetCellCode (move.operation op) (move.targetCellCode op value) := by
  unfold targetCellCode
  rw [next.cell_code_cast (move.head_eq op).symm, move.code_comp, cast_cast]
  rfl

theorem targetContext_identity (op : source.Operation) (ctx : Context source (source.head op).inputs) :
    (identity source).targetContext op ctx = ctx := context_identity ctx

theorem targetCode_identity (op : source.Operation) {i d} (value : Code source (source.head op).inputs.scope i d) :
    (identity source).targetCode op value = value := code_identity value

theorem targetCellCode_identity (op : source.Operation) {d} (value : Code source (source.head op).inputs.scope (source.head op).sort d) :
    (identity source).targetCellCode op value = value := code_identity value

private theorem equation_at_comp {i d} (op : source.Operation) {head : Head J} (same : source.head op = head)
    (face : BoundSides.CubeSub head.cube d) (arrow : J.Hom head.sort i) (result : Code source head.inputs.scope i d) :
    move.equation (equationAt op same face arrow result) =
      equationAt (move.operation op) ((move.head_eq op).trans same) face arrow (move.code result) := by
  cases same
  rfl

theorem equation_comp {final : Signature J} (next : CheckedOperationTransport target final) {i d}
    (written : Equation source i d) : (move.comp next).equation written = next.equation (move.equation written) := by
  change equationAt ((move.comp next).operation written.op) ((move.comp next).head_eq written.op)
    written.face written.project ((move.comp next).code written.result) =
      next.equation (equationAt (move.operation written.op) (move.head_eq written.op) written.face written.project (move.code written.result))
  rw [next.equation_at_comp, move.code_comp]
  rfl

theorem equation_identity {i d} (written : Equation source i d) : (identity source).equation written = written := by
  cases written with
  | mk op face arrow result =>
    change Equation.mk op face arrow ((identity source).code result) = _
    rw [code_identity]

end CheckedOperationTransport

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
