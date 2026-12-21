import CubicalSignatureFiniteAppendTower
import CubicalSignatureOperationReindexTyping

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature

universe m

namespace OperationReindex

section Composition

variable {J : SortCategory.{m,m}} (base : Signature J) {Middle Source : Type m}
    (first : Middle → base.Constructor) (next : Source → Middle)

theorem indexed_compose : indexed (indexed base first) next = indexed base (first ∘ next) :=
  rfl

theorem operation_compose (op : (indexed base (first ∘ next)).Operation) :
    operation base first (operation (indexed base first) next op) = operation base (first ∘ next) op :=
  rfl

theorem code_compose {scope : DemandScope.{m,m,m} J} {i d}
    (value : Code (indexed base (first ∘ next)) scope i d) :
    code base first (code (indexed base first) next value) = code base (first ∘ next) value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply (operation base (first ∘ next) op)) (funext ih)

theorem index_compose {prior : Arity J} {sort d}
    (value : IndexAt (indexed base (first ∘ next)) prior.scope sort d) :
    index base first (prior := prior) (index (indexed base first) next (prior := prior) value) =
      index base (first ∘ next) (prior := prior) value :=
  congrArg (IndexAt.mk value.parent value.indexCube value.project value.restrict) (code_compose base first next value.expected)

theorem context_compose {arity : Arity J} (value : Context (indexed base (first ∘ next)) arity) :
    context base first (context (indexed base first) next value) = context base (first ∘ next) value := by
  induction value with
  | empty => rfl
  | extend earlier fields ih =>
    simp only [context, ih]
    apply congrArg (Context.extend (context base (first ∘ next) earlier))
    funext slot
    cases fields slot with
    | none => rfl
    | some field => exact congrArg some (index_compose base first next field)

theorem equation_compose {i d} (value : Equation (indexed base (first ∘ next)) i d) :
    equation base first (equation (indexed base first) next value) = equation base (first ∘ next) value :=
  congrArg (Equation.mk (operation base (first ∘ next) value.op) value.face value.project)
    (code_compose base first next value.result)

end Composition

end OperationReindex

namespace ProfileCompiler.Independent.AppendCommutation

open DeclarativeRaw.Named (Names)

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
    {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
    {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after

/-- Reading old labels after the checked append recovers the whole
original signature, including each decoded declaration. -/
theorem indexed_old_signature :
    OperationReindex.indexed (Joined).signature (Sum.inl : Old → Old ⊕ New) = before.signature :=
  rfl

theorem oldTyped_eq_operationReindex (op : before.signature.Operation) :
    Inject op = OperationReindex.operation (Joined).signature (Sum.inl : Old → Old ⊕ New) op :=
  rfl

theorem typedCode_eq_operationReindex {scope : DemandScope.{m,m,m} J} {i d}
    (value : Code before.signature scope i d) :
    code before after value = OperationReindex.code (Joined).signature (Sum.inl : Old → Old ⊕ New) value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply (Inject op)) (funext ih)

theorem typedIndex_eq_operationReindex {prior : Arity J} {sort d}
    (value : IndexAt before.signature prior.scope sort d) :
    typedIndex before after (arity := prior) value =
      OperationReindex.index (Joined).signature (Sum.inl : Old → Old ⊕ New) (prior := prior) value :=
  congrArg (IndexAt.mk value.parent value.indexCube value.project value.restrict)
    (typedCode_eq_operationReindex before after value.expected)

theorem typedContext_eq_operationReindex {arity : Arity J} (value : Context before.signature arity) :
    typedContext before after value = OperationReindex.context (Joined).signature (Sum.inl : Old → Old ⊕ New) value := by
  induction value with
  | empty => rfl
  | extend earlier fields ih =>
    simp only [typedContext, OperationReindex.context, ih]
    apply congrArg (Context.extend (OperationReindex.context (Joined).signature (Sum.inl : Old → Old ⊕ New) earlier))
    funext slot
    cases fields slot with
    | none => rfl
    | some field => exact congrArg some (typedIndex_eq_operationReindex before after field)

/-- Widen the entire old typed observation at its actual subject. -/
abbrev typedEquation {i : J.Obj} {d : Nat} (value : Signature.Equation before.signature i d) :
    Signature.Equation (Joined).signature i d :=
  AppendConstruction.Tower.widenEquation before after value

theorem typedEquation_eq_operationReindex {i : J.Obj} {d : Nat} (value : Signature.Equation before.signature i d) :
    typedEquation before after value =
      OperationReindex.equation (Joined).signature (Sum.inl : Old → Old ⊕ New) value :=
  congrArg (Signature.Equation.mk (Inject value.op) value.face value.project)
    (typedCode_eq_operationReindex before after value.result)

def checkedIndexEquation {sig : Signature J} {Var Head : Type m} {heads : Names Head sig.Operation}
    {i : J.Obj} {d : Nat} {written : DeclarativeRaw.Named.Equation Var heads i d} (checked : written.Checked) :
    Signature.Equation sig i d :=
  ⟨checked.op.val, written.face checked.op, written.arrow checked.op, checked.body.code⟩

/-- The equation extracted from the actual widened checking certificate
is the old equation reindexed along the left injection. -/
theorem checkedEquation_eq_operationReindex {i : J.Obj} {d : Nat}
    {written : DeclarativeRaw.Named.Equation VarLabel before.names i d} (checked : written.Checked) :
    checkedIndexEquation (checkedEquation before after checked) =
      OperationReindex.equation (Joined).signature (Sum.inl : Old → Old ⊕ New) (checkedIndexEquation checked) := by
  apply Eq.trans _ (typedEquation_eq_operationReindex before after (checkedIndexEquation checked))
  change Signature.Equation.mk (Inject checked.op.val)
    ((namedEquation before after written).face (Table.sendReference before after checked.op))
    ((namedEquation before after written).arrow (Table.sendReference before after checked.op))
    (code before after checked.body.code) = _
  rw [namedEquation_face_send before after written checked.op, namedEquation_arrow_send before after written checked.op]
  rfl

end ProfileCompiler.Independent.AppendCommutation

namespace ProfileCompiler.Independent.AppendConstruction.FiniteAppendTower.Step

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
    {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
    {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}
    {earlier : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver} (step : Step earlier)

/-- The actual complete domain read by the accepted joined compiler
is exactly the old one under operation reindexing. -/
theorem original_domain_reindexed (op : earlier.signature.Operation) :
    step.next.written.domains.context
        (OperationReindex.operation step.next.signature (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root) op) =
      OperationReindex.context step.next.signature (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
        (earlier.written.domains.context op) := by
  have inherited := AppendCommutation.original_domains earlier.compiled.headers step.headers sortEq solver step.complete
    earlier.body step.addition earlier.compiled.bodyRead step.accepted.scope.lowered
    earlier.compiled.result.named step.accepted.scope.scope op
  exact inherited.trans (AppendCommutation.typedContext_eq_operationReindex earlier.compiled.headers step.headers _)

/-- Every old index equation or actual identity endpoint in an
accepted append retains its full typed observation under the same
left injection. -/
theorem original_equation_reindexed {i d} (law : earlier.written.Law i d) :
    ∃ retained : step.next.written.Law i d,
      step.next.written.equation retained =
        OperationReindex.equation step.next.signature (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
          (earlier.written.equation law) := by
  obtain ⟨retained, exactEquation⟩ := Tower.inherited_equation earlier.compiled.headers step.headers sortEq solver
    earlier.compiled.result (AcceptedModel.compiled step.accepted).result earlier.compiled.bodyRead
    step.accepted.scope.lowered step.complete law
  exact ⟨retained, exactEquation.trans
    (AppendCommutation.typedEquation_eq_operationReindex earlier.compiled.headers step.headers _)⟩

end ProfileCompiler.Independent.AppendConstruction.FiniteAppendTower.Step

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
