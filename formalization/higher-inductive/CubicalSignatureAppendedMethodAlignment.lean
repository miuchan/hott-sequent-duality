import CubicalSignatureGeneratedComputationGuards
import CubicalSignatureUnifiedHeadNames

namespace NatCubical.Glue.Sections.SignatureAppendedMethodAlignment

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureGeneratedComputationGuards (BranchAlignment Embeds call_elaborates_forward)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment LocalCompiler)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (step : AdaptiveSequential.Step earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

set_option hygiene false in
local notation "Joined" => step.request.joined

/-- The existing operation is tagged as an old root; its chosen
external branch and dependent input telescope are unchanged. -/
def inherited (op : earlier.signature.Operation) : (Joined).signature.Operation :=
  OperationReindex.operation (Joined).signature (Sum.inl : earlier.Root → step.next.Root) op

theorem inherited_head (op : earlier.signature.Operation) :
    step.next.signature.head (inherited step op) = earlier.signature.head op := rfl

/-- Read the old and widened lexical names through their actual
checked written tables, including the external argument tape. -/
abbrev oldRegistry (_step : AdaptiveSequential.Step earlier) (print : Nat → earlier.Label) (printToken : Nat → Token) :=
  (Before).numericRegistry print printToken

abbrev joinedRegistry (print : Nat → step.next.Label) (printToken : Nat → Token) :=
  (Joined).numericRegistry print printToken

section Names

variable (printOld : Nat → earlier.Label) (printJoined : Nat → step.next.Label)
  (printToken : Nat → Token) {firstHead nextHead : Nat} {labels : List Nat}
  (tag : printJoined nextHead = Sum.inl (printOld firstHead))

set_option hygiene false in
local notation "OldRegistry" => oldRegistry step printOld printToken

set_option hygiene false in
local notation "JoinedRegistry" => joinedRegistry step printJoined printToken

include tag in
/-- The lexical reader's success or failure on every external tape is
the exact named lookup in the inherited namespace. -/
theorem check_tagged :
    ((JoinedRegistry).check nextHead labels).map Subtype.val =
      ((OldRegistry).check firstHead labels).map (fun selected => inherited step selected.val) := by
  have spelling : Table.Checked.printedName printJoined printToken nextHead labels =
      Table.oldName (Table.Checked.printedName printOld printToken firstHead labels) :=
    Prod.ext tag rfl
  calc
    _ = (Joined).names.lookup (Table.Checked.printedName printJoined printToken nextHead labels) :=
      (Joined).numeric_check printJoined printToken nextHead labels
    _ = (Joined).names.lookup (Table.oldName (Table.Checked.printedName printOld printToken firstHead labels)) :=
      congrArg (Joined).names.lookup spelling
    _ = ((Before).names.lookup (Table.Checked.printedName printOld printToken firstHead labels)).map (inherited step) :=
      Table.lookup_old_typed earlier.table step.request.table sorts (Before) step.headers _
    _ = _ :=
      (congrArg (Option.map (inherited step)) ((Before).numeric_check printOld printToken firstHead labels)).symm.trans
        (Option.map_map (inherited step) Subtype.val _)

include tag in
theorem rejects_tagged :
    (JoinedRegistry).check nextHead labels = none ↔ (OldRegistry).check firstHead labels = none := by
  rw [← Option.map_eq_none_iff (f := Subtype.val), check_tagged step printOld printJoined printToken tag,
    Option.map_eq_none_iff]

private theorem exact_value {A : Type m} {p : A → Prop} {found : Option (Subtype p)} {a : A} (proved : p a)
    (read : found.map Subtype.val = some a) : found = some ⟨a, proved⟩ := by
  cases found with
  | none => cases read
  | some selected => exact congrArg some (Subtype.ext (Option.some.inj read))

variable (old : Resolved (OldRegistry) firstHead labels)
  (found : (OldRegistry).check firstHead labels = some old)

include tag found in
theorem check_inherited_value :
    ((JoinedRegistry).check nextHead labels).map Subtype.val = some (inherited step old.val) := by
  rw [check_tagged step printOld printJoined printToken tag, found]
  rfl

include tag found in
private theorem inherited_resolves :
    (JoinedRegistry).resolves nextHead labels ((Joined).interleaved.decode (inherited step old.val)) := by
  obtain ⟨selected, _, exactOp⟩ := Option.map_eq_some_iff.mp
    (check_inherited_value step printOld printJoined printToken tag old found)
  exact exactOp ▸ selected.property

/-- Each inherited call has the actual selected old and joined branch.
The target slot correspondence is the original dependent telescope. -/
def branch : BranchAlignment (OldRegistry) (JoinedRegistry) firstHead labels nextHead labels where
  first := old
  firstRead := found
  next := ⟨inherited step old.val, inherited_resolves step printOld printJoined printToken tag old found⟩
  nextRead := exact_value _ (check_inherited_value step printOld printJoined printToken tag old found)
  profile := (inherited_head step old.val).symm

theorem branch_next :
    (branch step printOld printJoined printToken tag old found).next.val = inherited step old.val := rfl

theorem branch_slot (slot : Slot old.val) :
    (branch step printOld printJoined printToken tag old found).slot slot = slot := rfl

private theorem same_target (first next : Resolved (JoinedRegistry) nextHead labels) : first = next := by
  apply Subtype.ext
  have fromFirst := ((Joined).names.exact _ _).mpr
    ((Joined).numeric_denotes printJoined printToken first)
  have fromNext := ((Joined).names.exact _ _).mpr
    ((Joined).numeric_denotes printJoined printToken next)
  exact Option.some.inj (fromFirst.symm.trans fromNext)

/-- Forward written target arguments along the actual selected
inherited reference, even for arbitrarily many retained slots. -/
def taggedOperands (children : Slot old.val → SignatureCompleteTerms.Raw (JoinedRegistry))
    (selected : Resolved (JoinedRegistry) nextHead labels) (slot : Slot selected.val) :
    SignatureCompleteTerms.Raw (JoinedRegistry) :=
  let same := congrArg Subtype.val (same_target step printJoined printToken selected
    (branch step printOld printJoined printToken tag old found).next)
  children (Eq.ndrec (motive := fun op : (Joined).signature.Operation => Slot op) slot same)

def taggedCall (children : Slot old.val → SignatureCompleteTerms.Raw (JoinedRegistry)) :
    SignatureCompleteTerms.Raw (JoinedRegistry) :=
  .call nextHead labels (taggedOperands step printOld printJoined printToken tag old found children)

theorem taggedOperands_exact (children : Slot old.val → SignatureCompleteTerms.Raw (JoinedRegistry))
    (slot : Slot old.val) :
    let aligned := branch step printOld printJoined printToken tag old found
    taggedOperands step printOld printJoined printToken tag old found children aligned.next (aligned.slot slot)
      = children slot := rfl

theorem taggedCall_embeds
    (original : ∀ selected : Resolved (OldRegistry) firstHead labels,
      Slot selected.val → SignatureCompleteTerms.Raw (OldRegistry))
    (children : Slot old.val → SignatureCompleteTerms.Raw (JoinedRegistry))
    (embeds : ∀ slot, Embeds (original old slot) (children slot)) :
    Embeds (.call firstHead labels original) (taggedCall step printOld printJoined printToken tag old found children) :=
  .call (branch step printOld printJoined printToken tag old found) embeds

/-- The same finite numerical layout can be read on either side of the
tag. This requires a finite witness only for the branch using it. -/
def inheritedLayout {count : Nat} (layout : ConstructorOperands.Layout (Slot old.val)) (size : layout.size = count) :
    (branch step printOld printJoined printToken tag old found).Finite count count :=
  ⟨layout, size, layout, size⟩

theorem inheritedLayout_forward {count : Nat} (layout : ConstructorOperands.Layout (Slot old.val))
    (size : layout.size = count) (i : Fin count) :
    (inheritedLayout step printOld printJoined printToken tag old found layout size).forward i = i :=
  (inheritedLayout step printOld printJoined printToken tag old found layout size).firstIndex_firstSlot i

end Names

/-- Old numeric heads can be renamed at the finite callback boundary,
retaining all written argument positions and external tokens. -/
def retagCompiler (move : Nat → Nat) (joined : LocalCompiler.{u}) : LocalCompiler.{u} where
  identity := joined.identity
  constructor Γ written := joined.constructor Γ { written with head := move written.head }

section Finite

variable (printOld : Nat → earlier.Label) (printJoined : Nat → step.next.Label)
  (printToken : Nat → Token) {firstHead nextHead : Nat} {labels : List Nat}
  (tag : printJoined nextHead = Sum.inl (printOld firstHead))
  (old : Resolved (oldRegistry step printOld printToken) firstHead labels)
  (found : (oldRegistry step printOld printToken).check firstHead labels = some old)

theorem retagged_callback (move : Nat → Nat) (joined : LocalCompiler.{u}) (actual : move firstHead = nextHead)
    {count : Nat} (layout : ConstructorOperands.Layout (Slot old.val)) (size : layout.size = count) :
    (inheritedLayout step printOld printJoined printToken tag old found layout size).CallbackAlignment
      (retagCompiler move joined) joined := by
  intro Γ inputs
  let positions := inheritedLayout step printOld printJoined printToken tag old found layout size
  have preserved : positions.move inputs = inputs := by
    funext i
    exact (positions.move_forward inputs i) ▸
      (congrArg (positions.move inputs) (inheritedLayout_forward step printOld printJoined printToken tag old found layout size i)).symm
  change joined.constructor Γ ⟨move firstHead, labels, count, inputs⟩ =
    joined.constructor Γ ⟨nextHead, labels, count, positions.move inputs⟩
  rw [actual, preserved]

end Finite

section Model

variable {Y : Diagram.{m,m,m} J} (rows : step.next.Rows Y)
  (joined : InfinitaryEnvironment.{m,u} step.next.written.domains rows)

set_option hygiene false in
local notation "View" => step.reduct rows

/-- The finite callback may retag its written request. Pointwise
constructor reads retain their actual typed rows and lexical host. -/
def reductEnvironment (finite : ∀ Γ : Context.{u}, ConstructorOperands.Kernel.Call (Synthesized Γ) →
    Option (Synthesized Γ)) : InfinitaryEnvironment.{m,u} earlier.written.domains (View) where
  localCompiler := ⟨joined.localCompiler.identity, finite⟩
  host Γ :=
    let runtime := joined.host Γ
    ⟨runtime.read, runtime.operand, runtime.read_exact, fun op args valid =>
      runtime.row (inherited step op) args ((step.original_valid rows op args).mp valid)⟩
  result Γ op := joined.result Γ (inherited step op)

/-- Reads of individual operands and result names determine the
inherited lexical interpretation, independently of finite dispatch. -/
structure InheritedReads (old : InfinitaryEnvironment.{m,u} earlier.written.domains (View)) : Prop where
  operands : ∀ (Γ : Context.{u}) (i : J.Obj) (d : Nat) (entry : Synthesized Γ),
    (old.host Γ).read (i := i) (d := d) entry = (joined.host Γ).read (i := i) (d := d) entry
  result : ∀ (Γ : Context.{u}) (op : earlier.signature.Operation)
    (value : (Y.carrier (earlier.signature.head op).sort).At (earlier.signature.head op).cube),
    (old.result Γ op).read value = (joined.result Γ (inherited step op)).read value

theorem reduct_environment_reads
    (finite : ∀ Γ : Context.{u}, ConstructorOperands.Kernel.Call (Synthesized Γ) → Option (Synthesized Γ)) :
    InheritedReads step rows joined (reductEnvironment step rows joined finite) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

variable (printOld : Nat → earlier.Label) (printJoined : Nat → step.next.Label)
  (printToken : Nat → Token) {firstHead nextHead : Nat} {labels : List Nat}
  (tag : printJoined nextHead = Sum.inl (printOld firstHead))
  (resolved : Resolved (oldRegistry step printOld printToken) firstHead labels)
  (found : (oldRegistry step printOld printToken).check firstHead labels = some resolved)

set_option hygiene false in
local notation "Aligned" => branch step printOld printJoined printToken tag resolved found

/-- Domain validity and old rows need no callback comparison. They are
the actual reduct of the widened adaptive model. -/
theorem alignedReading {old : InfinitaryEnvironment.{m,u} earlier.written.domains (View)}
    (reads : InheritedReads step rows joined old)
    (full : LedgerIteration.FullTarget rows (step.next.written.domains.templates C)) :
    (Aligned).ReadingAlignment old joined := by
  constructor
  · intro Γ entries inputs checked slot
    have known := ((old.host Γ).read_exact _ _).mpr (checked slot)
    exact ((joined.host Γ).read_exact _ _).mp ((reads.operands _ _ _ _).symm.trans known)
  · intro inputs admitted
    exact (step.original_valid rows resolved.val inputs).mp admitted
  · intro Γ inputs first next firstInputs nextInputs
    have equal := full.functional first next (fun slot => (firstInputs slot).trans (nextInputs slot).symm)
    exact (reads.result Γ resolved.val _).trans
      (congrArg (fun value => (joined.result Γ (inherited step resolved.val)).read value) equal)

theorem reductReading
    (finite : ∀ Γ : Context.{u}, ConstructorOperands.Kernel.Call (Synthesized Γ) → Option (Synthesized Γ))
    (full : LedgerIteration.FullTarget rows (step.next.written.domains.templates C)) :
    (Aligned).ReadingAlignment (reductEnvironment step rows joined finite) joined :=
  alignedReading step rows joined printOld printJoined printToken tag resolved found
    (reduct_environment_reads step rows joined finite) full

variable (old : InfinitaryEnvironment.{m,u} earlier.written.domains (View))
  (reads : InheritedReads step rows joined old)
  (full : LedgerIteration.FullTarget rows (step.next.written.domains.templates C))
  (external : SignatureExternalProducts.Host.{u}) {Value : Context.{u} → Type (u+2)}
  (oldSupply : SignatureCompleteTerms.Supplier (oldRegistry step printOld printToken) old Value)
  (joinedSupply : SignatureCompleteTerms.Supplier (joinedRegistry step printJoined printToken) joined Value)
  (adapter : SignatureCompleteTerms.Adapter Value) {Γ : Context.{u}}
  (oldLocals nextLocals : List (Value Γ))

set_option hygiene false in
local notation "OldCheck" => SignatureCompleteTerms.elaborate (oldRegistry step printOld printToken)
  old external (step.reduct_full_target rows full) oldSupply adapter Γ oldLocals

set_option hygiene false in
local notation "JoinedCheck" => SignatureCompleteTerms.elaborate (joinedRegistry step printJoined printToken)
  joined external full joinedSupply adapter Γ nextLocals

include reads in
/-- An actual accepted inherited call elaborates to the identical
lexical value after tag insertion and recursive operand translation.
The ordinary independent validity and actual row readings are reused. -/
theorem taggedCall_elaborates (complete : joinedSupply.Complete)
    (original : ∀ selected : Resolved (oldRegistry step printOld printToken) firstHead labels,
      Slot selected.val → SignatureCompleteTerms.Raw (oldRegistry step printOld printToken))
    (translated : Slot resolved.val → SignatureCompleteTerms.Raw (joinedRegistry step printJoined printToken))
    (children : ∀ slot, (JoinedCheck (translated slot)).bind adapter.eraseCore =
      (OldCheck (original resolved slot)).bind adapter.eraseCore)
    {value : Value Γ} (accepted : OldCheck (.call firstHead labels original) = some value) :
    JoinedCheck (taggedCall step printOld printJoined printToken tag resolved found translated) = some value :=
  call_elaborates_forward old joined (Aligned) external external (step.reduct_full_target rows full) full
    oldSupply joinedSupply adapter oldLocals nextLocals
    (alignedReading step rows joined printOld printJoined printToken tag resolved found reads full) complete original
    (taggedOperands step printOld printJoined printToken tag resolved found translated) children accepted

end Model

section Evaluation

variable {Y : Diagram.{m,m,m} J} (rows : step.next.Rows Y)
  {scope : DemandScope.{m,m,m} J}

/-- An inherited checked body has the same evaluation after retagging,
with the actual old reduct and upper model on the same valuation. -/
theorem inherited_code_evaluates {i d} (body : Signature.Code earlier.signature scope i d)
    (valuation : scope.Env Y) (value : (Y.carrier i).At d) :
    DemandTerm.Eval (step.reduct rows) valuation (body.lower C) value ↔
      DemandTerm.Eval rows valuation
        ((OperationReindex.code (Joined).signature (Sum.inl : earlier.Root → step.next.Root) body).lower C) value := by
  let includeRoot : earlier.Root → step.next.Root := Sum.inl
  have read := OperationReindex.eval_iff (Joined).signature includeRoot rows (env := valuation) (body.lower C) value
  have lowers := OperationReindex.lower_code (C := C) (Joined).signature includeRoot body
  exact read.trans ((congrArg (fun term => DemandTerm.Eval rows valuation term value) lowers).to_iff).symm

/-- Independently checked named bodies can be reused in a joined
method. The old root tags are added to exactly their original reads. -/
noncomputable def inheritedSymbolic {variables : Names VarLabel scope.Variable} {i d}
    (written : Symbolic (Before) variables i d) :
    Symbolic (Joined) variables i d :=
  let root : earlier.Root → step.next.Root := Sum.inl
  let label : earlier.Label → step.next.Label := Sum.inl
  have named : ∀ name, step.next.table.names.lookup (label name) = (earlier.table.names.lookup name).map root :=
    fun _ => rfl
  ⟨(Independent.HeaderInclusion.rawInclusion earlier.table.names root label named).term written.term,
    OperationReindex.code (Joined).signature root written.code,
    Independent.HeaderInclusion.term_reads (Joined) earlier.table.names root label named written.read⟩

theorem inheritedSymbolic_evaluates {variables : Names VarLabel scope.Variable} {i d}
    (written : Symbolic (Before) variables i d) (valuation : scope.Env Y) (value : (Y.carrier i).At d) :
    DemandTerm.Eval (step.reduct rows) valuation (written.code.lower C) value ↔
      DemandTerm.Eval rows valuation ((inheritedSymbolic step written).code.lower C) value :=
  inherited_code_evaluates step rows written.code valuation value

variable {Z : Diagram.{m,m,m} J}

/-- Retagging commutes with carrying the old checked method along
an actual map of the widened models. -/
theorem inheritedSymbolic_map {variables : Names VarLabel scope.Variable} {i d}
    (written : Symbolic (Before) variables i d) (valuation : scope.Env Y) (value : (Y.carrier i).At d)
    {target : step.next.Rows Z} {map : DiagramMap Y Z} (carries : DemandInterpretation.Map rows target map)
    (checked : DemandTerm.Eval (step.reduct rows) valuation (written.code.lower C) value) :
    DemandTerm.Eval target (valuation.map map) ((inheritedSymbolic step written).code.lower C)
        ((map.component i).apply value) :=
  ((inheritedSymbolic_evaluates step rows written valuation value).mp checked).map carries

end Evaluation

end NatCubical.Glue.Sections.SignatureAppendedMethodAlignment
