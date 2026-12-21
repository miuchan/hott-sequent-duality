import CubicalSignatureOutputRetainedMethodSemantics
import CubicalSignatureAppendedMethodAlignment

namespace NatCubical.Glue.Sections.SignatureOutputInheritedMethod

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (BranchAlignment Embeds)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open SignatureCompleteTerms (Raw)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (HeadNames)
open LedgerIteration

universe m u

noncomputable section

section BeforeAdmission

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {sorts : Names SortLabel J.Obj}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  (before : Table.Checked sorts old) (fresh : Table.Checked sorts new)
  (printOld : Nat → OldLabel) (printJoined : Nat → OldLabel ⊕ NewLabel) (printToken : Nat → Token)
  {firstHead nextHead : Nat} {labels : List Nat}

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before fresh
set_option hygiene false in
local notation "OldRegistry" => before.numericRegistry printOld printToken
set_option hygiene false in
local notation "JoinedRegistry" => (Joined).numericRegistry printJoined printToken

variable (tag : printJoined nextHead = Sum.inl (printOld firstHead))

include tag in
/-- Resolve the old tagged name before any guard body is supplied.
    The resolved external tape and dependent input slots are unchanged. -/
theorem check_tagged_before_append :
    ((JoinedRegistry).check nextHead labels).map Subtype.val =
      ((OldRegistry).check firstHead labels).map (Table.oldTyped old new sorts before fresh ∘ Subtype.val) := by
  have named : Table.Checked.printedName printJoined printToken nextHead labels =
      Table.oldName (Table.Checked.printedName printOld printToken firstHead labels) :=
    Prod.ext tag rfl
  calc
    _ = (Joined).names.lookup (Table.Checked.printedName printJoined printToken nextHead labels) :=
      (Joined).numeric_check printJoined printToken nextHead labels
    _ = (Joined).names.lookup (Table.oldName (Table.Checked.printedName printOld printToken firstHead labels)) :=
      congrArg (Joined).names.lookup named
    _ = (before.names.lookup (Table.Checked.printedName printOld printToken firstHead labels)).map
        (Table.oldTyped old new sorts before fresh) :=
      Table.lookup_old_typed old new sorts before fresh _
    _ = _ := (congrArg (Option.map (Table.oldTyped old new sorts before fresh))
      (before.numeric_check printOld printToken firstHead labels)).symm.trans (Option.map_map _ _ _)

variable (selected : Resolved (OldRegistry) firstHead labels)
  (found : (OldRegistry).check firstHead labels = some selected)

include tag found in
private theorem next_value :
    ((JoinedRegistry).check nextHead labels).map Subtype.val =
      some (Table.oldTyped old new sorts before fresh selected.val) := by
  rw [check_tagged_before_append before fresh printOld printJoined printToken tag, found]
  rfl

include tag found in
private theorem next_resolves :
    (JoinedRegistry).resolves nextHead labels
      ((Joined).interleaved.decode (Table.oldTyped old new sorts before fresh selected.val)) := by
  obtain ⟨actual, _, routed⟩ := Option.map_eq_some_iff.mp (next_value before fresh printOld printJoined printToken tag selected found)
  exact routed ▸ actual.property

/-- Construct branch alignment upstream of the body and its admission.
    It needs no hypothetical accepted step. -/
def branchBeforeAppend : BranchAlignment (OldRegistry) (JoinedRegistry) firstHead labels nextHead labels where
  first := selected
  firstRead := found
  next := ⟨Table.oldTyped old new sorts before fresh selected.val, next_resolves before fresh printOld printJoined printToken tag selected found⟩
  nextRead := by
    obtain ⟨actual, read, eq⟩ := Option.map_eq_some_iff.mp (next_value before fresh printOld printJoined printToken tag selected found)
    exact read.trans (congrArg some (Subtype.ext eq))
  profile := (Table.old_head old new sorts before fresh selected.val).symm

set_option hygiene false in
local notation "Aligned" => branchBeforeAppend before fresh printOld printJoined printToken tag selected found

private theorem firstResolved {first next : Resolved (JoinedRegistry) nextHead labels} : first = next := by
  apply Subtype.ext
  have a := ((Joined).names.exact _ _).mpr ((Joined).numeric_denotes printJoined printToken first)
  have b := ((Joined).names.exact _ _).mpr ((Joined).numeric_denotes printJoined printToken next)
  exact Option.some.inj (a.symm.trans b)

variable (children : Slot selected.val → Raw (JoinedRegistry))

/-- Functional reindexing of the actual retained slot family. -/
def taggedOperandsBeforeAppend (branch : Resolved (JoinedRegistry) nextHead labels) (slot : Slot branch.val) :
    Raw (JoinedRegistry) :=
  let same := congrArg Subtype.val (firstResolved before fresh printJoined printToken (first := branch) (next := (Aligned).next))
  children (Eq.ndrec (motive := fun operation : (Joined).signature.Operation => Slot operation) slot same)

def taggedCallBeforeAppend : Raw (JoinedRegistry) :=
  .call nextHead labels (taggedOperandsBeforeAppend before fresh printOld printJoined printToken tag selected found children)

theorem taggedCallBeforeAppend_embeds
    (original : ∀ resolved : Resolved (OldRegistry) firstHead labels, Slot resolved.val → Raw (OldRegistry))
    (compiled : ∀ slot, Embeds (original selected slot) (children slot)) :
    Embeds (.call firstHead labels original)
      (taggedCallBeforeAppend before fresh printOld printJoined printToken tag selected found children) :=
  .call (Aligned) compiled


section NamedCall

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {scope : DemandScope.{m,m,m} J} (variables : Names VarLabel scope.Variable)

/-- A displayed capture is exactly one named variable at the
    selected constructor argument's original sort and degree. -/
structure Captured (grade : J.Obj × Nat) where
  slot : scope.Variable
  token : VarLabel
  named : variables.denotes token slot
  fitted : (scope.sort slot, scope.cube slot) = grade

namespace Captured

variable {variables} {grade : J.Obj × Nat} (argument : Captured variables grade)

def symbolic : Symbolic (Joined) variables grade.1 grade.2 :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) variables grade.1 grade.2) argument.fitted)
    (Symbolic.ofVariable argument.token argument.slot argument.named)

theorem symbolic_licensed (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) scope → Prop) :
    (argument.symbolic before fresh).code.Licensed domains C available := by
  cases argument with
  | mk slot token name fitted =>
    cases fitted
    exact .var slot

end Captured

variable (captured : ∀ slot : Slot selected.val, Captured variables
  ((before.signature.head selected.val).inputs.scope.sort slot,
    (before.signature.head selected.val).inputs.scope.cube slot))

/-- The named body calls the inherited operation at exactly its
    original retained dependent arguments. -/
def symbolicCallBeforeAppend :
    Symbolic (Joined) variables (before.signature.head selected.val).sort (before.signature.head selected.val).cube :=
  Symbolic.call (HeadNames.numeric (Joined) printJoined printToken) (Aligned).next
    (fun slot => (captured slot).symbolic before fresh)

theorem symbolicCall_operation :
    (symbolicCallBeforeAppend before fresh printOld printJoined printToken tag selected found variables captured).code =
      .apply (Table.oldTyped old new sorts before fresh selected.val) (fun slot => ((captured slot).symbolic before fresh).code) := rfl

variable (domain : Signature.Domains (Joined).signature)
  {arity : Arity J} (context : Signature.Context (Joined).signature arity)
  (typedContext : arity.scope = scope)

/-- With the actual substituted guards, licensing this upper term
    requires no separate rule about the constructor it calls. -/
theorem symbolicCall_licensed
    (available : DemandTest ((Joined).signature.profile C) scope → Prop)
    (guards : ∀ guard : (domain.context (Aligned).next.val).Guard,
      available (((domain.context (Aligned).next.val).test C guard).substitutePositive
        (fun slot => ((captured slot).symbolic before fresh).code.lower C))) :
    (symbolicCallBeforeAppend before fresh printOld printJoined printToken tag selected found variables captured).code.Licensed
      domain C available :=
  .apply (Aligned).next.val (fun slot => ((captured slot).symbolic before fresh).code)
    (fun slot => (captured slot).symbolic_licensed before fresh domain available) guards

end NamedCall

end BeforeAdmission

section InferredArguments

open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Context)
open SignatureOutputInferredSites (Request)
open SignatureOutputRetainedMethod (slotProfile)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables variableNamed)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printOld : Nat → earlier.Label) (printToken : Nat → Token)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => (Before).numericRegistry printOld printToken

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier (Registry) environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable {state : State.{u} Value} {source : Occurrence (Registry)}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)

/-- The expected profile comes from the inherited argument slot; the
    fit is read from the actual native occurrence's retained trace. -/
structure OperandFit (index : Nat) (grade : J.Obj × Nat) where
  typed : checked.site.parameters.inputs.scope.Variable
  origin : checked.trace.final.origin (checked.trace.rawSlot typed) = index
  profile : slotProfile checked typed = grade

private theorem lookup_origin (index : Nat) (raw : checked.trace.final.Scope)
    (found : checked.trace.final.names.lookup (request.labels.print index) = some raw) :
    checked.trace.final.origin (checked.trace.rawSlot (checked.trace.typedSlot raw)) = index := by
  have exactRead := (checked.trace.final.names.exact (request.labels.print index) raw).mp found
  have same := (checked.trace.inferred_names (request.labels.print index) raw).mp exactRead
  exact (congrArg checked.trace.final.origin (checked.trace.raw_typed raw)).trans (request.labels.injective same).symm

def operandFit (index : Nat) (grade : J.Obj × Nat) : Option (OperandFit printOld printToken checked index grade) :=
  letI := request.sortEq
  (checked.trace.final.names.lookup (request.labels.print index)).attach.bind fun located =>
    let slot := checked.trace.typedSlot located.val
    if agrees : slotProfile checked slot = grade then
      some ⟨slot, lookup_origin printOld printToken checked index located.val located.property, agrees⟩ else none

private theorem fit_unique {index : Nat} {grade : J.Obj × Nat}
    {first next : OperandFit printOld printToken checked index grade}
    (same : first.typed = next.typed) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem operandFit_replay {index : Nat} {grade : J.Obj × Nat}
    (fit : OperandFit printOld printToken checked index grade) :
    operandFit printOld printToken checked index grade = some fit := by
  let raw := checked.trace.rawSlot fit.typed
  have named := (checked.trace.inferred_names (request.labels.print index) raw).mpr
    (congrArg request.labels.print fit.origin).symm
  have read := (checked.trace.final.names.exact (request.labels.print index) raw).mpr named
  unfold operandFit
  rw [Option.attach_eq_some _ ⟨raw, read⟩, Option.bind_some]
  have moved : checked.trace.typedSlot raw = fit.typed := checked.trace.typed_raw fit.typed
  dsimp only
  rw [dite_eq_left ((congrArg (slotProfile checked) moved).trans fit.profile)]
  exact congrArg some (fit_unique printOld printToken checked moved)

variable {head : Nat} {labels : List Nat} (selected : Resolved (Registry) head labels)
  (operands : ∀ branch : Resolved (Registry) head labels, Slot branch.val → Raw (Registry))

def operandGrade (slot : Slot selected.val) : J.Obj × Nat :=
  (((Before).signature.head selected.val).inputs.scope.sort slot,
    ((Before).signature.head selected.val).inputs.scope.cube slot)

structure LocalOperand (slot : Slot selected.val) where
  index : Nat
  written : operands selected slot = .localVar index
  fit : OperandFit printOld printToken checked index (operandGrade printOld printToken selected slot)

def readLocalOperand (slot : Slot selected.val) : Option (LocalOperand printOld printToken checked selected operands slot) :=
  match found : operands selected slot with
  | .localVar index =>
    (operandFit printOld printToken checked index (operandGrade printOld printToken selected slot)).map
      fun fit => ⟨index, found, fit⟩
  | _ => none

theorem readLocalOperand_replay {slot : Slot selected.val}
    (actual : LocalOperand printOld printToken checked selected operands slot) :
    readLocalOperand printOld printToken checked selected operands slot = some actual := by
  rcases actual with ⟨index, written, fit⟩
  unfold readLocalOperand
  split
  · rename_i located checkedLocal
    have same : located = index := SignatureCompleteTerms.Raw.localVar.inj (checkedLocal.symm.trans written)
    subst located
    rw [operandFit_replay printOld printToken checked fit]
    rfl
  · rename_i notLocal
    exact (notLocal index written).elim

/-- Decide the supported method fragment pointwise in the actual
    retained family, with no finite arity hypothesis. -/
def collectLocalOperands : Option (∀ slot, LocalOperand printOld printToken checked selected operands slot) := by
  classical
  exact if found : ∀ slot, (readLocalOperand printOld printToken checked selected operands slot).isSome then
    some (fun slot => (readLocalOperand printOld printToken checked selected operands slot).get (found slot))
  else none

theorem collectLocalOperands_iff :
    (collectLocalOperands printOld printToken checked selected operands).isSome ↔
      ∀ slot, Nonempty (LocalOperand printOld printToken checked selected operands slot) := by
  classical
  unfold collectLocalOperands
  split
  · rename_i witnessed
    exact ⟨fun _ slot => ⟨(readLocalOperand printOld printToken checked selected operands slot).get (witnessed slot)⟩, fun _ => rfl⟩
  · rename_i fails
    constructor
    · intro no
      cases no
    · intro claimed
      exact (fails (fun slot => let ⟨actual⟩ := claimed slot
        Option.isSome_of_eq_some (readLocalOperand_replay printOld printToken checked selected operands actual))).elim


section ActualRead

open SignatureBasedJReplay (CheckedBetaWithOutput coreReadWithOutput)

variable {point motive : Raw (Registry)} {result : Value state.context}
  (beta : CheckedBetaWithOutput (Registry) environment external full supplier Adapter output state.locals point motive
    (.call head labels operands) result)

include beta in
/-- An upper method that actually passed beta supplies the old
    resolved head and real lexical certificate. -/
theorem beta_method_call_read :
    ∃ actual : Resolved (Registry) head labels, (Registry).check head labels = some actual ∧
      ∃ certificate,
        supplier.node state.context state.locals head labels actual (operands actual)
          (fun slot => coreReadWithOutput (Registry) environment external full supplier Adapter output
            state.context state.locals (operands actual slot)) = some certificate := by
  obtain ⟨result, elaborated, _⟩ := Option.bind_eq_some_iff.mp beta.inputs.methodRead
  rw [SignatureCompleteTerms.elaborateWithOutput] at elaborated
  obtain ⟨actual, found, applied⟩ := Option.bind_eq_some_iff.mp elaborated
  obtain ⟨certificate, node, _⟩ := Option.bind_eq_some_iff.mp applied
  exact ⟨actual, found, certificate, node⟩

end ActualRead


section Upper

variable {Index : Type m}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (Registry))
  (position : BetaSites sites) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "BetaOp" => Allocated.appendedOp (Token := Token) Expanded (Before) (Pair).beta
set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair spelling

include atSite in
private theorem exact_site :
    Expanded (Pair).beta = checked.site := by
  rw [generated_beta]
  exact atSite

include atSite in
private theorem same_arity :
    ((Joined).signature.head BetaOp).inputs = checked.site.parameters.inputs :=
  (congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) Expanded (Before) (Pair).beta)).trans
    (congrArg (fun site => site.parameters.inputs) (exact_site printOld printToken checked sites position atSite))

private theorem profile_change {first next : Arity J} (same : first = next) (slot : next.scope.Variable) :
    let moved := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same.symm) slot
    (first.scope.sort moved, first.scope.cube moved) = (next.scope.sort slot, next.scope.cube slot) := by
  cases same
  rfl

/-- Reuse the actual inferred parameter address and the verified
    spelling for that address in the emitted beta scope. -/
def capture {index : Nat} {grade : J.Obj × Nat} (fit : OperandFit printOld printToken checked index grade) :
    Captured Variables grade :=
  let aligned := same_arity printOld printToken checked sites position atSite
  let slot := cast (congrArg (fun arity : Arity J => arity.scope.Variable) aligned.symm) fit.typed
  let token := variableNamed earlier Expanded Pair spelling slot
  ⟨slot, token.val, token.property, (profile_change aligned fit.typed).trans fit.profile⟩

variable (nextHead : Nat) (printJoined : Nat → earlier.Label ⊕ CompanionAddresses sites)
  (tag : printJoined nextHead = Sum.inl (printOld head))
  (selectedAt : (Registry).check head labels = some selected)

set_option hygiene false in
local notation "TargetRegistry" => (Joined).numericRegistry printJoined printToken
set_option hygiene false in
local notation "Aligned" => branchBeforeAppend (Before) (Fresh) printOld printJoined printToken tag selected selectedAt

def inheritedResultGrade : J.Obj × Nat :=
  (((Before).signature.head selected.val).sort, ((Before).signature.head selected.val).cube)

structure PreparedUpper where
  locals : ∀ slot, LocalOperand printOld printToken checked selected operands slot
  grade : inheritedResultGrade printOld printToken selected = ((Pair).sort, (Pair).degree)

/-- A method is ready when every actual retained subterm has the
    required variable profile and the result matches the upper rank. -/
def prepareUpper : Option (PreparedUpper printOld printToken checked selected operands sites position) :=
  letI := request.sortEq
  if fit : inheritedResultGrade printOld printToken selected = ((Pair).sort, (Pair).degree) then
    (collectLocalOperands printOld printToken checked selected operands).map fun locals => ⟨locals, fit⟩
  else none

theorem prepareUpper_iff :
    (prepareUpper printOld printToken checked selected operands sites position).isSome ↔
      (∀ slot, Nonempty (LocalOperand printOld printToken checked selected operands slot)) ∧
      inheritedResultGrade printOld printToken selected = ((Pair).sort, (Pair).degree) := by
  unfold prepareUpper
  split <;> rename_i h
  · rw [Option.isSome_map, collectLocalOperands_iff]
    exact ⟨fun found => ⟨found, h⟩, And.left⟩
  · constructor
    · intro empty
      cases empty
    · intro chosen
      exact (h chosen.2).elim

variable (prepared : PreparedUpper printOld printToken checked selected operands sites position)

def taggedSource : Raw (TargetRegistry) :=
  taggedCallBeforeAppend (Before) (Fresh) printOld printJoined printToken tag selected selectedAt
    (fun slot => .localVar (prepared.locals slot).index)

theorem taggedSource_embeds :
    Embeds (.call head labels operands)
      (taggedSource printOld printToken checked selected operands sites position nextHead printJoined tag selectedAt prepared) :=
  taggedCallBeforeAppend_embeds (Before) (Fresh) printOld printJoined printToken tag selected selectedAt
    (fun slot => .localVar (prepared.locals slot).index) operands
    (fun slot => (prepared.locals slot).written.symm ▸ .variableAt (prepared.locals slot).index)

def capturedOperands (slot : Slot selected.val) :
    Captured Variables (operandGrade printOld printToken selected slot) :=
  capture printOld printToken checked sites position atSite spelling (prepared.locals slot).fit

def emitUpper : Symbolic (Joined) Variables (Pair).sort (Pair).degree :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) Variables grade.1 grade.2) prepared.grade)
    (symbolicCallBeforeAppend (Before) (Fresh) printOld printJoined printToken tag selected selectedAt Variables
      (capturedOperands (printOld := printOld) (printToken := printToken) (checked := checked) (selected := selected)
        (operands := operands) (sites := sites) (position := position) (atSite := atSite) (spelling := spelling) prepared))


include atSite in
theorem written_method_embeds {point motive : Raw (Registry)}
    (isSource : source = .jBeta point motive (.call head labels operands)) :
    Embeds (Pair).method
      (taggedSource printOld printToken checked selected operands sites position nextHead printJoined tag selectedAt prepared) := by
  have same : (Expanded (Pair).beta).source = .jBeta point motive (.call head labels operands) :=
    (congrArg Site.source (exact_site printOld printToken checked sites position atSite)).trans isSource
  have method : (Pair).method = .call head labels operands :=
    (Occurrence.jBeta.inj ((Pair).source.symm.trans same)).2.2
  rw [method]
  exact taggedSource_embeds printOld printToken checked selected operands sites position nextHead printJoined tag selectedAt prepared

private theorem cast_named_licensed {environment : DemandScope.{m,m,m} J}
    {names : Names VarLabel environment.Variable} {first next : J.Obj × Nat} (fit : first = next)
    (written : Symbolic (Joined) names first.1 first.2)
    (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) environment → Prop)
    (licenses : written.code.Licensed domains C available) :
    (cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) names grade.1 grade.2) fit) written).code.Licensed
      domains C available := by
  cases fit
  exact licenses

set_option hygiene false in
local notation "Children" => capturedOperands (printOld := printOld) (printToken := printToken) (checked := checked)
  (selected := selected) (operands := operands) (sites := sites) (position := position) (atSite := atSite) (spelling := spelling)
  prepared

/-- The joined upper clause uses only the inherited constructor's
    own guards after substituting the original retained variables. -/
theorem emitUpper_licensed (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head BetaOp).inputs.scope → Prop)
    (guards : ∀ guard : (domains.context (Aligned).next.val).Guard,
      available (((domains.context (Aligned).next.val).test C guard).substitutePositive
        (fun slot => ((Children slot).symbolic (Before) (Fresh)).code.lower C))) :
    (emitUpper printOld printToken checked selected operands sites position atSite spelling nextHead printJoined tag selectedAt prepared).code.Licensed
      domains C available :=
  cast_named_licensed printOld printToken sites prepared.grade
    (symbolicCallBeforeAppend (Before) (Fresh) printOld printJoined printToken tag selected selectedAt Variables Children)
    domains available
    (symbolicCall_licensed (Before) (Fresh) printOld printJoined printToken tag selected selectedAt Variables Children
      domains available guards)

end Upper

end InferredArguments

end
end NatCubical.Glue.Sections.SignatureOutputInheritedMethod
