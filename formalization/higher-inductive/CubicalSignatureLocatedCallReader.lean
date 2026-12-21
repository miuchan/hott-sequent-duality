import CubicalSignatureNestedBasedMethod
import CubicalSignatureAppendAddresses
import CubicalSignatureAppendOperationReindex
import CubicalSignatureGuardSubstitution

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open SignatureGeneratedComputations (Position Child)
open SignatureNestedInfinitary (Resolved)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureNestedBasedMethod (callAt)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open AdaptiveGuards (GuardedSubstitution Writer)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  (joined : Table.Checked sorts table)
  {native : InterleavedSignature J} {registry : HeadResolution.Registry native}

/-- The selected original branch has exactly its input scope and result
grade in the named target operation. -/
structure CallReference {head : Nat} {labels : List Nat}
    (selected : Resolved registry head labels) where
  name : Table.HeadName (RootLabel := Label) (Token := Token)
  reference : joined.names.Reference name
  profile : joined.signature.head reference.val = native.lower.head selected.val

/-- The compiler supplies the original check equation before asking for
a named reference. A declined branch has no symbolic call rule. -/
structure CallReader (registry : HeadResolution.Registry native) where
  read : ∀ {head labels} (selected : Resolved registry head labels),
    registry.check head labels = some selected → Option (CallReference joined selected)

namespace CallReference

variable {joined} {head : Nat} {labels : List Nat} {selected : Resolved registry head labels}
  (branch : CallReference joined selected)

theorem arity : (joined.signature.head branch.reference.val).inputs = (native.lower.head selected.val).inputs :=
  congrArg Head.inputs branch.profile

theorem grade :
    ((joined.signature.head branch.reference.val).sort, (joined.signature.head branch.reference.val).cube) =
      ((native.lower.head selected.val).sort, (native.lower.head selected.val).cube) :=
  congrArg (fun profile => (profile.sort, profile.cube)) branch.profile

def originalSlot (slot : Slot branch.reference.val) : Slot selected.val :=
  cast (congrArg (fun profile : Head J => profile.inputs.scope.Variable) branch.profile) slot

def joinedSlot (slot : Slot selected.val) : Slot branch.reference.val :=
  cast (congrArg (fun profile : Head J => profile.inputs.scope.Variable) branch.profile.symm) slot

@[simp] theorem original_joinedSlot (slot : Slot selected.val) :
    branch.originalSlot (branch.joinedSlot slot) = slot := by
  rw [originalSlot, joinedSlot, cast_cast]
  rfl

@[simp] theorem joined_originalSlot (slot : Slot branch.reference.val) :
    branch.joinedSlot (branch.originalSlot slot) = slot := by
  rw [originalSlot, joinedSlot, cast_cast]
  rfl

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

abbrev AtSlot (slot : Slot selected.val) :=
  Symbolic joined names ((native.lower.head selected.val).inputs.scope.sort slot)
    ((native.lower.head selected.val).inputs.scope.cube slot)

abbrev Operands :=
  ∀ slot : Slot selected.val, AtSlot (joined := joined) (names := names) slot

private def changeOperands {source target : Head J} (exact : source = target)
    (operands : ∀ slot : target.inputs.scope.Variable,
      Symbolic joined names (target.inputs.scope.sort slot) (target.inputs.scope.cube slot)) :
    ∀ slot : source.inputs.scope.Variable,
      Symbolic joined names (source.inputs.scope.sort slot) (source.inputs.scope.cube slot) := by
  cases exact
  exact operands

def operands (children : Operands (joined := joined) (names := names) (selected := selected)) :
    SignatureNestedBasedMethod.Operands (names := names) joined branch.reference :=
  changeOperands branch.profile children

private theorem changeOperands_exact {source target : Head J} (exact : source = target)
    (operands : ∀ slot : target.inputs.scope.Variable,
      Symbolic joined names (target.inputs.scope.sort slot) (target.inputs.scope.cube slot))
    (slot : target.inputs.scope.Variable) :
    HEq (changeOperands exact operands (cast (congrArg (fun profile : Head J => profile.inputs.scope.Variable) exact.symm) slot))
      (operands slot) := by
  cases exact
  rfl

theorem operand_exact (children : Operands (joined := joined) (names := names) (selected := selected))
    (slot : Slot selected.val) :
    HEq (branch.operands children (branch.joinedSlot slot)) (children slot) :=
  changeOperands_exact branch.profile children slot

def symbolic (children : Operands (joined := joined) (names := names) (selected := selected)) :
    Symbolic joined names (native.lower.head selected.val).sort (native.lower.head selected.val).cube :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic joined names grade.1 grade.2) branch.grade)
    (callAt joined branch.reference (branch.operands children))

end CallReference

section Evaluation

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureIntrinsicBoundaries (Realizes)

universe u

variable {joined} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (joined.signature.profile C) Y)
  {name : Table.HeadName (RootLabel := Label) (Token := Token)}
  (selected : joined.names.Reference name)
  {expected : Head J} (matched : joined.signature.head selected.val = expected)

private def rowInputs (row : rows.Row selected.val) :
    ∀ slot : expected.inputs.scope.Variable,
      (Y.carrier (expected.inputs.scope.sort slot)).At (expected.inputs.scope.cube slot) := by
  cases matched
  exact rows.input row

private def rowOutput (row : rows.Row selected.val) : (Y.carrier expected.sort).At expected.cube := by
  cases matched
  exact rows.output row

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (valuation : scope.Env Y)

private theorem evaluatesAtProfile (row : rows.Row selected.val)
    (terms : ∀ slot : expected.inputs.scope.Variable,
      Symbolic joined names (expected.inputs.scope.sort slot) (expected.inputs.scope.cube slot))
    (operands : ∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (rowInputs rows selected matched row slot)) :
    let call : Symbolic joined names expected.sort expected.cube :=
      cast (congrArg (fun grade : J.Obj × Nat => Symbolic joined names grade.1 grade.2)
        (congrArg (fun profile : Head J => (profile.sort, profile.cube)) matched))
        (callAt joined selected (CallReference.changeOperands matched terms))
    DemandTerm.Eval rows valuation (call.code.lower C) (rowOutput rows selected matched row) := by
  cases matched
  change ∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (rows.input row slot) at operands
  exact DemandTerm.Eval.call (records := rows) (env := valuation) (op := selected.val)
    (fun slot => (terms slot).code.lower C) row operands

namespace CallReference

variable {head : Nat} {labels : List Nat} {branch : Resolved registry head labels}
  (call : CallReference joined branch)

/-- Read the actual joined row at the original lexical slot. -/
def input (row : rows.Row call.reference.val) (slot : Slot branch.val) :
    (Y.carrier ((native.lower.head branch.val).inputs.scope.sort slot)).At
      ((native.lower.head branch.val).inputs.scope.cube slot) :=
  rowInputs rows call.reference call.profile row slot

/-- Read the actual joined row result at the unchanged original grade. -/
def output (row : rows.Row call.reference.val) :
    (Y.carrier (native.lower.head branch.val).sort).At (native.lower.head branch.val).cube :=
  rowOutput rows call.reference call.profile row

variable {domains : Signature.Domains joined.signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {Γ : Context.{u}} {result : Value Γ}

/-- The named call evaluates at precisely this joined row and all its
checked operands, in the original profile. -/
theorem realizes (terms : Operands (joined := joined) (names := names) (selected := branch))
    (row : rows.Row call.reference.val)
    (operands : ∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (input rows call row slot))
    (denoted : Denotes joined environment result (output rows call row)) :
    Realizes joined names environment Γ valuation (call.symbolic terms) result :=
  ⟨_, evaluatesAtProfile rows call.reference call.profile valuation row terms operands, denoted⟩

end CallReference

end Evaluation

section Licensing

variable {joined} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains joined.signature)
  {arity : Arity J} {names : Names VarLabel arity.scope.Variable}
  (context : Signature.Context joined.signature arity)
  {name : Table.HeadName (RootLabel := Label) (Token := Token)}
  (reference : joined.names.Reference name)
  {expected : Head J} (profile : joined.signature.head reference.val = expected)

private theorem licensesAtProfile
    (terms : ∀ slot : expected.inputs.scope.Variable,
      Symbolic joined names (expected.inputs.scope.sort slot) (expected.inputs.scope.cube slot)) :
    let call : Symbolic joined names expected.sort expected.cube :=
      cast (congrArg (fun grade : J.Obj × Nat => Symbolic joined names grade.1 grade.2)
        (congrArg (fun profile : Head J => (profile.sort, profile.cube)) profile))
        (callAt joined reference (CallReference.changeOperands profile terms))
    call.code.Licensed domains C (Writer context) ↔
      ∃ supplied : GuardedSubstitution (C := C) domains (domains.context reference.val) context,
        supplied.values = fun slot => (CallReference.changeOperands profile terms slot).code := by
  cases profile
  exact GuardedSubstitution.licensed_call_iff (domains := domains) (after := context) (op := reference.val)
    (fun slot => (terms slot).code)

namespace CallReference

variable {head : Nat} {labels : List Nat} {branch : Resolved registry head labels}
  (call : CallReference joined branch)

/-- Guard admission checks precisely the joined syntax supplied at
each original slot, after moving to the selected head's exact profile. -/
theorem licensed_iff (terms : Operands (joined := joined) (names := names) (selected := branch)) :
    (call.symbolic terms).code.Licensed domains C (Writer context) ↔
      ∃ supplied : GuardedSubstitution (C := C) domains (domains.context call.reference.val) context,
        supplied.values = fun slot => (call.operands terms slot).code :=
  licensesAtProfile domains context call.reference call.profile terms

end CallReference

end Licensing

section Tagged

variable {Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  (before : Table.Checked sorts old) (fresh : Table.Checked sorts new)
  {registry : HeadResolution.Registry before.interleaved} (heads : HeadNames before registry)

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before fresh
set_option hygiene false in
local notation "OldTag" => Table.oldTyped old new sorts before fresh

variable {head : Nat} {labels : List Nat} (selected : Resolved registry head labels)

/-- The unchanged original tape chooses its old name in the joined
table. The typed operation and its entire head are inherited verbatim. -/
def taggedReference : CallReference Joined selected :=
  ⟨Table.oldName (heads.name head labels), Table.sendReference before fresh ⟨selected.val, heads.exact selected⟩,
    rfl⟩

theorem taggedReference_operation :
    (taggedReference before fresh heads selected).reference.val =
      OperationReindex.operation (Joined).signature (Sum.inl : Old → Old ⊕ New) selected.val :=
  Independent.AppendCommutation.oldTyped_eq_operationReindex before fresh selected.val

theorem taggedReference_lookup :
    (Joined).names.lookup (Table.oldName (heads.name head labels)) = some (OldTag selected.val) :=
  ((Joined).names.exact _ _).mpr (taggedReference before fresh heads selected).reference.property

def taggedCallReader : CallReader Joined registry :=
  ⟨fun selected _ => some (taggedReference before fresh heads selected)⟩

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (children : CallReference.Operands (joined := Joined) (names := names) (selected := selected))

theorem taggedReference_code :
    ((taggedReference before fresh heads selected).symbolic children).code =
      .apply (OldTag selected.val) (fun slot => (children slot).code) := rfl

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains (Joined).signature)
  {arity : Arity J} {variables : Names VarLabel arity.scope.Variable}
  (context : Signature.Context (Joined).signature arity)

/-- The actual inherited domain is checked after substituting the
recursively chosen joined operands, including any newly generated symbols. -/
theorem taggedReference_licensed_iff
    (operands : CallReference.Operands (joined := Joined) (names := variables) (selected := selected)) :
    ((taggedReference before fresh heads selected).symbolic operands).code.Licensed domains C (Writer context) ↔
      ∃ supplied : GuardedSubstitution (C := C) domains (domains.context (OldTag selected.val)) context,
        supplied.values = fun slot => (operands slot).code :=
  GuardedSubstitution.licensed_call_iff (domains := domains) (after := context) (op := OldTag selected.val)
    (fun slot => (operands slot).code)

end Tagged

section Source

variable {joined} {head : Nat} {labels : List Nat}
  {root : SignatureCompleteTerms.Raw registry}
  {written : ∀ branch : Resolved registry head labels, Slot branch.val → SignatureCompleteTerms.Raw registry}

structure LocatedCall (reader : CallReader joined registry)
    (position : Position root (.call head labels written)) where
  selected : Resolved registry head labels
  found : registry.check head labels = some selected
  reference : CallReference joined selected
  read : reader.read selected found = some reference

namespace LocatedCall

variable {reader : CallReader joined registry}
  {position : Position root (.call head labels written)} (call : LocatedCall reader position)

/-- No matching by raw equality is needed. This is the chosen
constructor operand, even when different slots contain identical syntax. -/
def operandPosition (slot : Slot call.selected.val) : Position root (written call.selected slot) :=
  .descend position (.callArgument call.selected call.found slot)

theorem operand_exact (slot : Slot call.selected.val) :
    call.operandPosition slot = .descend position (.callArgument call.selected call.found slot) := rfl

/-- Keep the typed operand path alongside its raw endpoint. -/
def operandAddress (slot : Slot call.selected.val) :
    Σ node : SignatureCompleteTerms.Raw registry, Position root node :=
  ⟨written call.selected slot, call.operandPosition slot⟩

/-- Equal written operands still occupy different source addresses
when their original typed slots differ. -/
theorem operandAddress_injective : Function.Injective call.operandAddress := by
  intro first next same
  have endpoints := Sigma.mk.inj same
  have paths : HEq (call.operandPosition first) (call.operandPosition next) := endpoints.2
  unfold operandPosition at paths
  have apart := Position.noConfusion (P := first = next) rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq endpoints.1) paths
  simp only [Position.noConfusionType] at apart
  apply apart
  intro sameParent sameNode _ sameEdge
  have exactSlot := Child.noConfusion (P := first = next) rfl HEq.rfl HEq.rfl sameParent sameNode sameEdge
  simp only [Child.noConfusionType] at exactSlot
  exact exactSlot (fun _ _ _ _ slot => eq_of_heq slot)

end LocatedCall

end Source

end

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch.LocatedCall

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open SignatureGeneratedComputations (Position)
open SignatureNestedInfinitary (Resolved NodeCertificate)
open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Context)
open SignatureComputationScopes (State followWithOutput)
open SignatureCompleteSignature (Locals)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {joined : Table.Checked sorts table}
  {native : InterleavedSignature J} {registry : HeadResolution.Registry native}
  {reader : CallReader joined registry}
  {head : Nat} {labels : List Nat} {root : SignatureCompleteTerms.Raw registry}
  {written : ∀ branch : Resolved registry head labels, Slot branch.val → SignatureCompleteTerms.Raw registry}
  {position : Position root (.call head labels written)} (call : LocatedCall reader position)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains native.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (native.lower.profile C) X}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  (output : SignatureCompleteTerms.OutputReader environment Value)
  {Γ : Context.{u}} (lexical : Locals Γ)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Native" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output Γ lexical
set_option hygiene false in
local notation "Children" => fun slot => (Native (written call.selected slot)).bind Value.eraseCore

/-- Exactly the certificate and output selected by the original
recursive checker after resolving the recorded branch. -/
structure NativeCut (result : Value Γ) where
  certificate : NodeCertificate environment (Children)
  supplied : supplier.node Γ lexical head labels call.selected (written call.selected) (Children) =
    some certificate
  resultAt : output certificate = some result

theorem native_iff {result : Value Γ} :
    Native (.call head labels written) = some result ↔
      Nonempty (NativeCut (external := external) (full := full) (supplier := supplier) call output lexical result) := by
  rw [SignatureCompleteTerms.elaborateWithOutput, call.found, Option.bind_some]
  constructor
  · intro found
    obtain ⟨certificate, supplied, resultAt⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨⟨certificate, supplied, resultAt⟩⟩
  · rintro ⟨⟨certificate, supplied, resultAt⟩⟩
    exact Option.bind_eq_some_iff.mpr ⟨certificate, supplied, resultAt⟩

theorem NativeCut.operand {result : Value Γ}
    (cut : NativeCut (external := external) (full := full) (supplier := supplier) call output lexical result)
    (slot : Slot call.selected.val) :
    ∃ value core,
      Native (written call.selected slot) = some value ∧
      value.eraseCore = some core ∧
      (environment.host Γ).operand core (cut.certificate.inputs slot) := by
  obtain ⟨core, erased, observed⟩ := cut.certificate.typed slot
  obtain ⟨value, checked, exactCore⟩ := Option.bind_eq_some_iff.mp erased
  exact ⟨value, core, checked, exactCore, observed⟩

variable {initial : State.{u} Value}

set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output initial

/-- Constructor operands inherit exactly their parent's reached scope,
even when code with binders appears inside the selected operand. -/
theorem operand_scope (slot : Slot call.selected.val) :
    Follow (call.operandPosition slot) = Follow position := by
  rw [operandPosition, followWithOutput]
  cases Follow position <;> rfl

theorem NativeCut.operand_checked {result : Value Γ}
    (cut : NativeCut (external := external) (full := full) (supplier := supplier) call output lexical result)
    (reached : Follow position = some ⟨Γ, lexical⟩) (slot : Slot call.selected.val) :
    Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ ∧
      ∃ value core, Native (written call.selected slot) = some value ∧
        value.eraseCore = some core ∧
        (environment.host Γ).operand core (cut.certificate.inputs slot) :=
  ⟨(operand_scope (external := external) (full := full) (supplier := supplier) call output slot).trans reached,
    NativeCut.operand call output lexical cut slot⟩

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch.LocatedCall
