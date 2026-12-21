import CubicalSignatureOutputInheritedMethodReader
import CubicalSignatureIntrinsicOutputSemantics
import CubicalSignatureGuardSubstitution

namespace NatCubical.Glue.Sections.SignatureNestedInheritedOperands

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureOutputInheritedMethodReader (Printing OriginalCall)
open SignatureIntrinsicBoundaries (Local Symbolic Extension Checked compile compile_iff CompatibleWithOutput Related Realizes)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureNestedInfinitary (Resolved)
open SignatureCompleteTerms (Raw)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open InfinitaryOperands (Slot)

universe m u

noncomputable section

section BeforeAdmission

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {New Label : Type m} {new : Table SortLabel VarLabel Token New Label} (fresh : Table.Checked sorts new)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table new sorts (Before) fresh

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

/-- Retag a whole checked method or operand before any guard is
    admitted. The original independent named derivation is retained. -/
def widen {i d} (term : Symbolic (Before) names i d) : Symbolic (Joined) names i d :=
  let root : earlier.Root → earlier.Root ⊕ New := Sum.inl
  let label : earlier.Label → earlier.Label ⊕ Label := Sum.inl
  have printed : ∀ name, (Table.append earlier.table new).names.lookup (label name) =
      (earlier.table.names.lookup name).map root := fun _ => rfl
  ⟨(Independent.HeaderInclusion.rawInclusion earlier.table.names root label printed).term term.term,
    OperationReindex.code (Joined).signature root term.code,
    Independent.HeaderInclusion.term_reads (Joined) earlier.table.names root label printed term.read⟩

variable {Y : Diagram.{m,m,m} J}
  (joinedRows : DemandInterpretation ((Joined).signature.profile C) Y)

theorem widen_evaluates {i d} (term : Symbolic (Before) names i d) (valuation : scope.Env Y)
    (value : (Y.carrier i).At d) :
    DemandTerm.Eval (OperationReindex.records (Joined).signature
      (Sum.inl : earlier.Root → earlier.Root ⊕ New) joinedRows) valuation (term.code.lower C) value ↔
    DemandTerm.Eval joinedRows valuation ((widen fresh term).code.lower C) value := by
  let root : earlier.Root → earlier.Root ⊕ New := Sum.inl
  have checks := OperationReindex.eval_iff (Joined).signature root joinedRows (env := valuation) (term.code.lower C) value
  have lowers := OperationReindex.lower_code (C := C) (Joined).signature root term.code
  exact checks.trans ((congrArg (fun code => DemandTerm.Eval joinedRows valuation code value) lowers).to_iff).symm


section Licenses

open AdaptiveGuards (GuardedSubstitution Writer)

variable {arity : Arity J} (context : Signature.Context (Joined).signature arity)
  (domains : Signature.Domains (Joined).signature)
  (actualNames : Names VarLabel arity.scope.Variable)
  {registry : HeadResolution.Registry (Before).interleaved}
  (heads : HeadNames (Before) registry) {head labels}
  (selected : Resolved registry head labels)
  (children : ∀ slot : Slot selected.val, Symbolic (Before) actualNames
    (((Before).signature.head selected.val).inputs.scope.sort slot)
    (((Before).signature.head selected.val).inputs.scope.cube slot))

set_option hygiene false in
local notation "Inherited" => Table.oldTyped earlier.table new sorts (Before) fresh selected.val

/-- Licensing the retagged nested root amounts to the original
    inherited guard tests after substituting the actual widened
    symbolic operands. -/
theorem widen_call_licensed_iff :
    ((widen fresh (Symbolic.call heads selected children)).code.Licensed domains C (Writer context)) ↔
      ∃ supplied : GuardedSubstitution (C := C) domains (domains.context Inherited) context,
        supplied.values = fun slot => (widen fresh (children slot)).code :=
  GuardedSubstitution.licensed_call_iff (domains := domains) (after := context) (op := Inherited) (fun slot => (widen fresh (children slot)).code)

end Licenses

end BeforeAdmission

section ActualSlots

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

variable {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable)
  {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)

set_option hygiene false in
local notation "Actual" => OriginalCall (external := external) (full := full) (supplier := supplier)
  (state := state) (output := output) printing operands

variable (actual : Actual) (locals : List (Option (Local (Before) names)))

set_option hygiene false in
local notation "Heads" => HeadNames.numeric (Before) printing.oldRoot printing.token

/-- This method fragment uses only the existing structural compiler. -/
def structural : Extension (Before) names Registry := fun _ _ {_ _} _ => False

abbrev CheckedOperand (slot : Slot actual.selected.val) :=
  Checked (Before) names Registry Heads (structural printing names) locals (operands actual.selected slot)
      (((Before).signature.head actual.selected.val).inputs.scope.sort slot)
      (((Before).signature.head actual.selected.val).inputs.scope.cube slot)

abbrev CheckedOperands := ∀ slot : Slot actual.selected.val, CheckedOperand printing names operands actual locals slot

def readOperand (slot : Slot actual.selected.val) :
    Option (CheckedOperand printing names operands actual locals slot) :=
  compile (Before) names Registry Heads (structural printing names)
    locals (operands actual.selected slot) _ _

/-- No finite bound on retained arity is introduced by the compiler. -/
def readOperands : Option (CheckedOperands printing names operands actual locals) := by
  classical
  exact if available : ∀ slot, (readOperand printing names operands actual locals slot).isSome then
    some (fun slot => (readOperand printing names operands actual locals slot).get (available slot))
  else none

theorem readOperands_iff :
    (readOperands printing names operands actual locals).isSome ↔
      ∀ slot : Slot actual.selected.val, Nonempty (CheckedOperand printing names operands actual locals slot) := by
  classical
  have support (slot : Slot actual.selected.val) :=
    compile_iff (Before) names Registry Heads (structural printing names) locals (operands actual.selected slot)
      (((Before).signature.head actual.selected.val).inputs.scope.sort slot)
      (((Before).signature.head actual.selected.val).inputs.scope.cube slot)
  unfold readOperands
  split <;> rename_i found
  · exact ⟨fun _ slot => (support slot).mp (found slot), fun _ => rfl⟩
  · constructor
    · intro missing
      cases missing
    · intro wanted
      exact (found (fun slot => (support slot).mpr (wanted slot))).elim

variable (checked : CheckedOperands printing names operands actual locals)

def wholeCall :
    Symbolic (Before) names ((Before).signature.head actual.selected.val).sort
      ((Before).signature.head actual.selected.val).cube :=
  Symbolic.call Heads actual.selected (fun slot => (checked slot).body)

theorem wholeCall_derives :
    SignatureIntrinsicBoundaries.Compiles (Before) names Registry Heads (structural printing names) locals
      (.call head labels operands) (wholeCall printing names operands actual locals checked) :=
  .call actual.selected actual.resolved (fun slot => (checked slot).body) (fun slot => (checked slot).derives)

variable (valuation : scope.Env Y)

set_option hygiene false in
local notation "NativeRead" => SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output state.context state.locals

/-- A compiled child is observed at the exact input of the original
    supplier certificate. The proof never reselects a row for it. -/
theorem selected_operand_evaluates
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier valuation (structural printing names))
    (related : Related (Before) names environment state.context valuation locals state.locals)
    (slot : Slot actual.selected.val) :
    DemandTerm.Eval rows valuation ((checked slot).body.code.lower C)
      (rows.input (actual.certificate.row full).val slot) := by
  obtain ⟨selected, found, exactInput⟩ := actual.certificate.typed slot
  obtain ⟨value, native, erase⟩ := Option.bind_eq_some_iff.mp found
  change NativeRead (operands actual.selected slot) = some value at native
  change value.eraseCore = some selected at erase
  obtain ⟨cube, evaluated, foundCore, foundErase, observed⟩ :=
    (checked slot).derives.interpretsWithOutput laws related native
  have same := Option.some.inj (foundErase.symm.trans erase)
  subst foundCore
  let reader := environment.host state.context
  have one := (reader.read_exact _ _).mpr observed
  have two := (reader.read_exact _ _).mpr exactInput
  have equal := Option.some.inj (one.symm.trans two)
  exact (equal.trans ((actual.certificate.row full).property slot).symm) ▸ evaluated

/-- The entire recursively lowered method computes at the same old
    row chosen by the original native supplier. -/
theorem selected_call_evaluates
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier valuation (structural printing names))
    (related : Related (Before) names environment state.context valuation locals state.locals) :
    DemandTerm.Eval rows valuation ((wholeCall printing names operands actual locals checked).code.lower C)
      (rows.output (actual.certificate.row full).val) :=
  .call (records := rows) (env := valuation) (op := actual.selected.val)
    (fun slot => (checked slot).body.code.lower C) (actual.certificate.row full).val
    (selected_operand_evaluates printing names operands actual locals checked valuation laws related)

end ActualSlots
end
end NatCubical.Glue.Sections.SignatureNestedInheritedOperands
