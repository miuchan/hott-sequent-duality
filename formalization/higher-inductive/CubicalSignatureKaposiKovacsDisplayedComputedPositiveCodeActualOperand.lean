import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOperand

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.OperandDisplayContext

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base naturals)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (Checked readJ read_j_replays)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square readReflexivePath read_reflexive_path_replays)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (codeJ_productResidual)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader evaluateRecovered evaluateRecovered_variable_congr evaluateRecovered_infinitaryProduct_succ evaluateRecovered_codeJ_succ
    CodeProductReader ComputedProduct readMember readCode_variable readMember_variable
    readCode_infinitaryProduct_succ readMember_codeJ_succ)

noncomputable section

section SelectedCode

variable {outerMethod : Value base} {P : Context.{0}} {over : Map P (actualBody outerMethod).total}
  (code : CheckedCode host over (.variable 5))
  (flat : ∀ {Q : Context.{0}} (parameter : Map Q P) (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection = parameter.thenMap (over.thenMap code.code.name)),
      code.witness.apply parameter value fits = (naturals Q).classify)

/-- Use the exact inherited code and its actual witness. Uniqueness of
native synthesis fixes the code in the genuine operand source. -/
def ofSelected : OperandDisplayContext outerMethod where
  context := P
  erase := over
  inherited :=
    (congrArg (fun term : Term (actualBody outerMethod).total russellUniverse.{0} => over.thenMap term.name)
      (Option.some.inj (code.checked.symm.trans (inherited_A_reads outerMethod producerAtBase)))) ▸ code.witness
  flat := by
    cases code with
    | mk term checked witness =>
      have same := Option.some.inj (checked.symm.trans (inherited_A_reads outerMethod producerAtBase))
      subst term
      exact fun {_} parameter value fits => flat parameter value fits

theorem ofSelected_start : (ofSelected code flat).operandStart = code := by
  cases code with
  | mk term checked witness =>
    have same := Option.some.inj (checked.symm.trans (inherited_A_reads outerMethod producerAtBase))
    subst term
    unfold ofSelected
    rfl

end SelectedCode

variable {outerMethod : Value base} (geometry : OperandDisplayContext outerMethod)
  (reader : Reader host geometry.erase)

section Method

variable (method : Reading host geometry.erase (.variable 6))
  (selected : method.displayedCode = geometry.operandDisplayedMethod.displayedCode)

/-- A real earlier method may be read through a different display chart.
Its displayed code is compared at the actual selected reading. -/
def checkedWithMethod : Checked geometry.operandStart geometry.operandShownMotive method :=
  ⟨(geometry.operandDisplayCheck).native, selected.trans geometry.operand_displayed_method_predicate⟩

def callWithMethod : Checked.JCall (geometry.checkedWithMethod method selected) geometry.operandStart geometry.operandDisplayPath :=
  ⟨(operandJ outerMethod producerAtBase).result, (operandJ outerMethod producerAtBase).kernelAt⟩

theorem call_with_method_reads :
    (geometry.checkedWithMethod method selected).readJCall geometry.operandStart geometry.operandDisplayPath =
      some (geometry.callWithMethod method selected) := by
  unfold Checked.readJCall
  erw [Option.attach_eq_some _ ⟨(operandJ outerMethod producerAtBase).result, (operandJ outerMethod producerAtBase).kernelAt⟩]
  rfl

theorem display_with_method_reads :
    readJ geometry.operandStart geometry.operandShownMotive method geometry.operandStart geometry.operandDisplayPath =
      some (geometry.callWithMethod method selected).reading := by
  rw [read_j_replays _ _ _ _ _ (geometry.checkedWithMethod method selected)]
  unfold Checked.readJ
  rw [geometry.call_with_method_reads]
  rfl

def computedProductWithMethod : ComputedProduct (geometry.callWithMethod method selected).reading :=
  ⟨geometry.operandProductOrigin, reader.openCode geometry.operandStart, (geometry.callWithMethod method selected).reading, rfl,
    codeJ_productResidual geometry.operandStart method geometry.operand_external_read geometry.operandShownLeaf
      (geometry.checkedWithMethod method selected) geometry.operandStart geometry.operandDisplayPath
      (geometry.callWithMethod method selected)⟩

end Method

private theorem recoveredCodeVariable {slot : Nat} {code : CheckedCode host geometry.erase (.variable slot)}
    (found : reader.codes (.variable slot) = some code) (depth : Nat) :
    (evaluateRecovered depth reader (.variable slot)).bind Readback.asCode = some code := by
  rw [evaluateRecovered_variable_congr reader depth 0 slot]
  change (((((reader.codes (.variable slot)).map Readback.code).orElse
    fun _ => (reader.members (.variable slot)).map Readback.member).orElse fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asCode = _
  rw [found]
  rfl

private theorem recoveredMemberVariable {slot : Nat} {member : Reading host geometry.erase (.variable slot)}
    (noCode : reader.codes (.variable slot) = none) (found : reader.members (.variable slot) = some member)
    (depth : Nat) :
    (evaluateRecovered depth reader (.variable slot)).bind Readback.asMember = some member := by
  rw [evaluateRecovered_variable_congr reader depth 0 slot]
  change (((((reader.codes (.variable slot)).map Readback.code).orElse
    fun _ => (reader.members (.variable slot)).map Readback.member).orElse fun _ =>
      (reader.roots slot).map Readback.stage)).bind Readback.asMember = _
  rw [noCode, Option.map_none, Option.orElse_none, found]
  rfl

section Selected

variable (starting : reader.environment.locals 5 = some geometry.operandStart)

abbrev openedOperand := reader.openCode geometry.operandStart
abbrev openedOperandBody := (geometry.openedOperand reader).openExternal operandExternal

include starting in
private theorem opened_inherited_selected :
    (geometry.openedOperand reader).environment.locals 7 = some geometry.operandShownInherited := by
  have moved := reader.environment.locals.weaken_lookup (ScopeWeakening.motive (actualBody outerMethod) operandBinder)
    (motiveParameter geometry.operandStart) (opening_square geometry.operandStart) 5
  rw [starting] at moved
  exact moved

include starting in
private theorem opened_leaf_selected :
    (geometry.openedOperandBody reader).codes (.variable 7) = some geometry.operandShownLeaf := by
  have moved := (geometry.openedOperand reader).environment.locals.weaken_lookup
    (ScopeWeakening.external geometry.operandShownScope operandExternal)
    geometry.operandShownArguments.family.projection geometry.operand_leaf_square 7
  rw [geometry.opened_inherited_selected reader starting] at moved
  have selected : (geometry.openedOperandBody reader).environment.locals 7 = some geometry.operandShownLeaf := moved
  simp only [Reader.codes, selected, Option.orElse_some]

include starting in
private theorem recovered_start (depth : Nat) :
    (evaluateRecovered depth reader (.variable 5)).bind Readback.asCode = some geometry.operandStart :=
  recoveredCodeVariable geometry reader (by simp only [Reader.codes, starting, Option.orElse_some]) depth

include starting in
private theorem recovered_leaf (depth : Nat) :
    (evaluateRecovered depth (geometry.openedOperandBody reader) (.variable 7)).bind Readback.asCode =
      some geometry.operandShownLeaf := by
  let opened := geometry.openedOperandBody reader
  rw [evaluateRecovered_variable_congr opened depth 0 7]
  change (((((opened.codes (.variable 7)).map Readback.code).orElse
    fun _ => (opened.members (.variable 7)).map Readback.member).orElse fun _ =>
      (opened.roots 7).map Readback.stage)).bind Readback.asCode = _
  rw [geometry.opened_leaf_selected reader starting]
  rfl

variable {method : Reading host geometry.erase (.variable 6)}
  (methodRead : reader.members (.variable 6) = some method) (noCode : reader.codes (.variable 6) = none)
  (selected : method.displayedCode = geometry.operandDisplayedMethod.displayedCode)

include starting methodRead noCode in
/-- The ordinary scoped evaluator likewise uses the actual earlier
method and the motive rechecked in the real external opening. -/
theorem operand_scoped_reads_of_slots (depth : Nat) :
    readMember (depth+1+1) reader operandSource = some (geometry.callWithMethod method selected).reading := by
  have codeRead : reader.codes (.variable 5) = some geometry.operandStart := by
    simp only [Reader.codes, starting, Option.orElse_some]
  have annotation := readCode_variable reader (depth+1+1) 5 codeRead
  have atMethod := readMember_variable reader (depth+1+1) 6 noCode methodRead
  have leafRead := readCode_variable (geometry.openedOperandBody reader) depth 7
    (geometry.opened_leaf_selected reader starting)
  have motiveRead := readCode_infinitaryProduct_succ (geometry.openedOperand reader) depth
    geometry.operand_external_read leafRead
  refine readMember_codeJ_succ reader (depth+1) annotation atMethod annotation motiveRead
    ?_ (geometry.display_with_method_reads method selected)
  have pathRead : readReflexivePath geometry.operandStart geometry.operandStart (.codeRefl (.variable 5)) =
      some geometry.operandDisplayPath := read_reflexive_path_replays (domain := geometry.operandStart) rfl
  rw [pathRead]
  rfl

include starting methodRead noCode in
/-- The actual opened reader can replay this operand while retaining its
own lexical member and the previous displayed method. -/
theorem operand_recovered_reads_of_slots (depth : Nat) :
    evaluateRecovered (depth+1+1) reader operandSource = some (.member (geometry.callWithMethod method selected).reading) := by
  have motiveRead := evaluateRecovered_infinitaryProduct_succ (geometry.openedOperand reader) depth
    geometry.operand_external_read (geometry.recovered_leaf reader starting depth)
  have motiveCode := congrArg (fun result => result.bind Readback.asCode) motiveRead
  refine evaluateRecovered_codeJ_succ reader (depth+1) (geometry.recovered_start reader starting (depth+1+1))
    (recoveredMemberVariable geometry reader noCode methodRead (depth+1+1)) (geometry.recovered_start reader starting (depth+1+1))
    motiveCode ?_ (geometry.display_with_method_reads method selected)
  have pathRead : readReflexivePath geometry.operandStart geometry.operandStart (.codeRefl (.variable 5)) =
      some geometry.operandDisplayPath := read_reflexive_path_replays (domain := geometry.operandStart) rfl
  rw [pathRead]
  rfl

include starting methodRead noCode in
/-- The same actual lookups retain the operand's original product.
The unrelated entries of the enclosing reader remain available. -/
theorem operand_recovered_product_reads_of_slots (depth : Nat) (reveal : CodeProductReader host) :
    reader.readComputedThrough (fun opened written => evaluateRecovered depth opened written) reveal operandSource
      (geometry.callWithMethod method selected).reading = some (geometry.computedProductWithMethod reader method selected) := by
  change reader.readComputedThrough (fun opened written => evaluateRecovered depth opened written) reveal
    (.codeJ (.variable 5) (.infinitaryProduct 8 (.variable 7)) (.variable 6) (.variable 5) (.codeRefl (.variable 5)))
    (geometry.callWithMethod method selected).reading = _
  rw (config := { transparency := .default }) [reader.readComputedThrough_codeJ]
  refine reader.readComputedCodeProduct_replays (fun opened written => evaluateRecovered depth opened written)
    (geometry.recovered_start reader starting depth) (recoveredMemberVariable geometry reader noCode methodRead depth)
    (geometry.recovered_start reader starting depth) ?_ geometry.operand_external_read (geometry.recovered_leaf reader starting depth)
    (geometry.checkedWithMethod method selected) (geometry.callWithMethod method selected) (geometry.call_with_method_reads method selected)
  have pathRead : readReflexivePath geometry.operandStart geometry.operandStart (.codeRefl (.variable 5)) =
      some geometry.operandDisplayPath := read_reflexive_path_replays (domain := geometry.operandStart) rfl
  rw [pathRead]
  rfl

end Selected
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample.OperandDisplayContext
