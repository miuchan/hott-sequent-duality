import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeActualProducerWitness
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerChange
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerRoot
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureSurface (Term)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Stage)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedScopedEvaluation
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open ProducerChange

noncomputable section

def actualProducedCode :=
  changedProducedCode chosenProducerWitness bodyOperandReading body_chosen_producer_predicate

theorem actual_produced_code_native : actualProducedCode.code = computedCodomain chosenMethod :=
  changed_produced_code_native chosenProducerWitness bodyOperandReading body_chosen_producer_predicate

private theorem external_read : host.external.type outerShownScope.base 7 = some outerExternal := rfl

/-- The literal outer Π retains the actual computed codomain. -/
def actualCompiledMotive := compile (scope := outerShownScope) (domain := outerExternal) outerShownErase external_read actualProducedCode

section Reader

variable (reader : Reader host outerErase)
  (located : reader.environment.locals 3 = some baseOperandCode)
  (method : reader.members (.variable 4) = some baseOperandMethod)
  (root : reader.roots 5 = some (.code (baseProducerStage chosenProducerWitness)))
  (noCode : (producerBodyReader reader).codes (.variable 7) = none)
  (noMember : (producerBodyReader reader).members (.variable 7) = none)

abbrev actualOperandProduct :=
  bodyOperandGeometry.computedProductWithMethod (producerBodyReader reader) bodyOperandMethod body_operand_method_selected

include located method in
theorem actual_operand_recovered (depth : Nat) :
    (evaluateRecovered (depth+1+1) (producerBodyReader reader) operandSource).bind Readback.asMember =
      some bodyOperandReading := by
  have accepted := bodyOperandGeometry.operand_recovered_reads_of_slots (producerBodyReader reader)
    (actual_body_operand_local reader located) (actual_body_operand_method reader method)
    (actual_body_operand_method_no_code reader) body_operand_method_selected depth
  exact congrArg (fun result => result.bind Readback.asMember) accepted

include located method root noCode noMember in
theorem actual_producer_recovered (depth : Nat) :
    (evaluateRecovered (depth+1+1) (producerBodyReader reader) codeSource).bind Readback.asCode =
      some actualProducedCode := by
  have stepped := congrArg (Option.map Stage.code)
    (changed_producer_positive_reads chosenProducerWitness bodyOperandReading body_chosen_producer_predicate)
  exact readRecoveredCode_positiveApply (producerBodyReader reader) (depth+1+1)
    (body_producer_stage_reads_recovered chosenProducerWitness reader (depth+1+1) root noCode noMember)
    (actual_operand_recovered reader located method depth) stepped rfl

include located method root noCode noMember in
theorem actual_producer_scoped (depth : Nat) :
    readCode (depth+1+1) (producerBodyReader reader) codeSource = some actualProducedCode := by
  have stepped := congrArg (Option.map Stage.code)
    (changed_producer_positive_reads chosenProducerWitness bodyOperandReading body_chosen_producer_predicate)
  have operand := bodyOperandGeometry.operand_scoped_reads_of_slots (producerBodyReader reader)
    (actual_body_operand_local reader located) (actual_body_operand_method reader method)
    (actual_body_operand_method_no_code reader) body_operand_method_selected depth
  exact readCode_positiveApply (producerBodyReader reader) (depth+1+1)
    (body_producer_stage_reads chosenProducerWitness reader (depth+1+1) root noCode noMember) operand stepped rfl

include located method root noCode noMember in
theorem actual_motive_scoped (depth : Nat) :
    readCode (depth+1+1+1) (reader.openMember outerDomain outerPoint)
      (.infinitaryProduct 7 codeSource) = some actualCompiledMotive :=
  readCode_infinitaryProduct_succ (reader.openMember outerDomain outerPoint) (depth+1+1)
    external_read (actual_producer_scoped reader located method root noCode noMember depth)

include located method root noCode noMember in
theorem actual_motive_recovered (depth : Nat) :
    evaluateRecovered (depth+1+1+1) (reader.openMember outerDomain outerPoint)
      (.infinitaryProduct 7 codeSource) = some (.code actualCompiledMotive) :=
  evaluateRecovered_infinitaryProduct_succ (reader.openMember outerDomain outerPoint) (depth+1+1)
    external_read (actual_producer_recovered reader located method root noCode noMember depth)

private theorem actual_produced_native_product :
    actualProducedCode.code.name =
      (actualOperandProduct reader).residual.native.thenMap (actualOperandProduct reader).origin.code.code.name :=
  (congrArg Term.name actual_produced_code_native).trans ((codomain_name chosenMethod).trans
    ((operand_code chosenMethod producerAtBase).symm.trans (actualOperandProduct reader).residual.code_exact))

private theorem actual_produced_displayed_product :
    promoteWitness actualProducedCode.witness =
      (actualOperandProduct reader).residual.shown.thenMap (promoteWitness (actualOperandProduct reader).origin.code.witness) :=
  (changed_producer_output_predicate chosenProducerWitness bodyOperandReading body_chosen_producer_predicate).trans
    (actualOperandProduct reader).residual.predicate_exact

def actualRevealedProduct : CodeProduct actualProducedCode :=
  ⟨(actualOperandProduct reader).origin, (actualOperandProduct reader).reader,
    (actualOperandProduct reader).residual.native, (actualOperandProduct reader).residual.shown,
    (actualOperandProduct reader).residual.commutes, actual_produced_native_product reader,
    actual_produced_displayed_product reader⟩

include located method in
/-- The actual opened reader finds the historical product through the
    genuine positive operand and checks both the code and its predicate. -/
theorem actual_producer_reveals_product (depth budget : Nat) :
    revealProductCode (fun scope source => evaluateRecovered (depth+1+1) scope source) (budget+1)
      (producerBodyReader reader) codeSource actualProducedCode = some (actualRevealedProduct reader) := by
  let read : ScopeReader host := fun scope source => evaluateRecovered (depth+1+1) scope source
  have found := bodyOperandGeometry.operand_recovered_product_reads_of_slots (producerBodyReader reader)
    (actual_body_operand_local reader located) (actual_body_operand_method reader method)
    (actual_body_operand_method_no_code reader) body_operand_method_selected (depth+1+1)
    (revealProductCode read budget)
  have revealed := (actualOperandProduct reader).asCodeProduct_replays actualProducedCode
    (actual_produced_native_product reader) (actual_produced_displayed_product reader)
  exact revealProductCode_positive_replays (producerBodyReader reader) read budget actualProducedCode
    (actual_operand_recovered reader located method depth) found revealed

end Reader
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
