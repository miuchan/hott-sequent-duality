import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerRoot
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeActualProducerWitness
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeInheritedOperand

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader evaluate evaluateRecovered readCode readMember readCode_variable readMember_variable
    evaluateRecovered_variable_congr CodeProductReader)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Readback MemberBetas MemberJs CodeRules evaluateWith evaluate_reflexive_with reflexive)

noncomputable section

variable (method : Reading host outerErase (.variable 0))

/-- The original displayed scope contains the actual unit point, method,
    inherited operand data, and the universe-valued producer cursor. -/
def baseReader : Reader host outerErase where
  environment :=
    ⟨fun
      | 1 => some outerDomain
      | 3 => some baseOperandCode
      | _ => none, fun _ => none⟩
  members
    | .variable 0 => some method
    | .variable 2 => some outerPointReading
    | .variable 4 => some baseOperandMethod
    | _ => none
  roots
    | 5 => some (.code (baseProducerStage chosenProducerWitness))
    | _ => none
  paths := fun _ => none

abbrev bodyReader := operandBodyReader (baseReader method)

theorem body_reader_producer_no_code :
    (bodyReader method).codes (.variable 7) = none := rfl

theorem body_reader_producer_no_member :
    (bodyReader method).members (.variable 7) = none := rfl

theorem body_reader_producer (depth : Nat) :
    evaluate depth (bodyReader method) (.variable 7) = some (.stage (.code (bodyProducerStage chosenProducerWitness))) :=
  body_producer_stage_reads chosenProducerWitness (baseReader method) depth
    rfl (body_reader_producer_no_code method) (body_reader_producer_no_member method)

theorem body_reader_producer_recovered (depth : Nat) :
    evaluateRecovered depth (bodyReader method) (.variable 7) = some (.stage (.code (bodyProducerStage chosenProducerWitness))) :=
  body_producer_stage_reads_recovered chosenProducerWitness (baseReader method) depth
    rfl (body_reader_producer_no_code method) (body_reader_producer_no_member method)

theorem body_reader_operand_code :
    (bodyReader method).environment.locals 5 = some bodyOperandGeometry.operandStart :=
  actual_body_operand_local (baseReader method) rfl

theorem body_reader_operand_method :
    (bodyReader method).members (.variable 6) = some bodyOperandMethod :=
  actual_body_operand_method (baseReader method) rfl

theorem body_reader_operand_method_no_code :
    (bodyReader method).codes (.variable 6) = none :=
  actual_body_operand_method_no_code (baseReader method)

theorem body_reader_operand (depth : Nat) :
    readMember (depth+1+1) (bodyReader method) operandSource = some bodyOperandReading :=
  bodyOperandGeometry.operand_scoped_reads_of_slots (bodyReader method) (body_reader_operand_code method)
    (body_reader_operand_method method) (body_reader_operand_method_no_code method) body_operand_method_selected depth

theorem body_reader_operand_recovered (depth : Nat) :
    evaluateRecovered (depth+1+1) (bodyReader method) operandSource = some (.member bodyOperandReading) :=
  bodyOperandGeometry.operand_recovered_reads_of_slots (bodyReader method) (body_reader_operand_code method)
    (body_reader_operand_method method) (body_reader_operand_method_no_code method) body_operand_method_selected depth

abbrev bodyReaderOperandProduct :=
  bodyOperandGeometry.computedProductWithMethod (bodyReader method) bodyOperandMethod body_operand_method_selected

theorem body_reader_operand_product_recovered (depth : Nat) (reveal : CodeProductReader host) :
    (bodyReader method).readComputedThrough (fun opened written => evaluateRecovered depth opened written) reveal
      operandSource bodyOperandReading = some (bodyReaderOperandProduct method) :=
  bodyOperandGeometry.operand_recovered_product_reads_of_slots (bodyReader method) (body_reader_operand_code method)
    (body_reader_operand_method method) (body_reader_operand_method_no_code method) body_operand_method_selected depth reveal

theorem base_reader_unit (depth : Nat) :
    readCode depth (baseReader method) (.variable 1) = some outerDomain :=
  readCode_variable (baseReader method) depth 1 rfl

theorem base_reader_point (depth : Nat) :
    readMember depth (baseReader method) (.variable 2) = some outerPointReading :=
  readMember_variable (baseReader method) depth 2 rfl rfl

theorem base_reader_method (depth : Nat) :
    readMember depth (baseReader method) (.variable 0) = some method :=
  readMember_variable (baseReader method) depth 0 rfl rfl

theorem base_reader_unit_recovered (depth : Nat) :
    (evaluateRecovered depth (baseReader method) (.variable 1)).bind Readback.asCode = some outerDomain := by
  rw [evaluateRecovered_variable_congr (baseReader method) depth 0 1]
  rfl

theorem base_reader_point_recovered (depth : Nat) :
    (evaluateRecovered depth (baseReader method) (.variable 2)).bind Readback.asMember = some outerPointReading := by
  rw [evaluateRecovered_variable_congr (baseReader method) depth 0 2]
  rfl

theorem base_reader_method_recovered (depth : Nat) :
    (evaluateRecovered depth (baseReader method) (.variable 0)).bind Readback.asMember = some method := by
  rw [evaluateRecovered_variable_congr (baseReader method) depth 0 0]
  rfl

abbrev outerReflexivityReading := reflexive outerDomain outerPoint

private theorem reflexivity_with (betas : MemberBetas host outerErase) (calls : MemberJs host outerErase)
    (rules : CodeRules host outerErase) :
    evaluateWith (baseReader method).roots (baseReader method).codes (baseReader method).members
      betas (.memberRefl (.variable 1) (.variable 2)) calls rules = some (.member outerReflexivityReading) :=
  evaluate_reflexive_with _ _ _ betas calls rules (domain := outerDomain)
    (member := outerPointReading) (selected := outerPoint) rfl rfl outer_point_lifts

theorem base_reader_reflexivity (depth : Nat) :
    readMember depth (baseReader method) (.memberRefl (.variable 1) (.variable 2)) = some outerReflexivityReading := by
  cases depth <;>
    exact congrArg (fun result => result.bind Readback.asMember) (reflexivity_with method _ _ _)

theorem base_reader_reflexivity_recovered (depth : Nat) :
    (evaluateRecovered depth (baseReader method) (.memberRefl (.variable 1) (.variable 2))).bind Readback.asMember =
      some outerReflexivityReading := by
  cases depth <;>
    exact congrArg (fun result => result.bind Readback.asMember) (reflexivity_with method _ _ _)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
