import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerReplay
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Stage Roots)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedScopedEvaluation
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

variable (outerMethod : Value base)

def producerRoots : Roots host (operandErase outerMethod)
  | 7 => some (.code (producerStage outerMethod))
  | _ => none

abbrev producerReader := operandReader outerMethod (producerRoots outerMethod)

theorem producer_scoped_reads (depth : Nat) :
    readCode (depth+1+1) (producerReader outerMethod) codeSource = some (producedCode outerMethod) := by
  let reader := producerReader outerMethod
  have advanced := congrArg (Option.map Stage.code) (producer_positive_reads outerMethod)
  exact readCode_positiveApply reader (depth+1+1)
    (evaluate_variable_stage reader (depth+1+1) 7 rfl rfl rfl)
    (operand_scoped_reads outerMethod (producerRoots outerMethod) depth) advanced rfl

theorem producer_recovered_reads (depth : Nat) :
    (evaluateRecovered (depth+1+1) (producerReader outerMethod) codeSource).bind Readback.asCode =
      some (producedCode outerMethod) := by
  let reader := producerReader outerMethod
  have advanced := congrArg (Option.map Stage.code) (producer_positive_reads outerMethod)
  have operand : (evaluateRecovered (depth+1+1) reader operandSource).bind Readback.asMember =
      some (operandReading outerMethod) := by
    rw [operand_recovered_reads outerMethod (producerRoots outerMethod) depth]
    rfl
  exact readRecoveredCode_positiveApply reader (depth+1+1)
    (evaluateRecovered_variable_stage reader (depth+1+1) 7 rfl rfl rfl) operand advanced rfl

private abbrev selectedProduct := operandComputedProduct outerMethod (producerRoots outerMethod)

private theorem produced_native_product :
    (producedCode outerMethod).code.name =
      (selectedProduct outerMethod).residual.native.thenMap (selectedProduct outerMethod).origin.code.code.name :=
  (congrArg Term.name (produced_code_native outerMethod)).trans ((codomain_name outerMethod).trans
    ((operand_code outerMethod producerAtBase).symm.trans (operandResidual outerMethod).code_exact))

def revealedProducer : CodeProduct (producedCode outerMethod) :=
  ⟨(selectedProduct outerMethod).origin, (selectedProduct outerMethod).reader,
    (selectedProduct outerMethod).residual.native, (selectedProduct outerMethod).residual.shown,
    (selectedProduct outerMethod).residual.commutes, produced_native_product outerMethod,
    (producer_output_predicate outerMethod).trans (operandResidual outerMethod).predicate_exact⟩

/-- The checked nonliteral code recovers the original product of its positive
    operand, including its chosen displayed witness. -/
theorem producer_reveals_product (depth budget : Nat) :
    revealProductCode (fun reader source => evaluateRecovered (depth+1+1) reader source) (budget+1)
      (producerReader outerMethod) codeSource (producedCode outerMethod) = some (revealedProducer outerMethod) := by
  let read : ScopeReader host := fun reader source => evaluateRecovered (depth+1+1) reader source
  have selected : (read (producerReader outerMethod) operandSource).bind Readback.asMember =
      some (operandReading outerMethod) := by
    unfold read
    rw [operand_recovered_reads outerMethod (producerRoots outerMethod) depth]
    rfl
  have revealed := (selectedProduct outerMethod).asCodeProduct_replays (producedCode outerMethod)
    (produced_native_product outerMethod)
    ((producer_output_predicate outerMethod).trans (operandResidual outerMethod).predicate_exact)
  exact revealProductCode_positive_replays (producerReader outerMethod) read budget
    (producedCode outerMethod) selected
    (operand_recovered_product_reads outerMethod (producerRoots outerMethod) (depth+1+1)
      (revealProductCode read budget)) revealed

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
