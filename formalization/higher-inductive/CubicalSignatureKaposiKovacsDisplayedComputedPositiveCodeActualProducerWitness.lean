import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeInheritedOperand

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness universalPredicates universalBody)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (selectedPredicate abstractWitness codeJ_productResidual)
open SignatureKaposiKovacsDisplayedCodePathField (promote_abstractUniversal)

noncomputable section

abbrev bodyOperandCall := bodyOperandGeometry.callWithMethod bodyOperandMethod body_operand_method_selected
abbrev bodyOperandReading := bodyOperandCall.reading

/-- The original checked product and its exact native and displayed substitutions. -/
abbrev actualOperandResidual :=
  codeJ_productResidual bodyOperandGeometry.operandStart bodyOperandMethod bodyOperandGeometry.operand_external_read
    bodyOperandGeometry.operandShownLeaf (bodyOperandGeometry.checkedWithMethod bodyOperandMethod body_operand_method_selected)
    bodyOperandGeometry.operandStart bodyOperandGeometry.operandDisplayPath bodyOperandCall

private theorem body_operand_predicate_type :
    (selectedPredicate bodyOperandReading).thenMap (universalPredicates.{0}).family.projection =
      bodyShownErase.thenMap domainCode.name :=
  (congrArg (fun map => map.thenMap (universalPredicates.{0}).family.projection) actualOperandResidual.witness_exact.symm).trans
    (actualOperandResidual.witness.over.trans (congrArg bodyShownErase.thenMap (operand_code chosenMethod producerAtBase)))

abbrev chosenProducerPredicate : Map bodyScope.total (universalPredicates.{0}).family.total :=
  bodyShownLift.thenMap (selectedPredicate bodyOperandReading)

private theorem pull_names {X Y V : Context.{0}} (erase : Map X Y) (lift : Map Y X)
    (value : Map X V) (projection : Map V russellUniverse.{0}) (code : Map Y russellUniverse.{0})
    (typed : value.thenMap projection = erase.thenMap code) (inverse : lift.thenMap erase = Map.identityMap Y) :
    (lift.thenMap value).thenMap projection = code := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (lift.apply point)) typed).trans
    (congrArg code.apply (congrArg (fun map => map.apply point) inverse))

theorem chosen_producer_predicate_type :
    chosenProducerPredicate.thenMap (universalPredicates.{0}).family.projection = domainCode.name :=
  pull_names bodyShownErase bodyShownLift (selectedPredicate bodyOperandReading)
    (universalPredicates.{0}).family.projection domainCode.name body_operand_predicate_type body_shown_lift_left

/-- Choose the original producer witness by pulling back the actual
    operand's normalized predicate along the inverse displayed opening. -/
def chosenProducerWitness : CodeWitness domainCode.name :=
  abstractWitness _ (universalBody _ chosenProducerPredicate chosen_producer_predicate_type)

theorem chosen_producer_witness_promoted :
    promoteWitness chosenProducerWitness = chosenProducerPredicate :=
  promote_abstractUniversal domainCode.name chosenProducerPredicate chosen_producer_predicate_type

private theorem pull_value {X Y V : Context.{0}} (erase : Map X Y) (lift : Map Y X)
    (expected : Map X V) (actual : Map Y V)
    (pulls : actual = lift.thenMap expected) (inverse : erase.thenMap lift = Map.identityMap X) :
    erase.thenMap actual = expected := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (erase.apply point)) pulls).trans
    (congrArg expected.apply (congrArg (fun map => map.apply point) inverse))

theorem body_chosen_producer_predicate :
    bodyShownErase.thenMap (promoteWitness chosenProducerWitness) = selectedPredicate bodyOperandReading :=
  pull_value bodyShownErase bodyShownLift (selectedPredicate bodyOperandReading) (promoteWitness chosenProducerWitness)
    chosen_producer_witness_promoted body_shown_lift_right

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
