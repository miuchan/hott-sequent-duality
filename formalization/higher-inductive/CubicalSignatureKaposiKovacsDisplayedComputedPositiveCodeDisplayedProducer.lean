import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerWitnessGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedMixedSpine (Plan Cursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedVaryingJ (promote promoteWitness)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (selectedPredicate)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

variable (outerMethod : Value base)

private theorem operand_ordinary : (operandReading outerMethod).ordinaryCode = operandMethodCode :=
  operand_code outerMethod producerAtBase

def producerWitness : CodeWitness operandMethodCode :=
  let chosen := (operandResidual outerMethod).witness
  ⟨chosen.context, chosen.code, chosen.predicate, chosen.over.trans (operand_ordinary outerMethod)⟩

theorem producer_witness_promoted : promoteWitness (producerWitness outerMethod) = selectedPredicate (operandReading outerMethod) :=
  (operandResidual outerMethod).witness_exact

def producerPlan : Plan producerShape producerValue :=
  WitnessGeometry.producerPlan (producerWitness outerMethod)

abbrev producerData := WitnessGeometry.producerData (producerWitness outerMethod)

abbrev producerResultCode := WitnessGeometry.producerResultCode (producerWitness outerMethod)

def producerParameter : Map (producerData outerMethod).argument.total bodyScope.total :=
  WitnessGeometry.producerParameter (producerWitness outerMethod)

def producerResultWitness : CodeWitness
    ((producerData outerMethod).resultAtArgument.thenMap (producerResultCode outerMethod)) :=
  WitnessGeometry.producerResultWitness (producerWitness outerMethod)

private abbrev resultAtArgument := (producerData outerMethod).resultAtArgument
private abbrev resultFamily := (predicatesFor (producerResultCode outerMethod)).family

def producerRebasedResult : Map (producerData outerMethod).argument.total (resultFamily outerMethod).total :=
  WitnessGeometry.producerRebasedResult (producerWitness outerMethod)

theorem producer_rebased_promoted :
    (producerRebasedResult outerMethod).thenMap (promote (producerResultCode outerMethod)).value =
      (producerParameter outerMethod).thenMap (promoteWitness (producerWitness outerMethod)) :=
  WitnessGeometry.producer_rebased_promoted (producerWitness outerMethod)

def producerDisplayedResult :
    Map (producerData outerMethod).argument.total (producerData outerMethod).evaluated.total :=
  WitnessGeometry.producerDisplayedResult (producerWitness outerMethod)

theorem producer_displayed_result_at :
    (producerDisplayedResult outerMethod).thenMap (producerData outerMethod).evaluated.projection =
      Map.identityMap _ :=
  WitnessGeometry.producer_displayed_result_at (producerWitness outerMethod)

theorem producer_displayed_result_projects :
    (producerDisplayedResult outerMethod).thenMap
      ((resultFamily outerMethod).reindexFamilyMap (resultAtArgument outerMethod)).value =
        producerRebasedResult outerMethod :=
  WitnessGeometry.producer_displayed_result_projects (producerWitness outerMethod)

def producerDisplayedFunction : (producerData outerMethod).FunctionSection (Map.identityMap bodyScope.total) :=
  WitnessGeometry.producerDisplayedFunction (producerWitness outerMethod)

def producerCursor : Cursor (producerPlan outerMethod) (operandErase outerMethod) (.variable 7) :=
  WitnessGeometry.producerCursor (producerWitness outerMethod) outerMethod

def producerStage : CodeStage host (operandErase outerMethod) (.variable 7) :=
  WitnessGeometry.producerStage (producerWitness outerMethod) outerMethod

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
