import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerWitnessGeometry
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerAbstractReplay
import CubicalSignatureKaposiKovacsDisplayedCodeStageReindex

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Cursor)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (CodeStage Source codePositiveSite code_positive_site_read code_positive_site_parameter codePositiveStep liftByCode)
open SignatureKaposiKovacsDisplayedVaryingJ
  (promote promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (selectedPredicate selectedPredicate_evaluates)
open SignatureKaposiKovacsDisplayedPositive (PositiveData)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

namespace ProducerChange

variable {outerMethod : Value base} {R : Context.{0}} {erase : Map R (actualBody outerMethod).total}
  (witness : CodeWitness operandMethodCode) (operand : Reading host erase operandSource)

abbrev changedProducerStage (witness : CodeWitness operandMethodCode) (outerMethod : Value base) (erase : Map R (actualBody outerMethod).total) :
    CodeStage host erase (.variable 7) :=
  (WitnessGeometry.producerStage witness outerMethod).changeDisplay erase rfl

private abbrev fnCursor := (changedProducerStage witness outerMethod erase).cursor

private theorem actual_operand_code : operand.ordinaryCode = operandMethodCode := by
  have accepts := operand.checked.symm.trans (operandReading outerMethod).checked
  have same := congrArg Value.eraseCore (Option.some.inj accepts)
  exact ((Synthesized.member.inj (Option.some.inj (operand.erases.symm.trans
    (same.trans (operandReading outerMethod).erases)))).1).trans (operand_code outerMethod producerAtBase)

private def selectOperand : Source operand domainCode producerChange :=
  ⟨(actual_operand_code operand).trans
    (congrArg (fun map => map.thenMap operandMethodCode) section_body_right).symm⟩

private abbrev site := codePositiveSite (fnCursor witness (outerMethod := outerMethod) (erase := erase)) (selectOperand operand)
private abbrev domain := Domain.ofValue (Shape.positiveArgument producerValue) witness

private abbrev cursorParameter :=
  (fnCursor witness (outerMethod := outerMethod) (erase := erase)).displayed.thenMap
    (WitnessGeometry.producerData witness).displayed.family.projection

private theorem cursor_parameter :
    cursorParameter witness (outerMethod := outerMethod) (erase := erase) = erase :=
  congrArg erase.thenMap (WitnessGeometry.producerDisplayedFunction witness).over

private theorem site_parameter :
    (site witness operand).thenMap (domain witness).parameters = erase :=
  (code_positive_site_parameter _ (selectOperand operand)).trans
    (cursor_parameter witness (outerMethod := outerMethod) (erase := erase))

private theorem site_universal_chain {P D A B : Context.{0}}
    (atSite : Map P D) (ordinary : Map D A) (project : Map A B)
    (argument : Map P A) (output : Map P B)
    (native : atSite.thenMap ordinary = argument) (read : argument.thenMap project = output) :
    atSite.thenMap (ordinary.thenMap project) = output :=
  (congrArg (fun (name : Map P A) => name.thenMap project) native).trans read

private theorem site_universal :
    (site witness operand).thenMap (domain witness).universal = operand.universal := by
  let ordinary := (domain witness).ordinary
  let project := (Russell.decoded.reindexFamilyMap domainCode.name).value
  let argument : Map R decodedDomain.family.total := erase.thenMap (selectOperand operand).argument.name
  have native : (site witness operand).thenMap ordinary = argument :=
    code_positive_site_read (fnCursor witness (outerMethod := outerMethod) (erase := erase)) (selectOperand operand)
  have read : argument.thenMap project = operand.universal := (selectOperand operand).universal_read
  exact site_universal_chain (site witness operand) ordinary project argument operand.universal native read

variable (selected : erase.thenMap (promoteWitness witness) = selectedPredicate operand)

include selected in
private theorem site_display :
    (site witness operand).thenMap (domain witness).codeAt = operand.displayedCode := by
  let args := domain witness
  let atArg := site witness operand
  let parameter := atArg.thenMap args.parameters
  let member := atArg.thenMap args.universal
  let fits := congrArg atArg.thenMap args.universal_over
  have witnessRead : parameter.thenMap (promoteWitness witness) = selectedPredicate operand :=
    (congrArg (fun map => map.thenMap (promoteWitness witness)) (site_parameter witness operand)).trans selected
  exact (args.witness.apply_substitute atArg args.parameters args.universal args.universal_over).symm.trans
    ((evaluateUniversal_promote args.witness parameter member fits).symm.trans
      ((evaluate_universal_agrees witnessRead (site_universal witness operand) _ _).trans
        (selectedPredicate_evaluates operand).symm))

private abbrev chosenArgument := liftByCode (domain witness) (site witness operand) (site_display witness operand selected)

private abbrev outputCursor :=
  codePositiveStep (fnCursor witness (outerMethod := outerMethod) (erase := erase)) (selectOperand operand)
    (chosenArgument witness operand selected)

def changedProducedCode : CheckedCode host erase codeSource := (outputCursor witness operand selected).finish

theorem changed_producer_positive_reads :
    (changedProducerStage witness outerMethod erase).positive operand =
      some (CodeStage.ofCursor (outputCursor witness operand selected)) :=
  CodeStage.positive_byCode_exact (fnCursor witness (outerMethod := outerMethod) (erase := erase)) operand
    (selectOperand operand) (site_display witness operand selected)

theorem changed_produced_code_native : (changedProducedCode witness operand selected).code = computedCodomain outerMethod :=
  Option.some.inj ((changedProducedCode witness operand selected).checked.symm.trans (computed_codomain_reads outerMethod))

private theorem selected_parameter_chain {D E X Y Z : Context.{0}}
    (shown : Map D E) (first : Map E X) (next : Map X Y) (project : Map Y Z)
    (site : Map D X) (value : Map D Y) (target : Map D Z)
    (firstRead : shown.thenMap first = site) (nextRead : site.thenMap next = value)
    (targetRead : value.thenMap project = target) :
    shown.thenMap ((first.thenMap next).thenMap project) = target :=
  (congrArg (fun map => map.thenMap (next.thenMap project)) firstRead).trans
    ((congrArg (fun map => map.thenMap project) nextRead).trans targetRead)

private theorem argument_original_parameter :
    (chosenArgument witness operand selected).name.thenMap (WitnessGeometry.producerParameter witness) = erase := by
  let ordinary := PositiveData.ordinaryValue producer
  have native := code_positive_site_read (fnCursor witness (outerMethod := outerMethod) (erase := erase)) (selectOperand operand)
  have atBase : (selectOperand operand).argument.name.thenMap decodedDomain.family.projection = producerChange :=
    Map.equal_of_apply_eq (selectOperand operand).argument_over
  exact selected_parameter_chain (chosenArgument witness operand selected).name (WitnessGeometry.producerData witness).argument.projection
    ordinary decodedDomain.family.projection (site witness operand) (erase.thenMap (selectOperand operand).argument.name) erase
    (chosenArgument witness operand selected).over native (congrArg erase.thenMap (atBase.trans section_body_right))

private theorem producer_is_abstraction :
    (fnCursor witness (outerMethod := outerMethod) (erase := erase)).displayed =
      ((WitnessGeometry.producerData witness).abstract (atPrefix := cursorParameter witness (outerMethod := outerMethod) (erase := erase))
        (WitnessGeometry.producerDisplayedResult witness) (WitnessGeometry.producer_displayed_result_at witness)).name := by
  let build (parameter : Map R bodyScope.total) :=
    ((WitnessGeometry.producerData witness).abstract (atPrefix := parameter)
      (WitnessGeometry.producerDisplayedResult witness) (WitnessGeometry.producer_displayed_result_at witness)).name
  exact (congrArg build (cursor_parameter witness (outerMethod := outerMethod) (erase := erase))).symm

private theorem displayed_output :
    (outputCursor witness operand selected).displayed = (chosenArgument witness operand selected).name.thenMap (WitnessGeometry.producerRebasedResult witness) := by
  have beta := positive_abstract_output (fnCursor witness (outerMethod := outerMethod) (erase := erase))
    (selectOperand operand) (chosenArgument witness operand selected)
    (WitnessGeometry.producerDisplayedResult witness) (WitnessGeometry.producer_displayed_result_at witness)
    (producer_is_abstraction witness (outerMethod := outerMethod) (erase := erase))
  exact beta.trans
    (congrArg (chosenArgument witness operand selected).name.thenMap (WitnessGeometry.producer_displayed_result_projects witness))

private theorem promoted_output_chain {P Q R S B : Context.{0}}
    (actual : Map P Q) (argument : Map P R) (output : Map R Q) (promote : Map Q S)
    (parameter : Map R B) (saved : Map B S) (atBase : Map P B) (selected : Map P S)
    (computed : actual = argument.thenMap output) (promoted : output.thenMap promote = parameter.thenMap saved)
    (site : argument.thenMap parameter = atBase) (witness : atBase.thenMap saved = selected) :
    actual.thenMap promote = selected :=
  (congrArg (fun map => map.thenMap promote) computed).trans
    ((congrArg argument.thenMap promoted).trans
      ((congrArg (fun map => map.thenMap saved) site).trans witness))

/-- In any actual displayed chart, cutting the genuine universe-valued
    producer preserves the selected predicate of its checked Π operand. -/
theorem changed_producer_output_predicate :
    promoteWitness (changedProducedCode witness operand selected).witness = selectedPredicate operand :=
  promoted_output_chain (outputCursor witness operand selected).displayed (chosenArgument witness operand selected).name
    (WitnessGeometry.producerRebasedResult witness) (promote (WitnessGeometry.producerResultCode witness)).value
    (WitnessGeometry.producerParameter witness) (promoteWitness witness) erase
    (selectedPredicate operand) (displayed_output witness operand selected)
    (WitnessGeometry.producer_rebased_promoted witness) (argument_original_parameter witness operand selected) selected

end ProducerChange
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
