import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedProducer
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducerAbstractReplay
import CubicalSignatureKaposiKovacsDisplayedScopedApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (CodeStage Source codePositiveSite code_positive_site_read code_positive_site_parameter codePositiveStep liftByCode)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates promote promoteWitness evaluateUniversal evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (selectedPredicate selectedPredicate_evaluates)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedPositive (ContextualData)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

variable (outerMethod : Value base)

private def selectedOperand : Source (operandReading outerMethod) domainCode producerChange :=
  ⟨(operand_code outerMethod producerAtBase).trans
    (congrArg (fun map => map.thenMap operandMethodCode) section_body_right).symm⟩

private abbrev site := codePositiveSite (producerCursor outerMethod) (selectedOperand outerMethod)
private abbrev argDomain := Domain.ofValue (Shape.positiveArgument producerValue) (producerWitness outerMethod)

private theorem argument_parameter :
    (site outerMethod).thenMap (argDomain outerMethod).parameters = Map.identityMap bodyScope.total :=
  (code_positive_site_parameter (producerCursor outerMethod) (selectedOperand outerMethod)).trans
    (producerDisplayedFunction outerMethod).over

private theorem argument_universal :
    (site outerMethod).thenMap (argDomain outerMethod).universal = (operandReading outerMethod).universal :=
  (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domainCode.name).value)
    (code_positive_site_read (producerCursor outerMethod) (selectedOperand outerMethod))).trans
    (selectedOperand outerMethod).universal_read

private theorem argument_display :
    (site outerMethod).thenMap (argDomain outerMethod).codeAt = (operandReading outerMethod).displayedCode := by
  let called := operandReading outerMethod
  let args := argDomain outerMethod
  let atArg := site outerMethod
  let parameter := atArg.thenMap args.parameters
  let member := atArg.thenMap args.universal
  let fits := congrArg atArg.thenMap args.universal_over
  have witnessRead : parameter.thenMap (promoteWitness (producerWitness outerMethod)) = selectedPredicate called :=
    (congrArg (fun map => map.thenMap (promoteWitness (producerWitness outerMethod))) (argument_parameter outerMethod)).trans
      (producer_witness_promoted outerMethod)
  exact (args.witness.apply_substitute atArg args.parameters args.universal args.universal_over).symm.trans
    ((evaluateUniversal_promote args.witness parameter member fits).symm.trans
      ((evaluate_universal_agrees witnessRead (argument_universal outerMethod) _ _).trans
        (selectedPredicate_evaluates called).symm))

private abbrev shownArgument := liftByCode (argDomain outerMethod) (site outerMethod) (argument_display outerMethod)

private abbrev resultCursor :=
  codePositiveStep (producerCursor outerMethod) (selectedOperand outerMethod) (shownArgument outerMethod)

def producedCode : CheckedCode host (operandErase outerMethod) codeSource :=
  (resultCursor outerMethod).finish

theorem producer_positive_reads :
    (producerStage outerMethod).positive (operandReading outerMethod) =
      some (CodeStage.ofCursor (resultCursor outerMethod)) :=
  CodeStage.positive_byCode_exact (producerCursor outerMethod) (operandReading outerMethod)
    (selectedOperand outerMethod) (argument_display outerMethod)

theorem produced_code_native : (producedCode outerMethod).code = computedCodomain outerMethod :=
  Option.some.inj ((producedCode outerMethod).checked.symm.trans (computed_codomain_reads outerMethod))

private def sectionArgument :
    (producerData outerMethod).DomainSection (Map.identityMap bodyScope.total) :=
  ⟨site outerMethod, argument_parameter outerMethod, (shownArgument outerMethod).name, (shownArgument outerMethod).over⟩

private theorem selected_parameter_chain {D E X Y Z : Context.{0}}
    (shown : Map D E) (first : Map E X) (next : Map X Y) (project : Map Y Z)
    (site : Map D X) (value : Map D Y) (target : Map D Z)
    (firstRead : shown.thenMap first = site) (nextRead : site.thenMap next = value)
    (targetRead : value.thenMap project = target) :
    shown.thenMap ((first.thenMap next).thenMap project) = target :=
  (congrArg (fun map => map.thenMap (next.thenMap project)) firstRead).trans
    ((congrArg (fun map => map.thenMap project) nextRead).trans targetRead)

private theorem argument_original_parameter :
    (shownArgument outerMethod).name.thenMap (producerParameter outerMethod) = Map.identityMap bodyScope.total := by
  let ordinary := SignatureKaposiKovacsDisplayedPositive.PositiveData.ordinaryValue producer
  have native := code_positive_site_read (producerCursor outerMethod) (selectedOperand outerMethod)
  have atBase : (selectedOperand outerMethod).argument.name.thenMap decodedDomain.family.projection = producerChange :=
    Map.equal_of_apply_eq (selectedOperand outerMethod).argument_over
  exact selected_parameter_chain (shownArgument outerMethod).name (producerData outerMethod).argument.projection
    ordinary decodedDomain.family.projection (site outerMethod) (selectedOperand outerMethod).argument.name
    (Map.identityMap bodyScope.total) (shownArgument outerMethod).over native (atBase.trans section_body_right)

private abbrev cursorParameter :=
  (producerCursor outerMethod).displayed.thenMap (producerData outerMethod).displayed.family.projection

private theorem producer_is_abstraction :
    (producerCursor outerMethod).displayed =
      ((producerData outerMethod).abstract (atPrefix := cursorParameter outerMethod)
        (producerDisplayedResult outerMethod) (producer_displayed_result_at outerMethod)).name := by
  let build (parameter : Map bodyScope.total bodyScope.total) :=
    ((producerData outerMethod).abstract (atPrefix := parameter)
      (producerDisplayedResult outerMethod) (producer_displayed_result_at outerMethod)).name
  exact (congrArg build (producerDisplayedFunction outerMethod).over).symm

private theorem displayed_output :
    (resultCursor outerMethod).displayed = (shownArgument outerMethod).name.thenMap (producerRebasedResult outerMethod) := by
  have beta := positive_abstract_output (producerCursor outerMethod) (selectedOperand outerMethod) (shownArgument outerMethod)
    (producerDisplayedResult outerMethod) (producer_displayed_result_at outerMethod) (producer_is_abstraction outerMethod)
  exact beta.trans
    (congrArg (shownArgument outerMethod).name.thenMap (producer_displayed_result_projects outerMethod))

private theorem promoted_output_chain {P Q R S : Context.{0}}
    (actual : Map P Q) (argument : Map P R) (output : Map R Q) (promote : Map Q S)
    (parameter : Map R P) (saved : Map P S) (selected : Map P S)
    (computed : actual = argument.thenMap output) (promoted : output.thenMap promote = parameter.thenMap saved)
    (site : argument.thenMap parameter = Map.identityMap P) (witness : saved = selected) :
    actual.thenMap promote = selected :=
  (congrArg (fun map => map.thenMap promote) computed).trans
    ((congrArg argument.thenMap promoted).trans
      ((congrArg (fun map => map.thenMap saved) site).trans witness))

/-- The genuine displayed positive application returns the predicate of the
    actual computed operand, at the same original Π code. -/
theorem producer_output_predicate :
    promoteWitness (producedCode outerMethod).witness = selectedPredicate (operandReading outerMethod) :=
  promoted_output_chain (resultCursor outerMethod).displayed (shownArgument outerMethod).name
    (producerRebasedResult outerMethod) (promote (producerResultCode outerMethod)).value
    (producerParameter outerMethod) (promoteWitness (producerWitness outerMethod))
    (selectedPredicate (operandReading outerMethod)) (displayed_output outerMethod)
    (producer_rebased_promoted outerMethod) (argument_original_parameter outerMethod) (producer_witness_promoted outerMethod)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
