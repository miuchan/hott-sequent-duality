import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOperand
import CubicalSignatureKaposiKovacsDisplayedCodeRebase
import CubicalSignatureKaposiKovacsDisplayedCodePathField

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedPositive (PositiveData)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureKaposiKovacsDisplayedVaryingJ (promote promoteWitness)
open SignatureKaposiKovacsDisplayedCodePathField (promote_rebase)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)

noncomputable section

/-- The actual original native type of the semantic positive function. -/
private def producerScope : Scope.{0} :=
  ⟨bodyScope.base, bodyScope.total, bodyScope.parameters, [.core (.code domainCode)]⟩

def producerShape : Shape host producerScope (.positiveProduct (.variable 0) .typeUniverse) producerType :=
  .positive rfl (.done (producerScope.decoded domainCode))

def producerValue : ValueOver (scope := producerScope) producerType (Map.identityMap bodyScope.total) bodyScope.total :=
  ⟨Map.identityMap _, producer.name, Map.equal_of_apply_eq fun _ => rfl⟩

namespace WitnessGeometry

variable (witness : CodeWitness operandMethodCode)

private abbrev producerTailValue := Shape.positiveNext producerValue witness
private abbrev producerTail := Plan.done (host := host) (producerTailValue witness)

def producerPlan : Plan producerShape producerValue :=
  .positive witness (producerTail witness)

abbrev producerData := Plan.positiveData (value := producerValue) witness (producerTail witness)

abbrev producerResultCode := Shape.codeAt (producerTailValue witness)

def producerParameter : Map (producerData witness).argument.total bodyScope.total :=
  ((producerData witness).argument.projection.thenMap (PositiveData.ordinaryValue producer)).thenMap
    decodedDomain.family.projection

private theorem producer_result_at :
    (producerData witness).resultAtArgument.thenMap (producerResultCode witness) =
      (producerParameter witness).thenMap operandMethodCode :=
  Map.equal_of_apply_eq fun _ => rfl

def producerResultWitness : CodeWitness
    ((producerData witness).resultAtArgument.thenMap (producerResultCode witness)) :=
  let chosen := witness.reindex (producerParameter witness)
  ⟨chosen.context, chosen.code, chosen.predicate, chosen.over.trans (producer_result_at witness).symm⟩

private abbrev resultAtArgument := (producerData witness).resultAtArgument
private abbrev resultFamily := (predicatesFor (producerResultCode witness)).family

def producerRebasedResult : Map (producerData witness).argument.total (resultFamily witness).total :=
  (producerResultWitness witness).rebase (producerResultCode witness) (resultAtArgument witness) rfl

theorem producer_rebased_promoted :
    (producerRebasedResult witness).thenMap (promote (producerResultCode witness)).value =
      (producerParameter witness).thenMap (promoteWitness witness) :=
  promote_rebase (producerResultWitness witness) (producerResultCode witness) (resultAtArgument witness) rfl

private theorem rebased_at :
    (producerRebasedResult witness).thenMap (resultFamily witness).projection = resultAtArgument witness :=
  (producerResultWitness witness).rebase_at (producerResultCode witness) (resultAtArgument witness) rfl

private abbrev resultLift :=
  (resultFamily witness).reindexLift (resultAtArgument witness)

def producerDisplayedResult :
    Map (producerData witness).argument.total (producerData witness).evaluated.total :=
  liftMap (resultLift witness) (Map.identityMap _) (producerRebasedResult witness)
    (fun point => congrArg (fun name => name.apply point) (rebased_at witness))

theorem producer_displayed_result_at :
    (producerDisplayedResult witness).thenMap (producerData witness).evaluated.projection =
      Map.identityMap _ :=
  Map.equal_of_apply_eq fun point =>
    (resultLift witness).lift_parameter point ((producerRebasedResult witness).apply point)
      (congrArg (fun name => name.apply point) (rebased_at witness))

theorem producer_displayed_result_projects :
    (producerDisplayedResult witness).thenMap
      ((resultFamily witness).reindexFamilyMap (resultAtArgument witness)).value =
        producerRebasedResult witness :=
  Map.equal_of_apply_eq fun point =>
    (resultLift witness).lift_value point ((producerRebasedResult witness).apply point)
      (congrArg (fun name => name.apply point) (rebased_at witness))

def producerDisplayedFunction : (producerData witness).FunctionSection (Map.identityMap bodyScope.total) :=
  (producerData witness).abstract (producerDisplayedResult witness) (producer_displayed_result_at witness)

private theorem inherited_producer_over : Over producerType.formed.projection producerChange producerInBody := fun _ => rfl

private theorem source_f (outerMethod : Value base) :
    RawTerm.elaborate host (actualBody outerMethod) (.variable 7) =
      some (.bound ⟨bodyScope.total, producerType, producerChange⟩ producerInBody inherited_producer_over) :=
  rfl

def producerCursor (outerMethod : Value base) : Cursor (producerPlan witness) (operandErase outerMethod) (.variable 7) where
  change := producerChange
  term := producerInBody
  atChange := inherited_producer_over
  sourceRead := source_f outerMethod
  displayed := (producerDisplayedFunction witness).name
  reads := ((congrArg (fun map => map.thenMap producer.name) (producerDisplayedFunction witness).over).trans
    (congrArg (fun map => map.thenMap producer.name) section_body_right).symm)

def producerStage (outerMethod : Value base) : CodeStage host (operandErase outerMethod) (.variable 7) :=
  CodeStage.ofCursor (producerCursor witness outerMethod)

end WitnessGeometry
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
