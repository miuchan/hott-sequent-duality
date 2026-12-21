import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeOperand

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureKaposiKovacsNativeProductResidual
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at)

noncomputable section

abbrev domainCode : Term bodyScope.total russellUniverse.{0} := Term.named operandMethodCode
abbrev decodedDomain := Russell.decodeFibrant domainCode.name
abbrev producerType := TypeForm.inductiveProduct domainCode .universeType

/-- The large positive function is an actual section returning the
    universe code of the selected original product. -/
def returnCode : Map decodedDomain.family.total (Formed.universeFamily decodedDomain.family.total).family.total where
  apply point := ⟨point, operandMethodCode.apply point.1⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (operandMethodCode.natural point.1 sub))

def producer : Term bodyScope.total producerType.formed.total :=
  Term.named (DependentProduct.abstract (b := (Formed.universeFamily decodedDomain.family.total).family.projection)
    returnCode (fun _ => rfl))

def producerAtBase : Value base :=
  Value.weaken sectionBody (.bound (TypeAt.here producerType) producer (fun _ => rfl))

abbrev producerChange : Map bodyScope.total bodyScope.total := forgetBody.thenMap sectionBody
abbrev producerInBody :=
  weakenTerm extensionProjection (weakenTerm outerBinder.forget (weakenTerm sectionBody producer))

private theorem producerOver : Over producerType.formed.projection producerChange producerInBody := fun _ => rfl

def codeSource : RawTerm := .positiveApply (.variable 7) operandSource

variable (outerMethod : Value base)

abbrev actualBody := bodyAt outerMethod producerAtBase
abbrev actualOperand := operandCore outerMethod producerAtBase

private theorem producer_reads :
    RawTerm.elaborate host (actualBody outerMethod) (.variable 7) =
      some (.bound ⟨bodyScope.total, producerType, producerChange⟩ producerInBody producerOver) :=
  rfl

private theorem source_type_fits :
    (actualOperand outerMethod).code = producerChange.thenMap domainCode.name :=
  (operand_code outerMethod producerAtBase).trans
    (congrArg (fun map => map.thenMap operandMethodCode) section_body_right).symm

def convertedOperand : MemberAt (producerChange.thenMap domainCode.name) :=
  source_type_fits outerMethod ▸ (actualOperand outerMethod).member

private theorem producer_converts :
    host.identity.member (actualOperand outerMethod).member = some (convertedOperand outerMethod) :=
  (host.identity.member_eq_some _ _).mpr ⟨source_type_fits outerMethod, rfl⟩

abbrev selectedArgument := decodedArgument producerChange domainCode (convertedOperand outerMethod)
abbrev selectionAt : Over decodedDomain.family.projection producerChange (selectedArgument outerMethod) :=
  fun point => decodedArgument_at producerChange domainCode (convertedOperand outerMethod) point

def evaluatedValue : Value bodyScope.total :=
  Value.applyAt producerChange .universeType producerInBody producerOver (selectedArgument outerMethod) (selectionAt outerMethod)

private theorem evaluated_reads :
    RawTerm.elaborate host (actualBody outerMethod) codeSource = some (evaluatedValue outerMethod) := by
  apply (RawTerm.positive_apply_iff host (actualBody outerMethod) (.variable 7) operandSource _).mpr
  refine ⟨_, _, producer_reads outerMethod, operand_reads outerMethod producerAtBase, ?_⟩
  exact (Value.positiveApply_product_iff host.identity producerChange domainCode .universeType
    producerInBody producerOver _ _).mpr
      ⟨(actualOperand outerMethod).code, (actualOperand outerMethod).member, convertedOperand outerMethod, rfl,
        producer_converts outerMethod, rfl⟩

def computedCodomain : Term bodyScope.total russellUniverse.{0} :=
  (SignatureLargeApplication.apply producerChange (Formed.typeUniverse decodedDomain.family.total)
    producerInBody producerOver (selectedArgument outerMethod) (selectionAt outerMethod)).follow
      ⟨fun point => point.2, fun _ _ => rfl⟩

/-- Positive application returns an actual universe code in the outer opened codomain. -/
theorem computed_codomain_reads :
    RawTerm.code host (actualBody outerMethod) codeSource = some (computedCodomain outerMethod) :=
  Option.bind_eq_some_iff.mpr ⟨_, evaluated_reads outerMethod, rfl⟩

private theorem at_argument {d : Nat} (point : bodyScope.total.At d) :
    (computedCodomain outerMethod).name.apply point =
      operandMethodCode.apply (((selectedArgument outerMethod).name.apply point).1) :=
  rfl

/-- The code-valued application returns exactly the historical Π of its actual J operand. -/
theorem codomain_name :
    (computedCodomain outerMethod).name = operandMethodCode := by
  apply Map.equal_of_apply_eq
  intro d point
  have selected : ((selectedArgument outerMethod).name.apply point).1 = point :=
    (selectionAt outerMethod point).trans (congrArg (fun map => map.apply point) section_body_right)
  exact (at_argument outerMethod point).trans (congrArg operandMethodCode.apply selected)

def operandFormation :
    Formation host ((actualBody outerMethod).underMotive operandBinder) 8 (.variable 7)
      (operandJ outerMethod producerAtBase).premises.code :=
  ⟨operandExternal, rfl, operandLeaf, operand_leaf_reads outerMethod producerAtBase,
    Option.some.inj ((operand_motive_reads outerMethod producerAtBase).symm.trans
      (operandJ outerMethod producerAtBase).premises.codeAt)⟩

abbrev extractedOperand : Host.ComputedProductProvenance (actualBody outerMethod) :=
  ⟨⟨operandScope.total, operandProduct, (operandJ outerMethod producerAtBase).result.arguments.identity⟩, .last⟩

theorem operand_origin_reads :
    RawTerm.readComputedProductProvenance host (actualBody outerMethod) operandSource = some (extractedOperand outerMethod) :=
  readComputedProductProvenance_codeJ host (actualBody outerMethod)
    (inherited_A_reads outerMethod producerAtBase) (operandJ outerMethod producerAtBase) (operandFormation outerMethod)

theorem computed_origin_name :
    (extractedOperand outerMethod).head.substitution.thenMap (extractedOperand outerMethod).head.product.form.name =
      (computedCodomain outerMethod).name :=
  (congrArg (fun map => map.thenMap operandProduct.form.name) (operand_native_substitution outerMethod producerAtBase)).trans
    (codomain_name outerMethod).symm

theorem body_origin_reads :
    RawTerm.readCodeProductOperand host (actualBody outerMethod) (computedCodomain outerMethod).name codeSource =
      some (extractedOperand outerMethod) :=
  RawTerm.readCodeProductOperand_positive_replays host _ (operand_origin_reads outerMethod) (computed_origin_name outerMethod)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
