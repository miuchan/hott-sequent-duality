import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOpening
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOperand
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductDisplaySections

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base sectionAtAbstract showProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin abstractWitness abstractWitness_apply bodyPredicate bodyPredicateCode displayedCode compile
    productCode functionParameter FunctionContext)
open SignatureKaposiKovacsDisplayedVaryingJ
  (promote promoteWitness universalPredicates evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked methodCode method_code_evaluates)

noncomputable section

private theorem promoted_code {P : Context.{0}} {code : Map P russellUniverse.{0}} (witness : CodeWitness code) :
    (promoteWitness witness).thenMap (universalPredicates.{0}).family.projection = code := by
  have read : (promote witness.code).value.thenMap (universalPredicates.{0}).family.projection =
      (SignatureKaposiKovacsDisplayedRules.predicatesFor witness.code).family.projection.thenMap witness.code :=
    Map.equal_of_apply_eq fun point => (promote witness.code).over point
  exact (congrArg witness.predicate.thenMap read).trans witness.over

/-- Pull a complete family of sections back along an exact comparison of
    promoted predicates, retaining the same underlying universal member. -/
def sectionAtPromoted {P X Q : Context.{0}} {code : Map P russellUniverse.{0}} (witness : CodeWitness code)
    (original : Map X russellUniverse.{0})
    (predicate : Map (Russell.decodeFibrant original).family.total russellUniverse.{0})
    (sectionValue : MemberAt predicate)
    (chart : Map P X) (aligned : promoteWitness witness = chart.thenMap (promoteWitness (abstractWitness original predicate)))
    (parameter : Map Q P) (member : Map Q Russell.decoded.{0}.total)
    (fits : member.thenMap Russell.decoded.projection = parameter.thenMap code) :
    MemberAt (witness.apply parameter member fits) := by
  let old := abstractWitness original predicate
  have oldCode : code = chart.thenMap original :=
    (promoted_code witness).symm.trans
      ((congrArg (fun map => map.thenMap (universalPredicates.{0}).family.projection) aligned).trans
        (congrArg chart.thenMap (promoted_code old)))
  have oldFits : member.thenMap Russell.decoded.projection = (parameter.thenMap chart).thenMap original :=
    fits.trans (congrArg parameter.thenMap oldCode)
  have evaluated := (evaluateUniversal_promote witness parameter member fits).symm.trans
    ((evaluate_universal_agrees (congrArg parameter.thenMap aligned) rfl
      (fits.trans (congrArg parameter.thenMap witness.over.symm))
      (oldFits.trans (congrArg (parameter.thenMap chart).thenMap old.over.symm))).trans
      (evaluateUniversal_promote old (parameter.thenMap chart) member oldFits))
  exact evaluated.symm ▸ sectionAtAbstract original predicate sectionValue (parameter.thenMap chart) member oldFits

variable (body : CheckedCode host (scope := actualBody chosenMethod) bodyShownErase codeSource)
  (geometry : OperandDisplayContext chosenMethod)

abbrev outerMotive := compile (scope := outerShownScope) outerShownErase
  (token := 7) (domain := outerExternal) rfl body

variable (chart : Map bodyShown (geometry.operandProductOrigin).context)
  (selected : promoteWitness body.witness = chart.thenMap (promoteWitness (geometry.operandProductOrigin).code.witness))

def outerBodySection : SectionAt (bodyPredicate (scope := outerShownScope) outerShownErase outerExternal body.code body.witness) :=
  sectionAtPromoted body.witness _ (geometry.operandProductDisplayLabel) (geometry.operandProductDisplayMember)
    chart selected _ _ _

abbrev outerProductLabel := displayedCode (scope := outerShownScope) outerShownErase outerExternal body.code body.witness

def outerProductSection : MemberAt (outerProductLabel body) :=
  showProduct (scope := outerShownScope) outerShownErase outerExternal body.code body.witness
    (outerBodySection body geometry chart selected)

abbrev methodCore : CoreRead host scope (.variable 0) := ⟨outerMethodCode, outerMethod, rfl⟩

private abbrev nativeMethodValue := outerErase.thenMap
  (outerMethod.term.name.thenMap (Russell.decoded.reindexFamilyMap outerMethodCode).value)

private abbrev outerShownProductCode := productCode (scope := outerShownScope) outerShownErase outerExternal body.code

private theorem method_fits_native : outerMethodCode = outerBinder.refl.thenMap (outerMotive body).code.name := by
  have methodAt : outerPremises.method = .member outerMethodCode outerMethod :=
    Option.some.inj (outerPremises.methodAt.symm.trans rfl)
  have prepared := outerPremises.prepared
  rw [methodAt] at prepared
  have same : SignatureSurface.Binding.MethodPremise host.identity outerBinder outerPremises.code
      (.member outerMethodCode outerMethod) :=
    (SignatureSurface.Binding.motive_succeeds host.identity outerBinder outerPremises.code _).mp
      ⟨_, prepared⟩
  exact same.trans (congrArg (fun (code : Term outerScope.total russellUniverse.{0}) => outerBinder.refl.thenMap code.name)
    (Option.some.inj (outerPremises.codeAt.symm.trans (outerMotive body).checked)))

private theorem native_method_projects :
    nativeMethodValue.thenMap Russell.decoded.projection = outerShownReflection.thenMap (outerShownProductCode body) := by
  have projects : nativeMethodValue.thenMap Russell.decoded.projection = outerErase.thenMap outerMethodCode :=
    Map.equal_of_apply_eq fun point => congrArg outerMethodCode.apply (outerMethod.atParameter (outerErase.apply point))
  exact projects.trans ((congrArg outerErase.thenMap (method_fits_native body)).trans
    (congrArg (fun map => map.thenMap (outerMotive body).code.name)
      (SignatureKaposiKovacsDisplayedProofMotive.erase_reflexivity outerDomain outerPoint).symm))

private abbrev methodLift := Russell.decoded.reindexLift (outerShownProductCode body)

def outerMethodSite : Map base (FunctionContext (scope := outerShownScope) outerShownErase outerExternal body.code) :=
  liftMap (methodLift body) outerShownReflection nativeMethodValue
    (fun point => congrArg (fun map => map.apply point) (native_method_projects body))

theorem outer_method_site_at :
    (outerMethodSite body).thenMap (functionParameter (scope := outerShownScope) outerShownErase outerExternal body.code) =
      outerShownReflection :=
  Map.equal_of_apply_eq fun point => (methodLift body).lift_parameter _ _
    (congrArg (fun map => map.apply point) (native_method_projects body))

theorem outer_method_site_reads :
    (outerMethodSite body).thenMap (Russell.decoded.reindexFamilyMap (outerShownProductCode body)).value = nativeMethodValue :=
  Map.equal_of_apply_eq fun point => (methodLift body).lift_value _ _
    (congrArg (fun map => map.apply point) (native_method_projects body))

abbrev outerMethodLabel := (outerMethodSite body).thenMap (outerProductLabel body)

private def pullDisplayedMember {P Q : Context.{0}} (change : Map Q P) {code : Map P russellUniverse.{0}}
    (member : MemberAt code) : MemberAt (change.thenMap code) :=
  SignatureLexical.member change code (change.thenMap member.term.name)
    (fun point => member.atParameter (change.apply point))

def outerMethodSection : MemberAt (outerMethodLabel body) :=
  pullDisplayedMember (outerMethodSite body) (outerProductSection body geometry chart selected)

/-- The method at the actual `variable 0` comes by abstracting the
    displayed body over the original native function and evaluating at reflexivity. -/
def outerMethodReading : Reading host outerErase (.variable 0) :=
  readMethodAt methodCore outerErase (outerMethodLabel body) (outerMethodSection body geometry chart selected)

set_option maxHeartbeats 3000000 in
theorem outer_method_predicate :
    (outerMethodReading body geometry chart selected).displayedCode = methodCode outerDomain outerPoint (outerMotive body) outerPremises := by
  let method := outerMethodReading body geometry chart selected
  let site := outerMethodSite body
  let witness := (outerMotive body).witness
  have reported : method.universal = nativeMethodValue :=
    read_method_at_native methodCore outerErase (outerMethodLabel body) (outerMethodSection body geometry chart selected)
  have read : method.universal = site.thenMap (Russell.decoded.reindexFamilyMap (outerShownProductCode body)).value :=
    reported.trans (outer_method_site_reads body).symm
  have fits : method.universal.thenMap Russell.decoded.projection = outerShownReflection.thenMap (outerShownProductCode body) :=
    (congrArg (fun map => map.thenMap Russell.decoded.projection) reported).trans (native_method_projects body)
  have evaluated := (method_code_evaluates outerDomain outerPoint (outerMotive body) method outerPremises).trans
    ((evaluateUniversal_promote witness outerShownReflection method.universal fits).trans
      ((SignatureKaposiKovacsDisplayedRecursiveArgument.predicate_agreement witness witness outerShownReflection outerShownReflection
        method.universal (site.thenMap (Russell.decoded.reindexFamilyMap (outerShownProductCode body)).value) rfl read fits
        (congrArg (fun map => map.thenMap (outerShownProductCode body)) (outer_method_site_at body))).trans
        (abstractWitness_apply (outerShownProductCode body) (outerProductLabel body) outerShownReflection site (outer_method_site_at body))))
  exact (read_method_at_label methodCore outerErase (outerMethodLabel body) (outerMethodSection body geometry chart selected)).trans
    evaluated.symm

def outerMethodChecked : Checked outerDomain outerPoint (outerMotive body) (outerMethodReading body geometry chart selected) :=
  ⟨outerPremises, outer_method_predicate body geometry chart selected⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
