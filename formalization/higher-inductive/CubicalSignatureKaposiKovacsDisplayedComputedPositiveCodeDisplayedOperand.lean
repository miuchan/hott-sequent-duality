import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeProducer
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductMethodExample
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term SectionAt MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (base naturals numeral plainWitness plain_witness_values showProduct)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedErase openedDisplay methodCode method_code_evaluates member_universe_chart erase_reflexive
    PathInput Checked readJ read_j_replays)
open SignatureKaposiKovacsDisplayedVaryingJ (displayedPointed evaluateUniversal_promote)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square readReflexivePath read_reflexive_path_replays)
open SignatureKaposiKovacsDisplayedExternal (arguments retain liftMap)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin compile abstractWitness_apply productCode bodyPredicateCode bodyPredicate BodyContext FunctionContext
    functionParameter displayedCode codeJ_productResidual openedCodeProduct)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots predicate_agreement)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCode_variable readMember_variable readCode_infinitaryProduct_succ readMember_codeJ_succ
    evaluateRecovered evaluateRecovered_variable_congr evaluateRecovered_infinitaryProduct_succ evaluateRecovered_codeJ_succ
    CodeProductReader ComputedProduct)

noncomputable section

section DisplayLabel

open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (labelWitness)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)

variable {host : Host.{0}} {scope : Scope.{0}} {source : RawTerm} {P : Context.{0}}
  (native : CoreRead host scope source) (over : Map P scope.total)
  (label : Map P russellUniverse.{0})

private abbrev memberAtDisplay : MemberAt (over.thenMap native.code) :=
  SignatureLexical.member over native.code (over.thenMap native.member.term.name)
    (fun point => native.member.atParameter (over.apply point))

private abbrev labelledDomain :=
  Reading.coreDomain (current := scope) (erase := over) (Term.named native.code)
    (labelWitness (over.thenMap native.code) label) native.member

private theorem labelled_member : (labelledDomain native over label).universal =
    over.thenMap (native.member.term.name.thenMap (Russell.decoded.reindexFamilyMap native.code).value) :=
  congrArg (fun map => over.thenMap (native.member.term.name.thenMap map))
    (realizedMember_universal (Map.identityMap scope.total) native.code)

private theorem label_is_selected : (labelledDomain native over label).codeAt = label := by
  let domain := labelledDomain native over label
  let actual := over.thenMap native.code
  let chosen := memberAtDisplay native over
  let projection := (Russell.decodeFibrant actual).family.projection
  let value := chosen.term.name.thenMap (Russell.decoded.reindexFamilyMap actual).value
  let witness := labelWitness actual label
  have parameter : chosen.term.name.thenMap projection = Map.identityMap P :=
    Map.equal_of_apply_eq chosen.atParameter
  have chosenAt : value.thenMap Russell.decoded.projection = (Map.identityMap P).thenMap actual :=
    congrArg (fun map => map.thenMap actual) parameter
  have selected := member_universe_chart over native.code (over.thenMap native.member.term.name)
    (fun point => native.member.atParameter (over.apply point))
  have agreement : domain.universal = value := (labelled_member native over label).trans selected.symm
  have same := predicate_agreement witness witness (Map.identityMap P) (Map.identityMap P) domain.universal value
    rfl agreement domain.universal_over chosenAt
  have atSelected := abstractWitness_apply actual (projection.thenMap label) (Map.identityMap P) chosen.term.name parameter
  exact same.trans (atSelected.trans (congrArg (fun change => change.thenMap label) parameter))

variable (chosen : MemberAt label)

private def displayedSection : MemberAt (labelledDomain native over label).codeAt :=
  (label_is_selected native over label).symm ▸ chosen

private theorem displayed_projects :
    (displayedSection native over label chosen).term.name.thenMap
      (labelledDomain native over label).family.projection = Map.identityMap P :=
  Map.equal_of_apply_eq (displayedSection native over label chosen).atParameter

/-- An actual displayed section at a selected label witnesses the same
native member after an arbitrary ambient projection. -/
def readMethodAt : Reading host over source :=
  native.withDisplay (erase := over) (labelWitness (over.thenMap native.code) label)
    (displayedSection native over label chosen).term.name (displayed_projects native over label chosen)

theorem read_method_at_label : (readMethodAt native over label chosen).displayedCode = label :=
  (congrArg (fun map => map.thenMap (labelledDomain native over label).codeAt)
    (displayed_projects native over label chosen)).trans (label_is_selected native over label)

theorem read_method_at_native : (readMethodAt native over label chosen).universal =
    over.thenMap (native.member.term.name.thenMap (Russell.decoded.reindexFamilyMap native.code).value) :=
  (congrArg (fun map => map.thenMap (labelledDomain native over label).universal)
    (displayed_projects native over label chosen)).trans (labelled_member native over label)

end DisplayLabel

variable (outerMethod : Value base)

/-- The actual displayed context in which the inner operand is read. The
inherited code may be weakened from an earlier reader, with its predicate
still computing the ordinary natural numbers. -/
structure OperandDisplayContext where
  context : Context.{0}
  erase : Map context (actualBody outerMethod).total
  inherited : CodeWitness (erase.thenMap inheritedA.name)
  flat : ∀ {Q : Context.{0}} (parameter : Map Q context) (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection = parameter.thenMap (erase.thenMap inheritedA.name)),
      inherited.apply parameter value fits = (naturals Q).classify

namespace OperandDisplayContext

def standard {P : Context.{0}} (erase : Map P (actualBody outerMethod).total) : OperandDisplayContext outerMethod :=
  ⟨P, erase, plainWitness (erase.thenMap inheritedA.name), plain_witness_values (erase.thenMap inheritedA.name)⟩

variable {outerMethod} (geometry : OperandDisplayContext outerMethod)

def operandStart : CheckedCode host geometry.erase (.variable 5) :=
  ⟨inheritedA, inherited_A_reads outerMethod producerAtBase, geometry.inherited⟩

abbrev operandShown := openedDisplay (operandStart geometry)
abbrev operandShownScope := openedScope (operandStart geometry)
abbrev operandShownErase := openedErase (operandStart geometry)
abbrev operandShownArguments := arguments (operandShownScope geometry) operandExternal (operandShownErase geometry)
abbrev operandLeafErase := (retain (operandShownScope geometry) operandExternal (operandShownErase geometry)).value

def operandShownInherited : CheckedCode host (operandShownErase geometry) (.variable 7) :=
  (operandStart geometry).weaken
    (ScopeWeakening.motive (actualBody outerMethod) operandBinder)
    (motiveParameter (operandStart geometry)) (opening_square (operandStart geometry))

theorem operand_leaf_square :
    (operandShownArguments geometry).family.projection.thenMap (operandShownErase geometry) =
      (operandLeafErase geometry).thenMap (ScopeWeakening.external (operandShownScope geometry) operandExternal).map :=
  (Map.equal_of_apply_eq (retain (operandShownScope geometry) operandExternal (operandShownErase geometry)).over).symm

def operandShownLeaf : CheckedCode host (scope := (operandShownScope geometry).underExternal operandExternal)
    (operandLeafErase geometry) (.variable 7) :=
  (operandShownInherited geometry).weaken (ScopeWeakening.external (operandShownScope geometry) operandExternal)
    (operandShownArguments geometry).family.projection (operand_leaf_square geometry)

theorem operand_external_read : host.external.type (operandShownScope geometry).base 8 = some operandExternal := rfl

def operandProductOrigin : ProductOrigin host :=
  openedCodeProduct (operandStart geometry) (operand_external_read geometry) (operandShownLeaf geometry)

abbrev operandShownMotive := (operandProductOrigin geometry).code

theorem operand_motive_name :
    (operandShownMotive geometry).code.name = operandProduct.form.name :=
  congrArg Term.name (Option.some.inj ((operandShownMotive geometry).checked.symm.trans
    (operand_motive_reads outerMethod producerAtBase)))

private theorem operand_leaf_predicate_flat {Q : Context.{0}}
    (parameter : Map Q (operandShownArguments geometry).family.total) (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection =
      parameter.thenMap ((operandLeafErase geometry).thenMap (operandShownLeaf geometry).code.name)) :
    (operandShownLeaf geometry).witness.apply parameter value fits = (naturals Q).classify := by
  let ref := (operandShownArguments geometry).family.projection.thenMap (motiveParameter (operandStart geometry))
  let original := parameter.thenMap ref
  let start := operandStart geometry
  let leaf := operandShownLeaf geometry
  have code : (operandLeafErase geometry).thenMap leaf.code.name = ref.thenMap (geometry.erase.thenMap inheritedA.name) :=
    leaf.witness.over.symm.trans (congrArg ref.thenMap start.witness.over)
  have atOrigin : value.thenMap Russell.decoded.projection = original.thenMap (geometry.erase.thenMap inheritedA.name) :=
    fits.trans (congrArg parameter.thenMap code)
  have matched : PredicateAt.ofWitness leaf.witness parameter = PredicateAt.ofWitness start.witness original := rfl
  exact (predicate_agreement leaf.witness start.witness parameter original value value matched rfl fits atOrigin).trans
    (geometry.flat original value atOrigin)

abbrev operandProductDisplaySite :=
  FunctionContext (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code

abbrev operandProductDisplayLabel :=
  displayedCode (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code (operandShownLeaf geometry).witness

private abbrev operandBodyDisplaySite :=
  BodyContext (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code

private abbrev operandBodyDisplay :=
  bodyPredicate (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code (operandShownLeaf geometry).witness

private theorem operand_body_predicate_flat :
    bodyPredicateCode (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
      (operandShownLeaf geometry).code (operandShownLeaf geometry).witness =
        (naturals (operandBodyDisplaySite geometry)).classify :=
  operand_leaf_predicate_flat geometry _ _ _

private def operandBodyDisplayMember : SectionAt (operandBodyDisplay geometry) :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals (operandBodyDisplaySite geometry))).symm.trans
    (congrArg Russell.decodeFibrant (operand_body_predicate_flat geometry).symm)))
    (show SectionAt (naturals (operandBodyDisplaySite geometry)) from
      ⟨(numeral (operandBodyDisplaySite geometry) 0).term, fun _ => rfl⟩)

def operandProductDisplayMember : MemberAt (operandProductDisplayLabel geometry) :=
  showProduct (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code (operandShownLeaf geometry).witness (operandBodyDisplayMember geometry)

private def weakenMember {X Y : Context.{0}} (change : Map Y X) {code : Map X russellUniverse.{0}}
    (member : MemberAt code) : MemberAt (change.thenMap code) :=
  SignatureLexical.member change code (change.thenMap member.term.name) (fun point => member.atParameter (change.apply point))

private abbrev weakenedMethod : MemberAt (producerChange.thenMap operandMethodCode) :=
  weakenMember extensionProjection (weakenMember outerBinder.forget (weakenMember sectionBody operandMethod))

def operandMethodCore (outerMethod : Value base) : CoreRead host (actualBody outerMethod) (.variable 6) :=
  ⟨producerChange.thenMap operandMethodCode, weakenedMethod, rfl⟩

private abbrev operandNativeMethodValue :=
  geometry.erase.thenMap ((operandMethodCore outerMethod).member.term.name.thenMap
    (Russell.decoded.reindexFamilyMap (operandMethodCore outerMethod).code).value)

private abbrev operandShownProductCode :=
  productCode (scope := operandShownScope geometry) (operandShownErase geometry) operandExternal
    (operandShownLeaf geometry).code

private abbrev operandReflexiveDisplay := (displayedPointed (operandStart geometry)).reflexivity

private theorem operand_method_type_agrees :
    geometry.erase.thenMap (operandMethodCore outerMethod).code = (operandReflexiveDisplay geometry).thenMap (operandShownProductCode geometry) := by
  change geometry.erase.thenMap (producerChange.thenMap operandMethodCode) = (operandReflexiveDisplay geometry).thenMap
    ((operandShownErase geometry).thenMap (operandShownMotive geometry).code.name)
  unfold producerChange
  rw [section_body_right]
  change geometry.erase.thenMap operandMethodCode = ((operandReflexiveDisplay geometry).thenMap (operandShownErase geometry)).thenMap
    (operandShownMotive geometry).code.name
  rw [erase_reflexive, operand_motive_name]
  rfl

private theorem operand_method_universal_over :
    (operandNativeMethodValue geometry).thenMap Russell.decoded.projection =
      (operandReflexiveDisplay geometry).thenMap (operandShownProductCode geometry) :=
by
  let native := operandMethodCore outerMethod
  have projected : (operandNativeMethodValue geometry).thenMap Russell.decoded.projection = geometry.erase.thenMap native.code :=
    Map.equal_of_apply_eq fun point => congrArg native.code.apply (native.member.atParameter (geometry.erase.apply point))
  exact projected.trans (operand_method_type_agrees geometry)

private abbrev operandMethodLift := Russell.decoded.reindexLift (operandShownProductCode geometry)

def operandDisplayedMethodSite : Map geometry.context (operandProductDisplaySite geometry) :=
  liftMap (operandMethodLift geometry) (operandReflexiveDisplay geometry) (operandNativeMethodValue geometry)
    (fun point => congrArg (fun name => name.apply point) (operand_method_universal_over geometry))

theorem operand_displayed_method_site_at :
    (operandDisplayedMethodSite geometry).thenMap (functionParameter (operandShownErase geometry)
      operandExternal (operandShownLeaf geometry).code) = operandReflexiveDisplay geometry := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (operandMethodLift geometry).lift_parameter
    ((operandReflexiveDisplay geometry).apply point) ((operandNativeMethodValue geometry).apply point)
    (congrArg (fun name => name.apply point) (operand_method_universal_over geometry))

theorem operand_displayed_method_site_reads :
    (operandDisplayedMethodSite geometry).thenMap
      (Russell.decoded.reindexFamilyMap (operandShownProductCode geometry)).value =
        operandNativeMethodValue geometry := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (operandMethodLift geometry).lift_value
    ((operandReflexiveDisplay geometry).apply point) ((operandNativeMethodValue geometry).apply point)
    (congrArg (fun name => name.apply point) (operand_method_universal_over geometry))

abbrev operandSelectedMethodLabel := (operandDisplayedMethodSite geometry).thenMap (operandProductDisplayLabel geometry)

def operandSelectedMethodDisplay : MemberAt (operandSelectedMethodLabel geometry) :=
  let site := operandDisplayedMethodSite geometry
  let shown := operandProductDisplayMember geometry
  SignatureLexical.member site (operandProductDisplayLabel geometry) (site.thenMap shown.term.name)
    (fun point => shown.atParameter (site.apply point))

def operandDisplayedMethod : Reading host geometry.erase (.variable 6) :=
  readMethodAt (operandMethodCore outerMethod) geometry.erase (operandSelectedMethodLabel geometry) (operandSelectedMethodDisplay geometry)

private abbrev originalOperandNative (outerMethod : Value base) := operandPremises outerMethod producerAtBase

theorem operand_displayed_method_predicate :
    (operandDisplayedMethod geometry).displayedCode =
      methodCode (operandStart geometry) (operandShownMotive geometry) (originalOperandNative outerMethod) := by
  let start := operandStart geometry
  let body := operandShownMotive geometry
  let method := operandDisplayedMethod geometry
  let native := originalOperandNative outerMethod
  let site := operandDisplayedMethodSite geometry
  let reflexive := operandReflexiveDisplay geometry
  let code := operandShownProductCode geometry
  let chosen := site.thenMap (Russell.decoded.reindexFamilyMap code).value
  have siteAt : site.thenMap (Russell.decodeFibrant code).family.projection = reflexive :=
    operand_displayed_method_site_at geometry
  have selectedRead : chosen = method.universal :=
    (operand_displayed_method_site_reads geometry).trans
      (read_method_at_native (operandMethodCore outerMethod) geometry.erase (operandSelectedMethodLabel geometry)
        (operandSelectedMethodDisplay geometry)).symm
  have selectedAt : chosen.thenMap Russell.decoded.projection = reflexive.thenMap code :=
    congrArg (fun map => map.thenMap code) siteAt
  have methodAt : method.universal.thenMap Russell.decoded.projection = reflexive.thenMap code :=
    (congrArg (fun map => map.thenMap Russell.decoded.projection) selectedRead.symm).trans selectedAt
  have beta : methodCode start body native = body.witness.apply reflexive method.universal methodAt :=
    (method_code_evaluates start body method native).trans
      (evaluateUniversal_promote body.witness reflexive method.universal methodAt)
  have compare := predicate_agreement body.witness body.witness reflexive reflexive method.universal chosen
    rfl selectedRead.symm methodAt selectedAt
  have applyBody : body.witness.apply reflexive chosen selectedAt = operandSelectedMethodLabel geometry :=
    abstractWitness_apply code (operandProductDisplayLabel geometry) reflexive site siteAt
  exact (read_method_at_label (operandMethodCore outerMethod) geometry.erase (operandSelectedMethodLabel geometry)
    (operandSelectedMethodDisplay geometry)).trans (beta.trans (compare.trans applyBody)).symm

def operandDisplayCheck : Checked (operandStart geometry) (operandShownMotive geometry) (operandDisplayedMethod geometry) :=
  ⟨originalOperandNative outerMethod, operand_displayed_method_predicate geometry⟩

def operandDisplayPath : PathInput (operandStart geometry) (operandStart geometry) (.codeRefl (.variable 5)) :=
  PathInput.reflexive (operandStart geometry) rfl

def operandDisplayCall : Checked.JCall (operandDisplayCheck geometry) (operandStart geometry) (operandDisplayPath geometry) :=
  ⟨(operandJ outerMethod producerAtBase).result, (operandJ outerMethod producerAtBase).kernelAt⟩

abbrev operandReading := (operandDisplayCall geometry).reading

abbrev operandResidual :=
  codeJ_productResidual (operandStart geometry) (operandDisplayedMethod geometry)
    (operand_external_read geometry) (operandShownLeaf geometry) (operandDisplayCheck geometry)
    (operandStart geometry) (operandDisplayPath geometry) (operandDisplayCall geometry)


theorem operand_exact_call :
    (operandDisplayCheck geometry).readJCall (operandStart geometry) (operandDisplayPath geometry) =
      some (operandDisplayCall geometry) := by
  unfold Checked.readJCall
  erw [Option.attach_eq_some _ ⟨(operandJ outerMethod producerAtBase).result, (operandJ outerMethod producerAtBase).kernelAt⟩]
  rfl

theorem operand_exact_display :
    readJ (operandStart geometry) (operandShownMotive geometry) (operandDisplayedMethod geometry)
      (operandStart geometry) (operandDisplayPath geometry) = some (operandReading geometry) := by
  rw [read_j_replays _ _ _ _ _ (operandDisplayCheck geometry)]
  unfold Checked.readJ
  rw [operand_exact_call]
  rfl

def operandReader (roots : Roots host geometry.erase := fun _ => none) :
    Reader host geometry.erase where
  environment := ⟨fun
    | 5 => some (operandStart geometry)
    | _ => none, fun _ => none⟩
  roots := roots
  members
    | .variable 6 => some (operandDisplayedMethod geometry)
    | _ => none
  paths := fun _ => none

section Reader

variable (roots : Roots host geometry.erase)

abbrev shownOperandReader := (operandReader geometry roots).openCode (operandStart geometry)
abbrev leafOperandReader := (shownOperandReader geometry roots).openExternal operandExternal

theorem operand_opened_inherited :
    (shownOperandReader geometry roots).environment.locals 7 = some (operandShownInherited geometry) := by
  have moved := (operandReader geometry roots).environment.locals.weaken_lookup (ScopeWeakening.motive (actualBody outerMethod) operandBinder)
    (motiveParameter (operandStart geometry)) (opening_square (operandStart geometry)) 5
  have found : (operandReader geometry roots).environment.locals 5 = some (operandStart geometry) := rfl
  exact moved.trans (congrArg (fun read => read.map (fun code =>
    code.weaken (ScopeWeakening.motive (actualBody outerMethod) operandBinder)
      (motiveParameter (operandStart geometry)) (opening_square (operandStart geometry)))) found)

theorem operand_opened_leaf :
    (leafOperandReader geometry roots).codes (.variable 7) = some (operandShownLeaf geometry) := by
  have moved := (shownOperandReader geometry roots).environment.locals.weaken_lookup
    (ScopeWeakening.external (operandShownScope geometry) operandExternal)
    (operandShownArguments geometry).family.projection (operand_leaf_square geometry) 7
  rw [operand_opened_inherited] at moved
  have selected : (leafOperandReader geometry roots).environment.locals 7 = some (operandShownLeaf geometry) := moved
  simp only [Reader.codes, selected, Option.orElse_some]

theorem operand_only_motive_reads (depth : Nat) :
    readCode (depth+1) (shownOperandReader geometry roots) operandMotive = some (operandShownMotive geometry) :=
  readCode_infinitaryProduct_succ (shownOperandReader geometry roots) depth (operand_external_read geometry)
    (readCode_variable (leafOperandReader geometry roots) depth 7 (operand_opened_leaf geometry roots))

theorem operand_scoped_reads (depth : Nat) :
    readMember (depth+1+1) (operandReader geometry roots) operandSource = some (operandReading geometry) := by
  let reader := operandReader geometry roots
  have domainRead := readCode_variable reader (depth+1+1) 5 (value := operandStart geometry) rfl
  have methodRead := readMember_variable reader (depth+1+1) 6 (value := operandDisplayedMethod geometry) rfl rfl
  refine readMember_codeJ_succ reader (depth+1) domainRead methodRead domainRead (operand_only_motive_reads geometry roots depth)
    ?_ (operand_exact_display geometry)
  have pathRead : readReflexivePath (operandStart geometry) (operandStart geometry) (.codeRefl (.variable 5)) =
      some (operandDisplayPath geometry) :=
    read_reflexive_path_replays (domain := operandStart geometry) rfl
  rw [pathRead]
  rfl

private theorem operand_recovered_leaf (depth : Nat) :
    (evaluateRecovered depth (leafOperandReader geometry roots) (.variable 7)).bind Readback.asCode =
      some (operandShownLeaf geometry) := by
  rw [evaluateRecovered_variable_congr (leafOperandReader geometry roots) depth 0 7]
  change (((((leafOperandReader geometry roots).codes (.variable 7)).map Readback.code).orElse
    (fun _ => ((leafOperandReader geometry roots).members (.variable 7)).map Readback.member)).orElse
      (fun _ => ((leafOperandReader geometry roots).roots 7).map Readback.stage)).bind Readback.asCode = _
  rw [operand_opened_leaf]
  rfl

theorem operand_recovered_reads (depth : Nat) :
    evaluateRecovered (depth+1+1) (operandReader geometry roots) operandSource = some (.member (operandReading geometry)) := by
  let reader := operandReader geometry roots
  have domainRead : (evaluateRecovered (depth+1+1) reader (.variable 5)).bind Readback.asCode =
      some (operandStart geometry) := by
    rw [evaluateRecovered_variable_congr reader (depth+1+1) 0 5]
    rfl
  have methodRead : (evaluateRecovered (depth+1+1) reader (.variable 6)).bind Readback.asMember =
      some (operandDisplayedMethod geometry) := by
    rw [evaluateRecovered_variable_congr reader (depth+1+1) 0 6]
    rfl
  have motiveRead := evaluateRecovered_infinitaryProduct_succ (shownOperandReader geometry roots) depth
    (operand_external_read geometry) (operand_recovered_leaf geometry roots depth)
  have motiveCode := congrArg (fun result => result.bind Readback.asCode) motiveRead
  refine evaluateRecovered_codeJ_succ reader (depth+1) domainRead methodRead domainRead motiveCode
    ?_ (operand_exact_display geometry)
  have pathRead : readReflexivePath (operandStart geometry) (operandStart geometry) (.codeRefl (.variable 5)) =
      some (operandDisplayPath geometry) :=
    read_reflexive_path_replays (domain := operandStart geometry) rfl
  rw [pathRead]
  rfl

def operandComputedProduct : ComputedProduct (operandReading geometry) :=
  ⟨operandProductOrigin geometry, shownOperandReader geometry roots, operandReading geometry, rfl, operandResidual geometry⟩

theorem operand_recovered_product_reads (depth : Nat) (reveal : CodeProductReader host) :
    (operandReader geometry roots).readComputedThrough
      (fun opened written => evaluateRecovered depth opened written) reveal operandSource (operandReading geometry) =
        some (operandComputedProduct geometry roots) := by
  let reader := operandReader geometry roots
  change reader.readComputedThrough (fun opened written => evaluateRecovered depth opened written) reveal
    (.codeJ (.variable 5) (.infinitaryProduct 8 (.variable 7)) (.variable 6) (.variable 5) (.codeRefl (.variable 5)))
    (operandReading geometry) = _
  rw (config := { transparency := .default }) [reader.readComputedThrough_codeJ]
  have domainRead : (evaluateRecovered depth reader (.variable 5)).bind Readback.asCode =
      some (operandStart geometry) := by
    rw [evaluateRecovered_variable_congr reader depth 0 5]
    rfl
  have methodRead : (evaluateRecovered depth reader (.variable 6)).bind Readback.asMember =
      some (operandDisplayedMethod geometry) := by
    rw [evaluateRecovered_variable_congr reader depth 0 6]
    rfl
  refine reader.readComputedCodeProduct_replays (fun opened written => evaluateRecovered depth opened written)
    domainRead methodRead domainRead ?_ (operand_external_read geometry)
    (operand_recovered_leaf geometry roots depth) (operandDisplayCheck geometry) (operandDisplayCall geometry)
    (operand_exact_call geometry)
  have pathRead : readReflexivePath (operandStart geometry) (operandStart geometry) (.codeRefl (.variable 5)) =
      some (operandDisplayPath geometry) :=
    read_reflexive_path_replays (domain := operandStart geometry) rfl
  rw [pathRead]
  rfl

end Reader
end OperandDisplayContext


abbrev operandErase : Map bodyScope.total (actualBody outerMethod).total := Map.identityMap _

abbrev identityOperandContext := OperandDisplayContext.standard outerMethod (operandErase outerMethod)

abbrev operandStart := (identityOperandContext outerMethod).operandStart
abbrev operandShown := (identityOperandContext outerMethod).operandShown
abbrev operandShownScope := (identityOperandContext outerMethod).operandShownScope
abbrev operandShownErase := (identityOperandContext outerMethod).operandShownErase
abbrev operandShownArguments := (identityOperandContext outerMethod).operandShownArguments
abbrev operandLeafErase := (identityOperandContext outerMethod).operandLeafErase
abbrev operandShownInherited := (identityOperandContext outerMethod).operandShownInherited
abbrev operandShownLeaf := (identityOperandContext outerMethod).operandShownLeaf
abbrev operandProductOrigin := (identityOperandContext outerMethod).operandProductOrigin
abbrev operandShownMotive := (identityOperandContext outerMethod).operandShownMotive
abbrev operandProductDisplaySite := (identityOperandContext outerMethod).operandProductDisplaySite
abbrev operandProductDisplayLabel := (identityOperandContext outerMethod).operandProductDisplayLabel
abbrev operandProductDisplayMember := (identityOperandContext outerMethod).operandProductDisplayMember
abbrev operandDisplayedMethodSite := (identityOperandContext outerMethod).operandDisplayedMethodSite
abbrev operandSelectedMethodLabel := (identityOperandContext outerMethod).operandSelectedMethodLabel
abbrev operandSelectedMethodDisplay := (identityOperandContext outerMethod).operandSelectedMethodDisplay
abbrev operandDisplayedMethod := (identityOperandContext outerMethod).operandDisplayedMethod
abbrev operandDisplayCheck := (identityOperandContext outerMethod).operandDisplayCheck
abbrev operandDisplayPath := (identityOperandContext outerMethod).operandDisplayPath
abbrev operandDisplayCall := (identityOperandContext outerMethod).operandDisplayCall
abbrev operandReading := (identityOperandContext outerMethod).operandReading
abbrev operandResidual := (identityOperandContext outerMethod).operandResidual
abbrev operandMethodCore := OperandDisplayContext.operandMethodCore outerMethod

abbrev operand_leaf_square := (identityOperandContext outerMethod).operand_leaf_square
abbrev operand_external_read := (identityOperandContext outerMethod).operand_external_read
abbrev operand_motive_name := (identityOperandContext outerMethod).operand_motive_name
abbrev operand_displayed_method_site_at := (identityOperandContext outerMethod).operand_displayed_method_site_at
abbrev operand_displayed_method_site_reads := (identityOperandContext outerMethod).operand_displayed_method_site_reads
abbrev operand_displayed_method_predicate := (identityOperandContext outerMethod).operand_displayed_method_predicate
abbrev operand_exact_call := (identityOperandContext outerMethod).operand_exact_call
abbrev operand_exact_display := (identityOperandContext outerMethod).operand_exact_display

abbrev operandReader (roots : Roots host (operandErase outerMethod) := fun _ => none) :=
  (identityOperandContext outerMethod).operandReader roots

section IdentityReader

variable (roots : Roots host (operandErase outerMethod))

abbrev shownOperandReader := (identityOperandContext outerMethod).shownOperandReader roots
abbrev leafOperandReader := (identityOperandContext outerMethod).leafOperandReader roots
abbrev operandComputedProduct := (identityOperandContext outerMethod).operandComputedProduct roots

abbrev operand_opened_inherited := (identityOperandContext outerMethod).operand_opened_inherited roots
abbrev operand_opened_leaf := (identityOperandContext outerMethod).operand_opened_leaf roots
abbrev operand_only_motive_reads (depth : Nat) := (identityOperandContext outerMethod).operand_only_motive_reads roots depth
abbrev operand_scoped_reads (depth : Nat) := (identityOperandContext outerMethod).operand_scoped_reads roots depth
abbrev operand_recovered_reads (depth : Nat) := (identityOperandContext outerMethod).operand_recovered_reads roots depth
abbrev operand_recovered_product_reads (depth : Nat) (reveal : CodeProductReader host) :=
  (identityOperandContext outerMethod).operand_recovered_product_reads roots depth reveal

end IdentityReader
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
