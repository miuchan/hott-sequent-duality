import CubicalSignatureKaposiKovacsDisplayedComputedProductOrigin
import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsNativeComputedProductCut

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedProductApplyExample

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term SectionAt MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck kernel_reflexivity)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def terminalMap (X : Context.{0}) : Map X PresheafNat.terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def naturals (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex (terminalMap X)

private def numeral (X : Context.{0}) (n : Nat) : Argument (naturals X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := ⟨fun X _ => some (naturals X), fun X n => some ⟨naturals X, numeral X n⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

private def A : Term base russellUniverse.{0} := Term.named (naturals base).classify
private abbrev bind := Binder.codes A.name

private def nativeScope (method : Value base) : Scope.{0} :=
  ⟨base, base, Map.identityMap _, [method, .core (.code A)]⟩

private abbrev prototype := nativeScope (.core (.code A))
private abbrev origin := prototype.underMotive bind
private abbrev external := naturals base
private abbrev extension := origin.underExternal external

private def shiftTerm {X Y : Context.{0}} (change : Map X Y) (term : Term Y russellUniverse.{0}) :
    Term X russellUniverse.{0} :=
  ⟨change.thenMap term.name, .substitute term.expr (.named change)⟩

private def leaf : Term extension.total russellUniverse.{0} :=
  shiftTerm (sourceDomain origin external).family.projection (shiftTerm bind.forget A)

private def product : Product origin.total := smallProduct (scope := origin) (domain := external) leaf

private theorem leaf_classified : leaf.name = (naturals extension.total).classify := by
  let change := (sourceDomain origin external).family.projection.thenMap bind.forget
  have fitted : (naturals base).reindex change = naturals extension.total :=
    PresheafNat.fibrantNat.reindex_compose (terminalMap base) change
  exact (classify_change (naturals base) change).symm.trans (congrArg Fibrant.classify fitted)

private def nativeLeaf : MemberAt leaf.name :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals extension.total)).symm.trans
    (congrArg Russell.decodeFibrant leaf_classified.symm)))
      (show SectionAt (naturals extension.total) from ⟨(numeral extension.total 0).term, fun _ => rfl⟩)

private def productSection :
    SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
  ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family nativeLeaf.term.name
    nativeLeaf.atParameter), fun _ => rfl⟩

private def openedMember : MemberAt product.form.name := cast (congrArg SectionAt product.form_decodes.symm) productSection
private abbrev methodType := bind.refl.thenMap product.form.name

private def method : MemberAt methodType :=
  SignatureLexical.member bind.refl product.form.name (bind.refl.thenMap openedMember.term.name)
    (fun point => openedMember.atParameter (bind.refl.apply point))

abbrev scope := nativeScope (.core (.member methodType method))

def motiveSource : RawTerm := .infinitaryProduct 7 (.variable 3)
def functionSource : RawTerm := .codeJ (.variable 1) motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1))
def applicationSource : RawTerm := .infinitaryApply functionSource 4

private theorem start_reads : RawTerm.code host scope (.variable 1) = some A := rfl

private theorem body_reads :
    RawTerm.code host ((scope.underMotive bind).underExternal external) (.variable 3) = some leaf := rfl

private theorem motive_reads :
    RawTerm.code host (scope.underMotive bind) motiveSource = some product.form := by
  have exactDomain : host.external.type (scope.underMotive bind).base 7 = some external := rfl
  have accepted := (RawTerm.infinitary_product_iff host (scope.underMotive bind) 7 (.variable 3) _).mpr
    ⟨external, exactDomain, leaf, body_reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

private abbrev rawStart : Synthesized base := .code A
private abbrev rawMethod : Synthesized base := .member methodType method

private theorem premises_present : Nonempty (BasedRead host scope bind motiveSource (.variable 0)) := by
  have premise : SignatureSurface.Binding.MethodPremise host.identity bind product.form rawMethod := rfl
  obtain ⟨⟨data, inferred, converted⟩, constructed⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity bind product.form rawMethod).mpr premise
  exact ⟨⟨product.form, motive_reads, rawMethod, rfl, data, inferred, converted, constructed⟩⟩

private def premises := Classical.choice premises_present
private abbrev argumentIdentity := SignatureIdentityCompiler.CodeIdentity.reflexive A.name
private abbrev argumentProof := SignatureIdentityCompiler.CodeIdentity.refl A.name

private def rawProof : Synthesized base :=
  .codePath argumentIdentity ⟨Term.named argumentProof, fun _ => rfl⟩

private theorem proof_reads :
    (RawTerm.elaborate host scope (.codeRefl (.variable 1))).bind Value.eraseCore = some rawProof := by
  rfl

private theorem native_call_present :
    (kernelCheck host.identity rawStart rfl premises.data premises.body premises.converted rawStart rawProof).isSome := by
  obtain ⟨conv, hc⟩ := (host.identity.conversion_exists A.name A.name).mpr rfl
  unfold kernelCheck
  change ((host.identity.conversion A.name A.name).bind fun lower =>
    (host.identity.conversion A.name A.name).bind fun upper => some (_ : KernelResult premises.data)).isSome
  rw [hc, Option.bind_some, Option.bind_some]
  rfl

def kernel : JRead host scope rawStart motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1)) :=
  ⟨bind, rfl, premises, rawStart, rfl, rawProof, proof_reads, Option.get _ native_call_present, (Option.some_get native_call_present).symm⟩

def computed : CoreRead host scope functionSource := CoreRead.codeJ start_reads kernel

/-- The native checker actually evaluates the written universe J. -/
theorem function_native :
    RawTerm.elaborate host scope functionSource = some (.core (.member computed.code computed.member)) :=
  computed.checked

def recovered : RecoveredProduct host scope functionSource :=
  ⟨computed, ofCodeJ start_reads kernel⟩

theorem recovered_native : recoverFromSource host scope functionSource = some recovered :=
  recoverFromSource_codeJ_replays host scope start_reads kernel

theorem missing_current_head : host.smallProduct scope.total computed.code = none := rfl

theorem retained_reflexive_substitution : recovered.2.substitution = bind.refl := by
  have fixed := kernel_reflexivity host.identity rawStart kernel.inferred premises.data premises.body premises.converted
    (show SignatureSurface.Binding.reflectReflexivity rawStart = some rawProof from rfl) kernel.kernelAt
  exact congrArg (fun args : Arguments bind => args.identity) fixed

private theorem native_domain_aligned : external.reindex scope.parameters =
    recovered.2.product.domain.reindex recovered.2.substitution := by
  have selectedDomain : (productOfJ kernel).external = external :=
    Option.some.inj ((productOfJ kernel).externalRead.symm.trans rfl)
  have domainEq : recovered.2.product.domain = external.reindex (scope.underMotive bind).parameters :=
    congrArg (fun chosen : Fibrant.{1,0} base => chosen.reindex (scope.underMotive bind).parameters) selectedDomain
  have parameters : bind.refl.thenMap (scope.underMotive bind).parameters = scope.parameters :=
    Map.equal_of_apply_eq fun entry => bind.refl_over entry
  exact ((congrArg external.reindex parameters.symm).trans
    (external.reindex_compose (scope.underMotive bind).parameters bind.refl).symm).trans
    (by rw [domainEq, retained_reflexive_substitution]; rfl)

def selectedArgument : Argument (recovered.2.product.domain.reindex recovered.2.substitution) :=
  native_domain_aligned ▸ ExternalTheory.pullArgument scope.parameters (numeral base 4)

abbrev resultCode := recovered.2.resultCode selectedArgument
abbrev resultMember := recovered.2.resultMember selectedArgument

theorem residual_cut_reads :
    cutFromSource host scope functionSource 4 = some (.core (.member resultCode resultMember)) :=
  cutFromSource_recovered host scope recovered_native missing_current_head (numeral base 4) rfl native_domain_aligned


/-- The direct native checker executes the recovered cut without a current product-head entry. -/
theorem native_application_reads :
    RawTerm.elaborate host scope applicationSource = some (.core (.member resultCode resultMember)) :=
  elaborate_infinitary_apply_recovered host scope recovered_native missing_current_head (numeral base 4) rfl native_domain_aligned


private theorem recovered_body_name :
    recovered.2.product.body.name = recovered.2.product.domain.family.projection.thenMap (bind.forget.thenMap A.name) := by
  let formed := productOfJ kernel
  let sourceDomain := formed.external.reindex (scope.underMotive bind).parameters
  let exactBody := shiftTerm sourceDomain.family.projection (shiftTerm bind.forget A)
  have checks : RawTerm.code host ((scope.underMotive bind).underExternal formed.external) (.variable 3) = some exactBody := rfl
  exact congrArg Term.name (Option.some.inj (formed.bodyRead.symm.trans checks))

/-- The native application returns the code of the variable occurring
    in the actual small-product motive. -/
theorem native_application_returns_inherited :
    resultCode = A.name := by
  let projector := recovered.2.product.domain.family.reindexFamilyMap recovered.2.substitution
  have throughArgument : (selectedArgument.term.name.thenMap projector.value).thenMap
      recovered.2.product.domain.family.projection = recovered.2.substitution := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (projector.over (selectedArgument.term.name.apply point)).trans
      (congrArg recovered.2.substitution.apply (selectedArgument.over point))
  have specialized : recovered.2.substitution.thenMap (bind.forget.thenMap A.name) = A.name := by
    rw [retained_reflexive_substitution]
    exact Map.equal_of_apply_eq (fun point => congrArg A.name.apply (bind.refl_over point))
  exact (congrArg (selectedArgument.term.name.thenMap projector.value).thenMap recovered_body_name).trans
    ((congrArg (fun map => map.thenMap (bind.forget.thenMap A.name)) throughArgument).trans specialized)

open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply compile)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedDisplay openedErase)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (PathInput Checked methodCode method_code_evaluates readJ read_j_replays)
open SignatureKaposiKovacsDisplayedVaryingJ
  (displayedPointed promoteWitness universalPredicates evaluateUniversal evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening_square motiveParameter)
open SignatureKaposiKovacsDisplayedExternal (arguments retain liftMap)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)

private theorem natural_code {X Y : Context.{0}} (map : Map Y X) :
    map.thenMap (naturals X).classify = (naturals Y).classify :=
  (classify_change (naturals X) map).symm.trans
    (congrArg Fibrant.classify (PresheafNat.fibrantNat.reindex_compose (terminalMap X) map))

private def plainWitness {X : Context.{0}} (code : Map X russellUniverse.{0}) : CodeWitness code :=
  abstractWitness code (naturals (Russell.decodeFibrant code).family.total).classify

private theorem plain_witness_values {X Q : Context.{0}} (code : Map X russellUniverse.{0}) (parameter : Map Q X)
    (value : Map Q Russell.decoded.{0}.total) (fits : value.thenMap Russell.decoded.projection = parameter.thenMap code) :
    (plainWitness code).apply parameter value fits = (naturals Q).classify := by
  let lift := Russell.decoded.reindexLift code
  let selected := liftMap lift parameter value (fun point => congrArg (fun m => m.apply point) fits)
  have selectedAt : selected.thenMap (Russell.decodeFibrant code).family.projection = parameter :=
    Map.equal_of_apply_eq fun point => lift.lift_parameter (parameter.apply point) (value.apply point)
      (congrArg (fun m => m.apply point) fits)
  have reads : selected.thenMap (Russell.decoded.reindexFamilyMap code).value = value :=
    Map.equal_of_apply_eq fun point => lift.lift_value (parameter.apply point) (value.apply point)
      (congrArg (fun m => m.apply point) fits)
  let witness := plainWitness code
  have replay := abstractWitness_apply code (naturals (Russell.decodeFibrant code).family.total).classify
    parameter selected selectedAt
  have substituted := predicate_agreement witness witness parameter parameter value
    (selected.thenMap (Russell.decoded.reindexFamilyMap code).value) rfl reads.symm fits
    (congrArg (fun m => m.thenMap code) selectedAt)
  exact substituted.trans (replay.trans (natural_code selected))

private abbrev erase : Map base scope.total := Map.identityMap _

private def startCode : CheckedCode host erase (.variable 1) := ⟨A, start_reads, plainWitness A.name⟩

private abbrev shown := openedDisplay startCode
private abbrev shownErase := openedErase startCode
private abbrev shownScope := openedScope startCode

private def inMotive : CheckedCode host shownErase (.variable 3) :=
  startCode.weaken (ScopeWeakening.motive scope bind) (motiveParameter startCode) (opening_square startCode)

private abbrev shownArguments := arguments shownScope external shownErase
private abbrev leafErase := (retain shownScope external shownErase).value

private theorem leaf_square :
    shownArguments.family.projection.thenMap shownErase =
      leafErase.thenMap (ScopeWeakening.external shownScope external).map :=
  (Map.equal_of_apply_eq (retain shownScope external shownErase).over).symm

private def checkedLeaf : CheckedCode host (scope := shownScope.underExternal external) leafErase (.variable 3) :=
  inMotive.weaken (ScopeWeakening.external shownScope external) shownArguments.family.projection leaf_square

private theorem product_domain_reads : host.external.type shownScope.base 7 = some external := rfl

def checkedMotive : CheckedCode host shownErase motiveSource :=
  compile shownErase product_domain_reads checkedLeaf

private theorem checked_motive_code : checkedMotive.code = product.form :=
  Option.some.inj (checkedMotive.checked.symm.trans motive_reads)

private abbrev original := smallProduct (scope := shownScope) (domain := external) checkedLeaf.code

private theorem original_code : original.form.name = product.form.name :=
  congrArg Term.name checked_motive_code

open SignatureKaposiKovacsDisplayedInfinitaryCodes (FunctionContext bodyPredicateCode bodyPredicate evaluation display displayedCode)

private theorem checked_leaf_is_flat {Q : Context.{0}}
    (parameter : Map Q shownArguments.family.total) (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection =
      parameter.thenMap (leafErase.thenMap checkedLeaf.code.name)) :
    checkedLeaf.witness.apply parameter value fits = (naturals Q).classify := by
  let ref := shownArguments.family.projection.thenMap (motiveParameter startCode)
  let origin := parameter.thenMap ref
  have code : leafErase.thenMap checkedLeaf.code.name = ref.thenMap A.name :=
    checkedLeaf.witness.over.symm.trans (congrArg ref.thenMap startCode.witness.over)
  have atOrigin : value.thenMap Russell.decoded.projection = origin.thenMap A.name :=
    fits.trans (congrArg parameter.thenMap code)
  have matched : PredicateAt.ofWitness checkedLeaf.witness parameter = PredicateAt.ofWitness startCode.witness origin := rfl
  exact (predicate_agreement checkedLeaf.witness startCode.witness parameter origin value value matched rfl fits atOrigin).trans
    (plain_witness_values A.name origin value atOrigin)

private theorem checked_body_is_flat :
    bodyPredicateCode shownErase external checkedLeaf.code checkedLeaf.witness =
      (naturals (SignatureKaposiKovacsDisplayedInfinitaryCodes.BodyContext shownErase external checkedLeaf.code)).classify :=
  checked_leaf_is_flat _ _ _

private abbrev displayBodySite :=
  SignatureKaposiKovacsDisplayedInfinitaryCodes.BodyContext shownErase external checkedLeaf.code

private abbrev displayBody := bodyPredicate shownErase external checkedLeaf.code checkedLeaf.witness

private def displayBodyMember : SectionAt displayBody :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals displayBodySite)).symm.trans
    (congrArg Russell.decodeFibrant checked_body_is_flat.symm)))
    (show SectionAt (naturals displayBodySite) from ⟨(numeral displayBodySite 0).term, fun _ => rfl⟩)

private abbrev displayFamily := display shownErase external checkedLeaf.code checkedLeaf.witness
private abbrev displayLabel := displayedCode shownErase external checkedLeaf.code checkedLeaf.witness

private def fullDisplayMember : MemberAt displayLabel :=
  cast (congrArg SectionAt (Russell.decodeFibrant_classify displayFamily).symm)
    (show SectionAt displayFamily from
      ⟨Term.named ((evaluation shownErase external checkedLeaf.code).abstractSmallSection
        displayBody displayBodyMember.term.name displayBodyMember.atParameter), fun _ => rfl⟩)

open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)


variable {X : Context.{0}} (code : Map X russellUniverse.{0}) (label : Map X russellUniverse.{0})

private def labelWitness : CodeWitness code :=
  abstractWitness code ((Russell.decodeFibrant code).family.projection.thenMap label)

private abbrev labelDomain (member : MemberAt code) :=
  Reading.coreDomain (current := Scope.empty X) (erase := Map.identityMap X) (Term.named code) (labelWitness code label) member

private theorem label_native (member : MemberAt code) :
    (labelDomain code label member).universal = member.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value := by
  show (member.term.name.thenMap (SignatureLexical.decodedMap (Map.identityMap X) code).value).thenMap
      (Russell.decoded.reindexFamilyMap code).value = _
  exact congrArg member.term.name.thenMap (realizedMember_universal (Map.identityMap X) code)

private theorem label_witness_at (member : MemberAt code) : (labelDomain code label member).codeAt = label := by
  let core := labelDomain code label member
  let projection := (Russell.decodeFibrant code).family.projection
  let value := member.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value
  have parameter : member.term.name.thenMap projection = Map.identityMap X :=
    Map.equal_of_apply_eq member.atParameter
  have seen := predicate_agreement (labelWitness code label) (labelWitness code label) (Map.identityMap X) (Map.identityMap X)
    core.universal value rfl (label_native code label member) core.universal_over
    (congrArg (fun map => map.thenMap code) parameter)
  have chosen := abstractWitness_apply code (projection.thenMap label)
    (Map.identityMap X) member.term.name parameter
  exact seen.trans (chosen.trans (congrArg (fun map => map.thenMap label) parameter))

section Method

variable {host : Host.{0}} {scope : Scope.{0}} {source : RawTerm}
  (native : CoreRead host scope source) (displayLabel : Map scope.total russellUniverse.{0})
  (selected : MemberAt displayLabel)

private def selectedDisplay : MemberAt (labelDomain native.code displayLabel native.member).codeAt :=
  (label_witness_at native.code displayLabel native.member).symm ▸ selected

private theorem display_projects :
    (selectedDisplay native displayLabel selected).term.name.thenMap
      (labelDomain native.code displayLabel native.member).family.projection = Map.identityMap scope.total :=
  Map.equal_of_apply_eq (selectedDisplay native displayLabel selected).atParameter

/-- Package a semantic core member with an actual displayed section
    of its selected predicate at the same parameters. -/
private def readMethod : Reading host (Map.identityMap scope.total) source :=
  native.withDisplay (erase := Map.identityMap scope.total) (labelWitness native.code displayLabel)
    (selectedDisplay native displayLabel selected).term.name (display_projects native displayLabel selected)

private theorem read_method_label : (readMethod native displayLabel selected).displayedCode = displayLabel :=
  (congrArg (fun here => here.thenMap (labelDomain native.code displayLabel native.member).codeAt)
    (display_projects native displayLabel selected)).trans (label_witness_at native.code displayLabel native.member)

private theorem read_method_native :
    (readMethod native displayLabel selected).universal =
      native.member.term.name.thenMap (Russell.decoded.reindexFamilyMap native.code).value :=
  (congrArg (fun map => map.thenMap (labelDomain native.code displayLabel native.member).universal)
    (display_projects native displayLabel selected)).trans (label_native native.code displayLabel native.member)

end Method

private def actualOpened : MemberAt original.form.name := original_code.symm ▸ openedMember

private def shownNativeFunction : Map shown (FunctionContext shownErase external checkedLeaf.code) :=
  (SignatureLexical.member shownErase original.form.name (shownErase.thenMap actualOpened.term.name)
    (fun point => actualOpened.atParameter (shownErase.apply point))).term.name

private abbrev reflexiveDisplay := (displayedPointed startCode).reflexivity

private def methodSite : Map base (FunctionContext shownErase external checkedLeaf.code) :=
  reflexiveDisplay.thenMap shownNativeFunction

private def methodDisplayLabel : Map base russellUniverse.{0} := methodSite.thenMap displayLabel

private def selectedDisplayMethod : MemberAt methodDisplayLabel :=
  SignatureLexical.member methodSite displayLabel (methodSite.thenMap fullDisplayMember.term.name)
    (fun point => fullDisplayMember.atParameter (methodSite.apply point))

private def rawMethodReading : CoreRead host scope (.variable 0) := ⟨methodType, method, rfl⟩

def displayedMethod : Reading host (current := scope) erase (.variable 0) :=
  readMethod rawMethodReading methodDisplayLabel selectedDisplayMethod

private theorem displayed_method_label : displayedMethod.displayedCode = methodDisplayLabel :=
  read_method_label rawMethodReading methodDisplayLabel selectedDisplayMethod

private theorem displayed_method_native :
    displayedMethod.universal = method.term.name.thenMap (Russell.decoded.reindexFamilyMap methodType).value :=
  read_method_native rawMethodReading methodDisplayLabel selectedDisplayMethod

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (transported_member_read member_universe_chart erase_reflexive)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (functionParameter productCode)

private theorem shown_native_at :
    shownNativeFunction.thenMap (functionParameter shownErase external checkedLeaf.code) =
      Map.identityMap shown :=
  let viewed := SignatureLexical.member shownErase original.form.name (shownErase.thenMap actualOpened.term.name)
    (fun point => actualOpened.atParameter (shownErase.apply point))
  Map.equal_of_apply_eq viewed.atParameter

private theorem method_site_at :
    methodSite.thenMap (functionParameter shownErase external checkedLeaf.code) = reflexiveDisplay :=
  congrArg reflexiveDisplay.thenMap shown_native_at

private abbrev nativeChart := (Russell.decoded.reindexFamilyMap product.form.name).value
private abbrev openedChart := (Russell.decoded.reindexFamilyMap original.form.name).value
private abbrev shownChart := (Russell.decoded.reindexFamilyMap (productCode shownErase external checkedLeaf.code)).value

private theorem shown_function_reads :
    shownNativeFunction.thenMap shownChart = shownErase.thenMap (actualOpened.term.name.thenMap openedChart) :=
  member_universe_chart shownErase original.form.name (shownErase.thenMap actualOpened.term.name)
    (fun point => actualOpened.atParameter (shownErase.apply point))

private theorem method_replayed_chart :
    method.term.name.thenMap (Russell.decoded.reindexFamilyMap methodType).value =
      bind.refl.thenMap (openedMember.term.name.thenMap nativeChart) :=
  member_universe_chart bind.refl product.form.name (bind.refl.thenMap openedMember.term.name)
    (fun point => openedMember.atParameter (bind.refl.apply point))

private theorem projected_native_chart :
    actualOpened.term.name.thenMap openedChart = openedMember.term.name.thenMap nativeChart :=
  transported_member_read original_code.symm openedMember

private theorem reflected_reads :
    reflexiveDisplay.thenMap shownErase = bind.refl :=
  erase_reflexive startCode

private theorem method_site_reads :
    methodSite.thenMap shownChart = displayedMethod.universal :=
  calc
    _ = (reflexiveDisplay.thenMap shownErase).thenMap (actualOpened.term.name.thenMap openedChart) :=
      congrArg reflexiveDisplay.thenMap shown_function_reads
    _ = (reflexiveDisplay.thenMap shownErase).thenMap (openedMember.term.name.thenMap nativeChart) :=
      congrArg (reflexiveDisplay.thenMap shownErase).thenMap projected_native_chart
    _ = bind.refl.thenMap (openedMember.term.name.thenMap nativeChart) :=
      congrArg (fun map => map.thenMap (openedMember.term.name.thenMap nativeChart)) reflected_reads
    _ = method.term.name.thenMap (Russell.decoded.reindexFamilyMap methodType).value := method_replayed_chart.symm
    _ = displayedMethod.universal := displayed_method_native.symm

private theorem method_predicate :
    displayedMethod.displayedCode = methodCode startCode checkedMotive premises := by
  let chosen := displayedMethod.universal
  let originalValue := methodSite.thenMap (Russell.decoded.reindexFamilyMap (productCode shownErase external checkedLeaf.code)).value
  let valueFits : originalValue.thenMap Russell.decoded.projection =
      reflexiveDisplay.thenMap (shownErase.thenMap checkedMotive.code.name) :=
    congrArg (fun map => map.thenMap (shownErase.thenMap checkedMotive.code.name)) method_site_at
  have finalFits : chosen.thenMap Russell.decoded.projection =
      reflexiveDisplay.thenMap (shownErase.thenMap checkedMotive.code.name) :=
    (congrArg (fun map => map.thenMap Russell.decoded.projection) method_site_reads.symm).trans valueFits
  have read := (method_code_evaluates startCode checkedMotive displayedMethod premises).trans
    (evaluateUniversal_promote checkedMotive.witness reflexiveDisplay chosen finalFits)
  have same := predicate_agreement checkedMotive.witness checkedMotive.witness reflexiveDisplay reflexiveDisplay
    chosen originalValue rfl method_site_reads.symm finalFits valueFits
  have evaluated := abstractWitness_apply (shownErase.thenMap checkedMotive.code.name)
    displayLabel reflexiveDisplay methodSite method_site_at
  exact displayed_method_label.trans ((read.trans (same.trans evaluated)).symm)

def checked : Checked startCode checkedMotive displayedMethod := ⟨premises, method_predicate⟩

open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCode_variable readMember_variable readCode_infinitaryProduct_succ readMember_codeJ_succ)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (read_reflexive_path_replays readReflexivePath)

private def nativePath : PathInput startCode startCode (.codeRefl (.variable 1)) :=
  PathInput.reflexive startCode rfl

def call : Checked.JCall checked startCode nativePath := ⟨kernel.result, kernel.kernelAt⟩

private theorem exact_call :
    checked.readJCall startCode nativePath = some call := by
  unfold Checked.readJCall
  erw [Option.attach_eq_some _ ⟨kernel.result, kernel.kernelAt⟩]
  rfl

/-- The native and displayed eliminators choose the very same result. -/
theorem exact_displayed_function :
    readJ startCode checkedMotive displayedMethod startCode nativePath = some call.reading := by
  rw [read_j_replays startCode checkedMotive displayedMethod startCode nativePath checked]
  unfold Checked.readJ
  rw [exact_call]
  rfl

def reader : Reader host (scope := scope) erase where
  environment := ⟨fun
    | 1 => some startCode
    | _ => none, fun _ => none⟩
  roots := fun _ => none
  members
    | .variable 0 => some displayedMethod
    | _ => none
  paths := fun _ => none

private abbrev opened := reader.openCode startCode
private abbrev pulled := opened.openExternal external

private theorem opened_local : opened.environment.locals 3 = some inMotive := by
  have moved := reader.environment.locals.weaken_lookup (ScopeWeakening.motive scope bind)
    (motiveParameter startCode) (opening_square startCode) 1
  have found : reader.environment.locals 1 = some startCode := rfl
  -- The lexical query is the original index plus the two actual motive slots.
  exact (moved.trans (congrArg (fun read => read.map (fun code =>
    code.weaken (ScopeWeakening.motive scope bind) (motiveParameter startCode) (opening_square startCode))) found))

private theorem pulled_source : pulled.codes (.variable 3) = some checkedLeaf := by
  have moved := opened.environment.locals.weaken_lookup (ScopeWeakening.external shownScope external)
    shownArguments.family.projection leaf_square 3
  rw [opened_local] at moved
  have selected : pulled.environment.locals 3 = some checkedLeaf := moved
  simp only [Reader.codes, selected, Option.orElse_some]

theorem scoped_motive_reads (depth : Nat) : readCode (depth+1) opened motiveSource = some checkedMotive :=
  readCode_infinitaryProduct_succ opened depth product_domain_reads
    (readCode_variable pulled depth 3 pulled_source)

/-- The actual recursive scope evaluator rechecks the small-product
motive and computes its J result. -/
theorem scoped_function_reads (depth : Nat) :
    readMember (depth + 1 + 1) reader functionSource = some call.reading := by
  have annotation := readCode_variable reader (depth+1+1) 1 (value := startCode) rfl
  have methodRead := readMember_variable reader (depth+1+1) 0 (value := displayedMethod) rfl rfl
  refine readMember_codeJ_succ reader (depth+1) annotation methodRead annotation (scoped_motive_reads depth) ?_
    exact_displayed_function
  have pathRead : readReflexivePath startCode startCode (.codeRefl (.variable 1)) = some nativePath :=
    read_reflexive_path_replays (domain := startCode) rfl
  rw [pathRead]
  rfl

open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin openedCodeProduct codeJ_productResidual retained_native_universal)

private abbrev originalProduct := openedCodeProduct startCode product_domain_reads checkedLeaf
private abbrev displayResidual := codeJ_productResidual startCode displayedMethod product_domain_reads checkedLeaf
  checked startCode nativePath call
private abbrev selection := displayResidual.selection

private def exactFormation : Formation host (scope.underMotive bind) 7 (.variable 3) premises.code :=
  ⟨external, product_domain_reads, checkedLeaf.code, checkedLeaf.checked,
    Option.some.inj (checkedMotive.checked.symm.trans premises.codeAt)⟩

private theorem same_formation {written : Term (scope.underMotive bind).total russellUniverse.{0}}
    (first next : Formation host (scope.underMotive bind) 7 (.variable 3) written) :
    first = next := by
  rcases first with ⟨old, oldRead, body, bodyRead, form⟩
  rcases next with ⟨fresh, freshRead, result, resultRead, checkedName⟩
  have same : old = fresh := Option.some.inj (oldRead.symm.trans freshRead)
  cases same
  have sameBody : body = result := Option.some.inj (bodyRead.symm.trans resultRead)
  cases sameBody
  rfl

private def exactRawResidual : NativeProductResidual computed :=
  ofJReadFromFormation kernel computed rfl exactFormation

private theorem residual_exact : recovered.2 = exactRawResidual :=
  congrArg (ofJReadFromFormation kernel computed rfl) (same_formation (productOfJ kernel) exactFormation)

private def cutFromFrame : RecoveredProduct host scope functionSource :=
  ⟨computed, exactRawResidual⟩

private theorem actual_frame_recovery : recoverFromSource host scope functionSource = some cutFromFrame :=
  recovered_native.trans (congrArg (fun plan => some (⟨computed, plan⟩ : RecoveredProduct host scope functionSource)) residual_exact)

private theorem frame_domain_aligned :
    external.reindex scope.parameters = original.domain.reindex displayResidual.native := by
  have chosen : original.domain.reindex displayResidual.native =
      recovered.2.product.domain.reindex recovered.2.substitution :=
    (congrArg (fun plan : NativeProductResidual computed => plan.product.domain.reindex plan.substitution) residual_exact).symm
  exact native_domain_aligned.trans chosen.symm

private def actualArgument : Argument (original.domain.reindex displayResidual.native) :=
  frame_domain_aligned ▸ ExternalTheory.pullArgument scope.parameters (numeral base 4)

private abbrev applicationName := exactRawResidual.resultCode actualArgument

private def applicationValue : MemberAt applicationName :=
  original.applyAlong displayResidual.native displayResidual.originalMember actualArgument

private theorem opened_application_native :
    RawTerm.elaborate host scope applicationSource = some (.core (.member applicationName applicationValue)) :=
  elaborate_infinitary_apply_recovered host scope actual_frame_recovery missing_current_head (numeral base 4) rfl frame_domain_aligned


universe v w

private theorem sigma_payload {A : Type v} {F : A → Type w} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem argument_cast_payload {X : Context.{v}} {before next : Fibrant.{v+1,v} X}
    (same : before = next) (argument : Argument before) {d : Nat} (point : X.At d) :
    HEq ((show Argument next from same ▸ argument).term.name.apply point).2 (argument.term.name.apply point).2 := by
  cases same
  rfl

/-- A section pulled in one step and transported along the exact
    reindexing equation projects to the section pulled in two steps. -/
private theorem pullArgument_compose_projects {X Y Z : Context.{v}} {family : Fibrant.{v+1,v} X}
    (prior : Map Y X) (change : Map Z Y) (current : Map Z X)
    (aligned : change.thenMap prior = current) (argument : Argument family) :
    let same := (congrArg family.reindex aligned.symm).trans (family.reindex_compose prior change).symm
    let after : Argument ((family.reindex prior).reindex change) :=
      same ▸ ExternalTheory.pullArgument current argument
    after.term.name.thenMap ((family.reindex prior).family.reindexFamilyMap change).value =
      change.thenMap (ExternalTheory.pullArgument prior argument).term.name := by
  let same := (congrArg family.reindex aligned.symm).trans (family.reindex_compose prior change).symm
  let last := ExternalTheory.pullArgument current argument
  let transported : Argument ((family.reindex prior).reindex change) := same ▸ last
  let first := ExternalTheory.pullArgument prior argument
  apply Map.equal_of_apply_eq
  intro d entry
  have bottom : change.apply (transported.term.name.apply entry).1 = (first.term.name.apply (change.apply entry)).1 :=
    (congrArg change.apply (transported.over entry)).trans (first.over (change.apply entry)).symm
  have before := sigma_payload (congrArg (fun map => map.apply (change.apply entry))
    (ExternalTheory.pulledArgument_over prior argument))
  have after := sigma_payload (congrArg (fun map => map.apply entry)
    (ExternalTheory.pulledArgument_over current argument))
  have site := congrArg (fun map => map.apply entry) aligned
  have sameValue := sigma_payload (congrArg argument.term.name.apply site.symm)
  exact Sigma.ext bottom ((argument_cast_payload same last entry).trans (after.trans (sameValue.trans before.symm)))



private abbrev sourceArgumentValue := numeral base 4

private theorem frame_parameter :
    displayResidual.native.thenMap shownScope.parameters = scope.parameters := by
  change recovered.2.substitution.thenMap (scope.underMotive bind).parameters = scope.parameters
  rw [retained_reflexive_substitution]
  exact Map.equal_of_apply_eq fun entry => bind.refl_over entry

private theorem argument_original_read :
    original.originalArgument displayResidual.native actualArgument =
      displayResidual.native.thenMap (SignatureKaposiKovacsDisplayedExternal.sourceArgument shownScope external sourceArgumentValue).term.name :=
  pullArgument_compose_projects shownScope.parameters displayResidual.native scope.parameters frame_parameter sourceArgumentValue

private theorem selected_argument_read :
    (selection.bodyParameter sourceArgumentValue).thenMap (retain shownScope external shownErase).value =
      erase.thenMap (original.originalArgument displayResidual.native actualArgument) :=
  (displayResidual.argument_reads sourceArgumentValue).trans (congrArg erase.thenMap argument_original_read.symm)

private theorem selection_name_of_argument {H : Host.{0}} {current : Scope.{0}} {P : Context.{0}}
    {over : Map P current.total} {source : RawTerm}
    (origin : ProductOrigin H) (selection : ProductOrigin.Selection origin over source)
    (externalArgument : Argument origin.domain)
    (native : Map current.total (origin.scope.underExternal origin.domain).total)
    (reads : (selection.bodyParameter externalArgument).thenMap (retain origin.scope origin.domain origin.over).value =
      over.thenMap native) :
    selection.resultName externalArgument = over.thenMap (native.thenMap origin.body.code.name) :=
  congrArg (fun map => map.thenMap origin.body.code.name) reads

private theorem result_aligns :
    selection.resultName sourceArgumentValue = erase.thenMap applicationName :=
  selection_name_of_argument originalProduct selection sourceArgumentValue
    (original.originalArgument displayResidual.native actualArgument) selected_argument_read

private theorem result_agrees :
    selection.bodyValue sourceArgumentValue =
      (selection.resultDomain sourceArgumentValue applicationValue result_aligns).universal :=
  retained_native_universal shownErase external checkedLeaf.code checkedLeaf.witness selection.value selection.displayed
    sourceArgumentValue erase displayResidual.native displayResidual.originalMember actualArgument
    selected_argument_read displayResidual.function_reads

/-- The displayed application is computed by the actual recovered
    product, at the external numeral with no current head. -/
def displayedApplication : Reading host (current := scope) erase applicationSource :=
  selection.result sourceArgumentValue applicationValue result_aligns opened_application_native result_agrees

theorem displayed_application_reads :
    selection.readApplication 4 = some displayedApplication :=
  selection.readApplication_replays sourceArgumentValue rfl applicationValue opened_application_native result_aligns result_agrees

open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader evaluateRecovered readMember readMember_infinitaryApply_computed)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath read_reflexive_path_replays)


private theorem recovered_start (depth : Nat) :
    (evaluateRecovered depth reader (.variable 1)).bind Readback.asCode = some startCode := by
  cases depth <;> rfl

private theorem recovered_method (depth : Nat) :
    (evaluateRecovered depth reader (.variable 0)).bind Readback.asMember = some displayedMethod := by
  cases depth <;> rfl

private theorem recovered_body (depth : Nat) :
    (evaluateRecovered depth pulled (.variable 3)).bind Readback.asCode = some checkedLeaf := by
  cases depth <;>
    change ((((pulled.codes (.variable 3)).map Readback.code).orElse (fun _ =>
      (pulled.members (.variable 3)).map Readback.member)).orElse (fun _ =>
      (pulled.roots 3).map Readback.stage)).bind Readback.asCode = _ <;>
    rw [pulled_source] <;> rfl

private theorem prior_declines :
    reader.readInfinitaryApplication call.reading 4 = none :=
  rfl

theorem computed_displayed_cut :
    reader.readComputedApplication
      (fun opened written => evaluateRecovered (sizeOf functionSource) opened written) call.reading 4 =
        some displayedApplication := by
  let depth := sizeOf functionSource
  have replay := reader.readComputedCodeApplication_replays
    (fun opened written => evaluateRecovered depth opened written)
    (argument := 4) (recovered_start depth) (recovered_method depth) (recovered_start depth)
    (by
      have direct : readReflexivePath startCode startCode (.codeRefl (.variable 1)) = some nativePath :=
        read_reflexive_path_replays (domain := startCode) rfl
      rw [direct]
      rfl)
    product_domain_reads (recovered_body depth) checked call exact_call
  exact replay.trans displayed_application_reads

/-- The default scoped reader computes and applies the native J-produced
    product, retaining the precise displayed value at numeral four. -/
theorem scoped_application_reads (depth : Nat) :
    readMember (depth+1+1) reader applicationSource = some displayedApplication :=
  readMember_infinitaryApply_computed reader _ (scoped_function_reads depth) prior_declines rfl rfl computed_displayed_cut
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedProductApplyExample
