import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductMethodExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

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
open SignatureKaposiKovacsDisplayedInfinitaryCodes (FunctionContext bodyPredicateCode bodyPredicate evaluation display displayedCode)

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (transported_member_read member_universe_chart erase_reflexive)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (functionParameter productCode)

private theorem member_projection {P X : Context.{0}} (over : Map P X)
    (code : Map X russellUniverse.{0}) (member : MemberAt code) :
    let selected := SignatureLexical.member over code (over.thenMap member.term.name)
      (fun point => member.atParameter (over.apply point))
    selected.term.name.thenMap (Russell.decodeFibrant (over.thenMap code)).family.projection =
      Map.identityMap P :=
  let selected := SignatureLexical.member over code (over.thenMap member.term.name)
    (fun point => member.atParameter (over.apply point))
  Map.equal_of_apply_eq selected.atParameter

theorem shown_native_at :
    shownNativeFunction.thenMap (functionParameter (scope := shownScope) shownErase external checkedLeaf.code) =
      Map.identityMap shown :=
  member_projection shownErase original.form.name actualOpened

private theorem compose_section {A B E : Context.{0}} (point : Map A B) (sectionMap : Map B E) (projection : Map E B)
    (sectionAt : sectionMap.thenMap projection = Map.identityMap B) :
    (point.thenMap sectionMap).thenMap projection = point :=
  Map.equal_of_apply_eq fun sample => congrArg (fun map => map.apply (point.apply sample)) sectionAt

theorem method_site_at :
    methodSite.thenMap (functionParameter (scope := shownScope) shownErase external checkedLeaf.code) = reflexiveDisplay :=
  compose_section reflexiveDisplay shownNativeFunction _ shown_native_at

abbrev nativeChart := (Russell.decoded.reindexFamilyMap product.form.name).value
abbrev openedChart := (Russell.decoded.reindexFamilyMap original.form.name).value
abbrev shownChart := (Russell.decoded.reindexFamilyMap (productCode (scope := shownScope) shownErase external checkedLeaf.code)).value

theorem shown_function_reads :
    shownNativeFunction.thenMap shownChart = shownErase.thenMap (actualOpened.term.name.thenMap openedChart) :=
  member_universe_chart shownErase original.form.name (shownErase.thenMap actualOpened.term.name)
    (fun point => actualOpened.atParameter (shownErase.apply point))

theorem method_replayed_chart :
    method.term.name.thenMap (Russell.decoded.reindexFamilyMap methodType).value =
      bind.refl.thenMap (openedMember.term.name.thenMap nativeChart) :=
  member_universe_chart bind.refl product.form.name (bind.refl.thenMap openedMember.term.name)
    (fun point => openedMember.atParameter (bind.refl.apply point))

theorem projected_native_chart :
    actualOpened.term.name.thenMap openedChart = openedMember.term.name.thenMap nativeChart :=
  transported_member_read original_code.symm openedMember

theorem reflected_reads :
    reflexiveDisplay.thenMap shownErase = bind.refl :=
  erase_reflexive startCode

theorem method_site_reads :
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


open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)

private theorem method_code_of_abstract {H : Host.{0}} {current : Scope.{0}} {P : Context.{0}}
    {over : Map P current.total} {domainSource bodySource methodSource : RawTerm}
    (domain : CheckedCode H over domainSource)
    (body : CheckedCode H (scope := openedScope domain) (openedErase domain) bodySource)
    (method : Reading H over methodSource)
    (native : BasedRead H current (binder domain) bodySource methodSource)
    (label : Map (Russell.decodeFibrant ((openedErase domain).thenMap body.code.name)).family.total russellUniverse.{0})
    (site : Map P (Russell.decodeFibrant ((openedErase domain).thenMap body.code.name)).family.total)
    (atSite : site.thenMap (Russell.decodeFibrant ((openedErase domain).thenMap body.code.name)).family.projection =
      (displayedPointed domain).reflexivity)
    (readValue : site.thenMap (Russell.decoded.reindexFamilyMap ((openedErase domain).thenMap body.code.name)).value =
      method.universal)
    (origin : body.witness = abstractWitness ((openedErase domain).thenMap body.code.name) label) :
    methodCode domain body native = site.thenMap label := by
  let code := (openedErase domain).thenMap body.code.name
  let parameter := (displayedPointed domain).reflexivity
  let selected := site.thenMap (Russell.decoded.reindexFamilyMap code).value
  have fitted : selected.thenMap Russell.decoded.projection = parameter.thenMap code :=
    congrArg (fun map => map.thenMap code) atSite
  have original : method.universal.thenMap Russell.decoded.projection = parameter.thenMap code :=
    (congrArg (fun map => map.thenMap Russell.decoded.projection) readValue.symm).trans fitted
  have computed := (method_code_evaluates domain body method native).trans
    (evaluateUniversal_promote body.witness parameter method.universal original)
  have read := predicate_agreement body.witness body.witness parameter parameter method.universal selected
    rfl readValue.symm original fitted
  have witness := congrArg (fun chosen => chosen.apply parameter selected fitted) origin
  exact computed.trans (read.trans (witness.trans (abstractWitness_apply code label parameter site atSite)))
theorem method_predicate :
    displayedMethod.displayedCode = methodCode startCode checkedMotive premises :=
  displayed_method_label.trans (method_code_of_abstract startCode checkedMotive displayedMethod premises
    displayLabel methodSite method_site_at method_site_reads rfl).symm

def checked : Checked startCode checkedMotive displayedMethod := ⟨premises, method_predicate⟩
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
