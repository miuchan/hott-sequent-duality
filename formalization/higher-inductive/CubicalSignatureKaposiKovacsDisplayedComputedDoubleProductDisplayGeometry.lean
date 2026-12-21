import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample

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

theorem natural_code {X Y : Context.{0}} (map : Map Y X) :
    map.thenMap (naturals X).classify = (naturals Y).classify :=
  (classify_change (naturals X) map).symm.trans
    (congrArg Fibrant.classify (PresheafNat.fibrantNat.reindex_compose (terminalMap X) map))

def plainWitness {X : Context.{0}} (code : Map X russellUniverse.{0}) : CodeWitness code :=
  abstractWitness code (naturals (Russell.decodeFibrant code).family.total).classify

theorem plain_witness_values {X Q : Context.{0}} (code : Map X russellUniverse.{0}) (parameter : Map Q X)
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

abbrev erase : Map base scope.total := Map.identityMap _

def startCode : CheckedCode host erase (.variable 1) := ⟨A, start_reads, plainWitness A.name⟩

abbrev shown := openedDisplay startCode
abbrev shownErase := openedErase startCode
abbrev shownScope := openedScope startCode

def inMotive : CheckedCode host shownErase (.variable 3) :=
  startCode.weaken (ScopeWeakening.motive scope bind) (motiveParameter startCode) (opening_square startCode)

abbrev shownArguments := arguments shownScope external shownErase
abbrev leafErase := (retain shownScope external shownErase).value

theorem leaf_square :
    shownArguments.family.projection.thenMap shownErase =
      leafErase.thenMap (ScopeWeakening.external shownScope external).map :=
  (Map.equal_of_apply_eq (retain shownScope external shownErase).over).symm

def firstLeaf : CheckedCode host (scope := shownScope.underExternal external) leafErase (.variable 3) :=
  inMotive.weaken (ScopeWeakening.external shownScope external) shownArguments.family.projection leaf_square

abbrev innerScope := shownScope.underExternal external
abbrev innerArguments := arguments innerScope innerExternal leafErase
abbrev innerErase := (retain innerScope innerExternal leafErase).value

theorem inner_square :
    innerArguments.family.projection.thenMap leafErase =
      innerErase.thenMap (ScopeWeakening.external innerScope innerExternal).map :=
  (Map.equal_of_apply_eq (retain innerScope innerExternal leafErase).over).symm

def checkedTerminal : CheckedCode host (scope := innerScope.underExternal innerExternal) innerErase (.variable 3) :=
  firstLeaf.weaken (ScopeWeakening.external innerScope innerExternal) innerArguments.family.projection inner_square

theorem inner_domain_reads : host.external.type innerScope.base 8 = some innerExternal := rfl

def checkedLeaf : CheckedCode host (scope := innerScope) leafErase innerSource :=
  compile (scope := innerScope) leafErase inner_domain_reads checkedTerminal

theorem product_domain_reads : host.external.type shownScope.base 7 = some external := rfl

def checkedMotive : CheckedCode host (scope := shownScope) shownErase motiveSource :=
  compile (scope := shownScope) shownErase product_domain_reads checkedLeaf

theorem checked_motive_code : checkedMotive.code = product.form :=
  Option.some.inj (checkedMotive.checked.symm.trans motive_reads)

abbrev original := smallProduct (scope := shownScope) (domain := external) checkedLeaf.code

theorem original_code : original.form.name = product.form.name :=
  congrArg Term.name checked_motive_code

open SignatureKaposiKovacsDisplayedInfinitaryCodes (FunctionContext bodyCode bodyPredicateCode bodyPredicate evaluation display displayedCode)

theorem terminal_is_flat {Q : Context.{0}}
    (parameter : Map Q innerArguments.family.total) (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection =
      parameter.thenMap (innerErase.thenMap checkedTerminal.code.name)) :
    checkedTerminal.witness.apply parameter value fits = (naturals Q).classify := by
  let ref := innerArguments.family.projection.thenMap (shownArguments.family.projection.thenMap (motiveParameter startCode))
  let origin := parameter.thenMap ref
  have code : innerErase.thenMap checkedTerminal.code.name = ref.thenMap A.name :=
    checkedTerminal.witness.over.symm.trans (congrArg ref.thenMap startCode.witness.over)
  have atOrigin : value.thenMap Russell.decoded.projection = origin.thenMap A.name :=
    fits.trans (congrArg parameter.thenMap code)
  have matched : PredicateAt.ofWitness checkedTerminal.witness parameter = PredicateAt.ofWitness startCode.witness origin := rfl
  exact (predicate_agreement checkedTerminal.witness startCode.witness parameter origin value value matched rfl fits atOrigin).trans
    (plain_witness_values A.name origin value atOrigin)

theorem inner_body_is_flat :
    bodyPredicateCode (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness =
      (naturals (SignatureKaposiKovacsDisplayedInfinitaryCodes.BodyContext (scope := innerScope) leafErase innerExternal checkedTerminal.code)).classify :=
  terminal_is_flat _ _ _

abbrev innerDisplayBodySite :=
  SignatureKaposiKovacsDisplayedInfinitaryCodes.BodyContext (scope := innerScope) leafErase innerExternal checkedTerminal.code

abbrev innerDisplayBody := bodyPredicate (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness

def innerDisplayBodyMember : SectionAt innerDisplayBody :=
  cast (congrArg SectionAt ((Russell.decodeFibrant_classify (naturals innerDisplayBodySite)).symm.trans
    (congrArg Russell.decodeFibrant inner_body_is_flat.symm)))
    (show SectionAt (naturals innerDisplayBodySite) from ⟨(numeral innerDisplayBodySite 0).term, fun _ => rfl⟩)

abbrev innerDisplayFamily := display (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness
abbrev innerDisplayLabel := displayedCode (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness

def showProduct {scope : Scope.{0}} {P : Context.{0}}
    (over : Map P scope.total) (domain : Fibrant.{1,0} scope.base)
    (body : Term (scope.underExternal domain).total russellUniverse.{0})
    (witness : CodeWitness (bodyCode over domain body))
    (member : SectionAt (bodyPredicate over domain body witness)) :
    MemberAt (displayedCode over domain body witness) :=
  let family := display over domain body witness
  cast (congrArg SectionAt (Russell.decodeFibrant_classify family).symm)
    (show SectionAt family from
      ⟨Term.named ((evaluation over domain body).abstractSmallSection (bodyPredicate over domain body witness)
        member.term.name member.atParameter), fun _ => rfl⟩)

def innerDisplayMember : MemberAt innerDisplayLabel :=
  showProduct (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness innerDisplayBodyMember
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
