import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductFirstCutExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedExternal (sourceArgument smallProduct retain)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin CoreProductResidual retained_native_universal)

noncomputable section

def innerOrigin : ProductOrigin host :=
  ⟨innerScope, _, leafErase, 8, .variable 3, innerExternal, inner_domain_reads, checkedTerminal⟩

abbrev innerNative : Product innerScope.total :=
  smallProduct (scope := innerScope) (domain := innerExternal) checkedTerminal.code

abbrev innerChange := original.originalArgument displayResidual.native actualArgument

def innerResidual : CoreProductResidual displayedApplication innerOrigin where
  native := innerChange
  shown := selection.bodyParameter sourceArgumentValue
  commutes := selected_argument_read
  code_exact := rfl
  predicate_exact :=
    SignatureKaposiKovacsDisplayedInfinitaryCodes.Selection.result_selectedPredicate selection sourceArgumentValue applicationValue result_aligns opened_application_native result_agrees

private theorem inner_product_name : innerNative = innerProduct := by
  have leaf : checkedTerminal.code = terminalLeaf :=
    Option.some.inj (checkedTerminal.checked.symm.trans terminal_body_reads)
  exact congrArg (smallProduct (scope := innerScope) (domain := innerExternal)) leaf

abbrev actualInnerHead : Host.ComputedProductHead scope :=
  ⟨innerScope.total, innerNative, innerChange⟩

private theorem actual_inner_head :
    RawTerm.readComputedProduct host scope firstApplication = some actualInnerHead := by
  have accepted := congrArg (Option.map Host.ComputedProductProvenance.head) first_native_provenance
  change RawTerm.readComputedProduct host scope firstApplication = some innerHead at accepted
  have same : actualInnerHead = innerHead :=
    congrArg (fun product : Product innerScope.total => (⟨innerScope.total, product, innerChange⟩ : Host.ComputedProductHead scope))
      inner_product_name
  exact accepted.trans (congrArg some same.symm)

theorem next_domain :
    external.reindex scope.parameters = innerNative.domain.reindex innerChange :=
  (naturals_reindex scope.parameters).trans
    (((congrArg (fun (family : Fibrant.{1,0} innerScope.total) => family.reindex innerChange)
      (naturals_reindex innerScope.parameters)).trans (naturals_reindex innerChange)).symm)

def selectedInnerArgument : Argument (innerNative.domain.reindex innerChange) :=
  next_domain ▸ ExternalTheory.pullArgument scope.parameters (numeral base 6)

abbrev secondName := selectedInnerArgument.term.name.thenMap (innerNative.reindex innerChange).body.name

def secondMember : MemberAt secondName :=
  innerNative.applyAlong innerChange innerResidual.originalMember selectedInnerArgument

theorem second_native :
    RawTerm.elaborate host scope applicationSource = some (.core (.member secondName secondMember)) := by
  have miss : host.smallApplyWithOrigin scope (.core (.member applicationName applicationValue)) 6 = none :=
    (host.smallApplyWithOrigin_eq_none_iff scope _ _).mpr
      ⟨rfl, host.smallApplyAtOrigin_core scope (.member applicationName applicationValue) 6⟩
  apply RawTerm.infinitary_apply_of_computed host scope opened_application_native miss
  exact host.smallApplyComputed_replays scope applicationValue
    (fun _ => RawTerm.readComputedProduct host scope firstApplication)
    actualInnerHead actual_inner_head innerResidual.code_exact.symm (numeral base 6) rfl next_domain

private theorem pulled_numeral {X Y : Context.{0}} (change : Map Y X) (n : Nat) {d : Nat} (entry : Y.At d) :
    ((ExternalTheory.pullArgument change (numeral X n)).term.name.apply entry).2 = n := by
  have shows := congrArg (fun map => map.apply entry) (ExternalTheory.pulledArgument_over change (numeral X n))
  exact eq_of_heq (sigma_payload shows)

abbrev secondNumeral := numeral innerScope.base 6

private theorem inner_native_argument :
    innerNative.originalArgument innerChange selectedInnerArgument =
      innerChange.thenMap (sourceArgument innerScope innerExternal secondNumeral).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := sourceArgument innerScope innerExternal secondNumeral
  have atParameter := (congrArg innerChange.apply (selectedInnerArgument.over point)).trans
    (original.over (innerChange.apply point)).symm
  have current : ((ExternalTheory.pullArgument scope.parameters (numeral base 6)).term.name.apply point).2 = (6 : Nat) :=
    pulled_numeral scope.parameters 6 point
  have inherited : ((original.term.name.apply (innerChange.apply point))).2 = (6 : Nat) :=
    pulled_numeral innerScope.parameters 6 (innerChange.apply point)
  have payload := argument_cast_payload next_domain (ExternalTheory.pullArgument scope.parameters (numeral base 6)) point
  exact Sigma.ext atParameter (payload.trans (heq_of_eq (current.trans inherited.symm)))

abbrev innerSelection := innerResidual.selection

private theorem inner_argument_read :
    (innerSelection.bodyParameter secondNumeral).thenMap (retain innerScope innerExternal leafErase).value =
      erase.thenMap (innerNative.originalArgument innerChange selectedInnerArgument) :=
  (innerResidual.argument_reads secondNumeral).trans (congrArg erase.thenMap inner_native_argument.symm)

theorem inner_result_aligns :
    innerSelection.resultName secondNumeral = erase.thenMap secondName :=
  selection_name_of_argument innerOrigin innerSelection secondNumeral
    (innerNative.originalArgument innerChange selectedInnerArgument) inner_argument_read

theorem inner_result_agrees :
    innerSelection.bodyValue secondNumeral =
      (innerSelection.resultDomain secondNumeral secondMember inner_result_aligns).universal :=
  retained_native_universal (scope := innerScope) leafErase innerExternal checkedTerminal.code checkedTerminal.witness
    innerSelection.value innerSelection.displayed secondNumeral erase innerChange innerResidual.originalMember
    selectedInnerArgument inner_argument_read innerResidual.function_reads

/-- The exact displayed cut uses the retained inner product at the actual second numeral. -/
def finalDisplayed : Reading host (current := scope) erase applicationSource :=
  innerSelection.result secondNumeral secondMember inner_result_aligns second_native inner_result_agrees

theorem second_display_cut :
    innerSelection.readApplication 6 = some finalDisplayed :=
  innerSelection.readApplication_replays secondNumeral rfl secondMember second_native inner_result_aligns inner_result_agrees
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
