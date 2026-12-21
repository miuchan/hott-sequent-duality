import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductJExample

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
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCode_variable readMember_variable readCode_infinitaryProduct_succ readMember_codeJ_succ)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (read_reflexive_path_replays readReflexivePath)

open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin openedCodeProduct codeJ_productResidual retained_native_universal)

abbrev originalProduct := openedCodeProduct startCode product_domain_reads checkedLeaf
abbrev displayResidual := codeJ_productResidual startCode displayedMethod product_domain_reads checkedLeaf
  checked startCode nativePath call
abbrev selection := displayResidual.selection

def exactFormation : Formation host (scope.underMotive bind) 7 innerSource premises.code :=
  ⟨external, product_domain_reads, checkedLeaf.code, checkedLeaf.checked,
    Option.some.inj (checkedMotive.checked.symm.trans premises.codeAt)⟩

theorem same_formation {written : Term (scope.underMotive bind).total russellUniverse.{0}}
    (first next : Formation host (scope.underMotive bind) 7 innerSource written) :
    first = next := by
  rcases first with ⟨old, oldRead, body, bodyRead, form⟩
  rcases next with ⟨fresh, freshRead, result, resultRead, checkedName⟩
  have same : old = fresh := Option.some.inj (oldRead.symm.trans freshRead)
  cases same
  have sameBody : body = result := Option.some.inj (bodyRead.symm.trans resultRead)
  cases sameBody
  rfl

def exactRawResidual : NativeProductResidual computed :=
  ofJReadFromFormation kernel computed rfl exactFormation

theorem residual_exact : recovered.2 = exactRawResidual :=
  congrArg (ofJReadFromFormation kernel computed rfl) (same_formation (productOfJ kernel) exactFormation)

def cutFromFrame : RecoveredProduct host scope functionSource :=
  ⟨computed, exactRawResidual⟩

theorem actual_frame_recovery : recoverFromSource host scope functionSource = some cutFromFrame :=
  recovered_native.trans (congrArg (fun plan => some (⟨computed, plan⟩ : RecoveredProduct host scope functionSource)) residual_exact)

theorem frame_domain_aligned :
    external.reindex scope.parameters = original.domain.reindex displayResidual.native := by
  have chosen : original.domain.reindex displayResidual.native =
      recovered.2.product.domain.reindex recovered.2.substitution :=
    (congrArg (fun plan : NativeProductResidual computed => plan.product.domain.reindex plan.substitution) residual_exact).symm
  exact native_domain_aligned.trans chosen.symm

def actualArgument : Argument (original.domain.reindex displayResidual.native) :=
  frame_domain_aligned ▸ ExternalTheory.pullArgument scope.parameters (numeral base 4)

abbrev applicationName := exactRawResidual.resultCode actualArgument

def applicationValue : MemberAt applicationName :=
  original.applyAlong displayResidual.native displayResidual.originalMember actualArgument

theorem opened_application_native :
    RawTerm.elaborate host scope firstApplication = some (.core (.member applicationName applicationValue)) :=
  elaborate_infinitary_apply_recovered host scope actual_frame_recovery missing_current_head (numeral base 4) rfl frame_domain_aligned


universe v w

theorem sigma_payload {A : Type v} {F : A → Type w} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

theorem argument_cast_payload {X : Context.{v}} {before next : Fibrant.{v+1,v} X}
    (same : before = next) (argument : Argument before) {d : Nat} (point : X.At d) :
    HEq ((show Argument next from same ▸ argument).term.name.apply point).2 (argument.term.name.apply point).2 := by
  cases same
  rfl

/-- A section pulled in one step and transported along the exact
    reindexing equation projects to the section pulled in two steps. -/
theorem pullArgument_compose_projects {X Y Z : Context.{v}} {family : Fibrant.{v+1,v} X}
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



abbrev sourceArgumentValue := numeral base 4

theorem frame_parameter :
    displayResidual.native.thenMap shownScope.parameters = scope.parameters := by
  change recovered.2.substitution.thenMap (scope.underMotive bind).parameters = scope.parameters
  rw [retained_reflexive_substitution]
  exact Map.equal_of_apply_eq fun entry => bind.refl_over entry

theorem argument_original_read :
    original.originalArgument displayResidual.native actualArgument =
      displayResidual.native.thenMap (SignatureKaposiKovacsDisplayedExternal.sourceArgument shownScope external sourceArgumentValue).term.name :=
  pullArgument_compose_projects shownScope.parameters displayResidual.native scope.parameters frame_parameter sourceArgumentValue

theorem selected_argument_read :
    (selection.bodyParameter sourceArgumentValue).thenMap (retain shownScope external shownErase).value =
      erase.thenMap (original.originalArgument displayResidual.native actualArgument) :=
  (displayResidual.argument_reads sourceArgumentValue).trans (congrArg erase.thenMap argument_original_read.symm)

theorem selection_name_of_argument {H : Host.{0}} {current : Scope.{0}} {P : Context.{0}}
    {over : Map P current.total} {source : RawTerm}
    (origin : ProductOrigin H) (selection : ProductOrigin.Selection origin over source)
    (externalArgument : Argument origin.domain)
    (native : Map current.total (origin.scope.underExternal origin.domain).total)
    (reads : (selection.bodyParameter externalArgument).thenMap (retain origin.scope origin.domain origin.over).value =
      over.thenMap native) :
    selection.resultName externalArgument = over.thenMap (native.thenMap origin.body.code.name) :=
  congrArg (fun map => map.thenMap origin.body.code.name) reads

theorem result_aligns :
    selection.resultName sourceArgumentValue = erase.thenMap applicationName :=
  selection_name_of_argument originalProduct selection sourceArgumentValue
    (original.originalArgument displayResidual.native actualArgument) selected_argument_read

theorem result_agrees :
    selection.bodyValue sourceArgumentValue =
      (selection.resultDomain sourceArgumentValue applicationValue result_aligns).universal :=
  retained_native_universal (scope := shownScope) shownErase external checkedLeaf.code checkedLeaf.witness selection.value selection.displayed
    sourceArgumentValue erase displayResidual.native displayResidual.originalMember actualArgument
    selected_argument_read displayResidual.function_reads

/-- The displayed application is computed by the actual recovered
    product, at the external numeral with no current head. -/
def displayedApplication : Reading host (current := scope) erase firstApplication :=
  selection.result sourceArgumentValue applicationValue result_aligns opened_application_native result_agrees

theorem displayed_application_reads :
    selection.readApplication 4 = some displayedApplication :=
  selection.readApplication_replays sourceArgumentValue rfl applicationValue opened_application_native result_aligns result_agrees
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
