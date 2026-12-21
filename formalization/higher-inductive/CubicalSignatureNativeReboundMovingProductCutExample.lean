import CubicalSignatureNativeMovingProductCutNativeExample
import CubicalSignatureNativeReboundProductLexicalExample
import CubicalSignatureNativeScopedReboundProductCut

namespace NatCubical.Glue.Sections.SignatureNativeReboundMovingProductCutExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixRawCodeElimination (fixedSite jCode)
open SignatureNativeSequentialArgumentSpine (identitySelection)
open SignatureNativeLocalLexicalFrame (Frame)
open SignatureNativeScopedCodeJClosure (close)
open SignatureNativeReboundCodeJSyntax (bindEarlier bindEarlier_self)
open SignatureNativeReboundProductLexical (Origin)
open SignatureNativeRawSmallApplicationRead (Selected read)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMovingProductCutExample (base binder scope resultFamily elimination functionSource applicationSource kernel recovered computed_head)
open SignatureNativeMovingProductCutNativeExample (prepared call method_observed nativePacket nativePacket_name unit_observation)
open SignatureKaposiKovacsNativeProductResidual (productOfJ)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton)
open SignatureLexicalChartReindex (observeMember)

noncomputable section
set_option maxHeartbeats 2600000

private abbrev modelPrefix := Prefix.native base
private abbrev stationary := fixedSite modelPrefix scope
private abbrev initial := identitySelection stationary

private def initialFrame : Frame initial := ⟨scope, stationary.parameter, stationary.chart, stationary.over, [], id⟩

private def functionValue :=
  close initialFrame prepared elimination (fun X _ point => call.observation X point)
    (fun X _ point => method_observed X point) (fun _ => rfl)

private abbrev member := functionValue.localValue
private abbrev code : Term scope.total russellUniverse.{0} := Term.named (jCode elimination)
private abbrev rebound := scope.decoded code
private abbrev forget := (Russell.decodeFibrant code.name).family.projection
private abbrev domain := units base

private abbrev translate := bindEarlier id functionSource

/-- Bind the actual moving J value on its full native resolution. -/
def reboundFrame := member.bind functionSource translate

theorem fresh_translation : reboundFrame.translate functionSource = .variable 0 := bindEarlier_self id functionSource

/-- The generic value from the actual J fill is retained by the fresh
decoded binder, with the same external slot and complete native value. -/
def reboundPacket := nativePacket.bind (member := member) functionSource translate

def original : Origin host scope functionSource code :=
  ⟨recovered.2.head, computed_head, recovered.2.exactCode⟩

private theorem external_matches : recovered.2.product.domain.reindex recovered.2.substitution = domain.reindex scope.parameters := by
  have domainEq : recovered.2.product.domain = domain.reindex (scope.underMotive kernel.binder).parameters :=
    congrArg (fun choice : Fibrant.{1,0} base => choice.reindex (scope.underMotive kernel.binder).parameters)
      (Option.some.inj ((productOfJ kernel).externalRead.symm.trans (show host.external.type _ 7 = some domain from rfl)))
  have parameters : recovered.2.substitution.thenMap (scope.underMotive kernel.binder).parameters = scope.parameters :=
    Map.equal_of_apply_eq (fun probe => kernel.result.arguments.parameter_at probe)
  exact (congrArg (fun (family : Fibrant.{1,0} (scope.underMotive kernel.binder).total) => family.reindex recovered.2.substitution)
    domainEq).trans ((domain.reindex_compose (scope.underMotive kernel.binder).parameters recovered.2.substitution).trans
      (congrArg domain.reindex parameters))

private theorem aligned : domain.reindex rebound.parameters = original.product.domain :=
  (original.product_domain external_matches).symm

private abbrev pickedArgument : Argument original.product.domain := aligned ▸ pullArgument rebound.parameters (singleton base)

private abbrev freshMember := SignatureLexical.member forget code.name (Map.identityMap rebound.total) (fun _ => rfl)

private abbrev rawResult : Value rebound.total := .core (original.reboundHead.apply freshMember pickedArgument)

private theorem scoped_accepts : ∃ (selected : Selected original.scopedHost rebound (.variable 0) 4),
    read original.scopedHost rebound (.variable 0) 4 = some selected ∧ selected.value = rawResult :=
  original.scopedCut (singleton base) rfl aligned

def selected : Selected original.scopedHost rebound (.variable 0) 4 := Classical.choose scoped_accepts

theorem fresh_raw_checks : read original.scopedHost rebound (.variable 0) 4 = some selected :=
  (Classical.choose_spec scoped_accepts).1

private theorem ordinary_declines : read host rebound (.variable 0) 4 = none :=
  SignatureNativeReboundProductLexicalExample.ordinary_declines

private def cut : Origin.Result original 4 := .retained selected ordinary_declines fresh_raw_checks

private def shift {X Y : Context.{0}} (change : Map X Y) (term : Term Y russellUniverse.{0}) : Term X russellUniverse.{0} :=
  ⟨change.thenMap term.name, .substitute term.expr (.named change)⟩

private theorem original_body_name : recovered.2.product.body.name = recovered.2.product.domain.family.projection.thenMap
    (binder.forget.thenMap resultFamily.name) := by
  let formed := productOfJ kernel
  let sourceDomain := formed.external.reindex (scope.underMotive binder).parameters
  let actualBody := shift sourceDomain.family.projection (shift binder.forget resultFamily)
  have actual : RawTerm.code host ((scope.underMotive binder).underExternal formed.external) (.variable 6) = some actualBody := rfl
  exact congrArg Term.name (Option.some.inj (formed.bodyRead.symm.trans actual))

private theorem rebound_body_name : original.product.body.name = original.product.domain.family.projection.thenMap
    (forget.thenMap resultFamily.name) := by
  let over := forget.thenMap recovered.2.substitution
  let display := recovered.2.product.domain.family.reindexFamilyMap over
  have originalProjection : display.value.thenMap recovered.2.product.domain.family.projection =
      original.product.domain.family.projection.thenMap over := Map.equal_of_apply_eq display.over
  have through : over.thenMap binder.forget = forget :=
    Map.equal_of_apply_eq fun probe => kernel.result.arguments.parameter_at (forget.apply probe)
  exact (congrArg display.value.thenMap original_body_name).trans
    ((congrArg (fun map => map.thenMap (binder.forget.thenMap resultFamily.name)) originalProjection).trans
      (congrArg (fun map => (original.product.domain.family.projection.thenMap map).thenMap resultFamily.name) through))

theorem fresh_result_name : selected.code = forget.thenMap resultFamily.name := by
  let readName : Value rebound.total → Option (Map rebound.total russellUniverse.{0})
    | .core (.member name _) => some name
    | _ => none
  have chosen : selected.code = pickedArgument.term.name.thenMap original.product.body.name :=
    Option.some.inj (congrArg readName (Classical.choose_spec scoped_accepts).2)
  refine chosen.trans ((congrArg pickedArgument.term.name.thenMap rebound_body_name).trans ?_)
  apply Map.equal_of_apply_eq
  intro d probe
  have reads := congrArg (@(forget.thenMap resultFamily.name).apply d) (pickedArgument.over probe)
  exact reads

private theorem same_domain : selected.external = reboundPacket.domain := by
  have same : (⟨selected.external, selected.argument⟩ : (D : Fibrant.{1,0} base) × Argument D) =
      ⟨domain, singleton base⟩ := Option.some.inj (selected.argumentAt.symm.trans rfl)
  exact congrArg Sigma.fst same

private abbrev atToken := reboundPacket.atArgument (same_domain ▸ selected.argument)

private theorem rebound_payload_name (X : modelPrefix.models.Obj) : (atToken.family.family X).classify =
    (reboundFrame.chart X).thenMap selected.code :=
  (nativePacket_name (show Argument nativePacket.domain from same_domain ▸ selected.argument) X).trans
    ((congrArg (fun map => map.thenMap resultFamily.name) (member.openedChart_prior X).symm).trans
      (congrArg (reboundFrame.chart X).thenMap fresh_result_name.symm))

private theorem lexical_read (X : modelPrefix.models.Obj) :
    (atToken.value.map X).thenMap (Russell.classifyTotal (atToken.family.family X)).value =
      (reboundFrame.chart X).thenMap (observeMember selected.member) := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := (atToken.value.map X).apply point
  let lexical := (reboundFrame.chart X).apply point
  have atPoint : native.1 = point := congrArg (fun map => (map.map X).apply point) atToken.over
  apply unit_observation (forget.apply lexical)
  · exact ((Russell.classifyTotal (atToken.family.family X)).over native).trans
      ((congrArg (atToken.family.family X).classify.apply atPoint).trans
        ((congrArg (fun map => map.apply point) (rebound_payload_name X)).trans
          (congrArg (fun map => map.apply lexical) fresh_result_name)))
  · exact ((Russell.decoded.reindexFamilyMap selected.code).over (selected.member.term.name.apply lexical)).trans
      ((congrArg selected.code.apply (selected.member.atParameter lexical)).trans
        (congrArg (fun map => map.apply lexical) fresh_result_name))

/-- The fresh function variable's raw cut is accepted by the retained
scoped host and returns its whole native value on the same resolution. -/
def native : Origin.Native (site := reboundFrame.supportedSite) original 4 :=
  ⟨cut, atToken, lexical_read⟩

theorem readNative_rebound : original.readNative reboundPacket 4 = some native :=
  (original.readNative_retained reboundPacket ordinary_declines fresh_raw_checks).trans
    (original.checkNative_replays reboundPacket cut same_domain lexical_read)

theorem fresh_application_checks : RawTerm.elaborate original.scopedHost rebound (.infinitaryApply (.variable 0) 4) =
    some selected.value := selected.checked

private abbrev originalCut := SignatureNativeMovingProductCutNativeExample.selected

private theorem fresh_member_exact : observeMember selected.member = forget.thenMap (observeMember originalCut.member) := by
  apply Map.equal_of_apply_eq
  intro d point
  let before := forget.apply point
  apply unit_observation before
  · exact ((Russell.decoded.reindexFamilyMap selected.code).over (selected.member.term.name.apply point)).trans
      ((congrArg selected.code.apply (selected.member.atParameter point)).trans
        (congrArg (fun map => map.apply point) fresh_result_name))
  · exact ((Russell.decoded.reindexFamilyMap originalCut.code).over (originalCut.member.term.name.apply before)).trans
      ((congrArg originalCut.code.apply (originalCut.member.atParameter before)).trans
        (congrArg (fun map => map.apply before) SignatureNativeMovingProductCutNativeExample.selected_name))

/-- On the whole resolved caller, the rebound cut returns the exact
decoded result of the original application of the moving J function. -/
theorem native_observes_original (X : modelPrefix.models.Obj) :
    (native.value.value.map X).thenMap (Russell.classifyTotal (native.value.family.family X)).value =
      (member.frame.chart X).thenMap (observeMember originalCut.member) :=
  (native.observes X).trans ((congrArg (reboundFrame.chart X).thenMap fresh_member_exact).trans
    (congrArg (fun map => map.thenMap (observeMember originalCut.member)) (member.openedChart_prior X)))

theorem selected_observes_original (X : modelPrefix.models.Obj) :
    (functionValue.chosen.select X).thenMap ((native.value.value.map X).thenMap
      (Russell.classifyTotal (native.value.family.family X)).value) = (stationary.chart X).thenMap (observeMember originalCut.member) :=
  (congrArg (functionValue.chosen.select X).thenMap (native_observes_original X)).trans
    (congrArg (fun map => map.thenMap ((stationary.chart X).thenMap (observeMember originalCut.member))) (functionValue.chosen.over X))

private theorem same_at_original (X : modelPrefix.models.Obj) :
    (functionValue.chosen.select X).thenMap ((reboundFrame.chart X).thenMap (observeMember selected.member)) =
      (stationary.chart X).thenMap (observeMember originalCut.member) :=
  (congrArg (functionValue.chosen.select X).thenMap (native.observes X).symm).trans (selected_observes_original X)

/-- The runtime primitive accepts exactly the native scoped recovery
validated above and closes it at the original written application. -/
def runtimeRead : SignatureNativeScopedReboundProductCut.Read member functionSource translate original originalCut :=
  ⟨native, same_at_original⟩

theorem runtime_reads : SignatureNativeScopedReboundProductCut.read member functionSource translate original originalCut nativePacket =
    some runtimeRead :=
  SignatureNativeScopedReboundProductCut.read_replays member functionSource translate original originalCut nativePacket
    readNative_rebound same_at_original

theorem runtime_closed_resolution : runtimeRead.close.chosen = functionValue.chosen := rfl

theorem runtime_closed_checks : (RawTerm.elaborate host scope applicationSource).bind Value.eraseCore =
    some (.member originalCut.code originalCut.member) := runtimeRead.close.checked

theorem runtime_closed_observes (X : modelPrefix.models.Obj) :
    (functionValue.chosen.select X).thenMap ((runtimeRead.close.localValue.value.value.map X).thenMap
      (Russell.classifyTotal (runtimeRead.close.localValue.value.family.family X)).value) =
      (stationary.chart X).thenMap (observeMember originalCut.member) := runtimeRead.close.observes X

end
end NatCubical.Glue.Sections.SignatureNativeReboundMovingProductCutExample
