import CubicalSignatureNativeMovingProductCutExample
import CubicalSignatureNativeResolvedInfinitaryCodeJ
import CubicalSignatureNativeSupportedCodeJMethodReadback
import CubicalSignatureNativeSupportedExternalMotive
import CubicalSignatureNativeReboundInfinitaryMember

namespace NatCubical.Glue.Sections.SignatureNativeMovingProductCutNativeExample

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixShapePullbacks (external_pullback)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativePrefixRawCodeElimination (fixedSite fixedChart fixedFamily fixedMotion)
open SignatureNativePrefixBasedCodeMotiveSite (externalCenter externalCallPath)
open SignatureNativeSupportedBasedCodeMotive (Site Center CallPath opened prior chart chart_prior refl chart_reflexivity)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeSupportedExternalMotive (externalProduct retain frame)
open SignatureNativeSupportedInfinitaryMember (enter enter_prior)
open SignatureNativeCommonArgumentSpine (LocalPayload checkMorphism)
open SignatureNativePrefixExternalEndpointArguments.Native (lower upper readOpened)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureNativeExternalProductAlong (Graph)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMovingProductCutExample (base scope resultFamily elimination selected_cut functionSource result_code)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton)
open SignatureBasedSourceReindex (universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u v

noncomputable section
set_option maxHeartbeats 2200000

/-- The chosen displayed total has at most one value over each probe. -/
def Thin {A : Context.{u}} (family : Fibrant.{u+1,u} A) : Prop :=
  ∀ {d} {first next : family.family.total.At d}, first.1 = next.1 → first = next

theorem Thin.reindex {A D : Context.{u}} {family : Fibrant.{u+1,u} A} (thin : Thin family) (along : Map D A) :
    Thin (family.reindex along) := by
  intro d first next same
  apply (family.family.reindexLift along).ext same
  exact thin (congrArg along.apply same)

/-- A compact dependent function into a thin family is itself determined
by its parameter, including all generalized arguments. -/
theorem thinProduct {A : Context.{u}} (domain : Fibrant.{u+1,u} A)
    (body : Fibrant.{u+1,u} domain.family.total) (thin : Thin body) :
    Thin (SmallDisplayedProducts.fibrant domain body) := by
  intro d first next same
  let encode := SmallDisplayedProducts.encodeMap domain.family body.family
  let decode := SmallDisplayedProducts.decodeMap domain.family body.family
  have equal : encode.apply first = encode.apply next := by
    refine Sigma.ext same (DependentProduct.Section.dependent_ext same ?_)
    intro e sub arg firstAt nextAt
    exact thin (((encode.apply first).2.atArgument sub arg firstAt).trans
      ((encode.apply next).2.atArgument sub arg nextAt).symm)
  exact (SmallDisplayedProducts.decodeMap_encodeMap domain.family body.family first).symm.trans
    ((congrArg decode.apply equal).trans (SmallDisplayedProducts.decodeMap_encodeMap domain.family body.family next))

section Section

variable {B : Context.{u}} {P : Prefix B} {A R : SignatureNativePrefixExpressions.Shape P.paths}
  (entry : Endpoint A) (motion : Motions entry) (index : Morphism R A)
  (value : ∀ X, Map (R.space X) ((entry.family X).family.total))
  (over : ∀ X, (value X).thenMap (entry.family X).family.projection = index.map X)
  (thin : ∀ X, Thin (entry.family X))

/-- A modelwise map into a thin displayed total is strict whenever its
index is strict. Projection fixes the base of the entire motion cube. -/
def strictThin : Morphism R (total entry motion) where
  map := value
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    apply thin Y
    exact ((entry.change f).over ((value X).apply point)).trans
      ((congrArg (fun map => (A.change f).apply (map.apply point)) (over X)).trans
        ((congrArg (fun map => map.apply point) (index.natural f)).trans
          (congrArg (fun map => map.apply ((R.change f).apply point)) (over Y)).symm))
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    apply thin Y
    exact (congrArg (fun map => map.apply ((value (P.paths f).apex).apply point)) (motion.projects f)).trans
      ((congrArg (fun map => (A.motion f).apply (map.apply point)) (over (P.paths f).apex)).trans
        ((congrArg (fun map => map.apply point) (index.preserves f)).trans
          (congrArg (fun map => (applyPaths map).apply ((R.motion f).apply point)) (over Y)).symm))

theorem strictThin_over : (strictThin entry motion index value over thin).thenMap (projection entry motion) = index :=
  Morphism.ext (funext over)

end Section

private abbrev modelPrefix := Prefix.native base
private abbrev stationary := fixedSite modelPrefix scope
private abbrev lexical := fixedChart modelPrefix scope
private abbrev caller := Site.ofGenerated stationary
private abbrev originalCenter := externalCenter elimination lexical.lexical lexical.names
private abbrev center := Center.ofGenerated originalCenter
private abbrev origin := opened center
private abbrev external := units base

private abbrev originalPath := externalCallPath elimination lexical.lexical lexical.names

def call : CallPath elimination center where
  value := originalPath.value
  starts := originalPath.starts
  observation := originalPath.observation

private def earlierCode : Body host caller (.variable 4) where
  code := resultFamily
  checked := rfl
  endpoint := fixedFamily modelPrefix resultFamily.name
  motion := fixedMotion (scope := scope) modelPrefix resultFamily.name
  names _ := Russell.classify_decodeFibrant _
  matching a b fib := external_pullback (P := modelPrefix.paths) (modelPrefix.pullback a b fib).1.cone
    (Russell.decodeFibrant resultFamily.name).family.total

private def openedCode : Body host origin (.variable 6) :=
  let weakened := (ScopeWeakening.motive scope (Binder.codes elimination.first.name)).variable_code earlierCode.checked
  ⟨Classical.choose weakened, (Classical.choose_spec weakened).1, reindex earlierCode.endpoint (prior center),
    reindexMotions earlierCode.endpoint (prior center) earlierCode.motion,
    fun X => (classify_reindex _ _).trans
      ((congrArg ((prior center).map X).thenMap (earlierCode.names X)).trans
        ((congrArg (fun map => map.thenMap earlierCode.code.name) (chart_prior center X).symm).trans
          (congrArg (chart center X).thenMap (Classical.choose_spec weakened).2.symm))),
    reindexSupport (prior center) earlierCode.endpoint origin.supported caller.supported earlierCode.matching⟩

def body := retain origin external openedCode

private abbrev domainAt : host.external.type scope.base 7 = some external := rfl

def motive := externalProduct origin external body domainAt

private theorem fixed_unit (X : modelPrefix.models.Obj) : Thin (earlierCode.endpoint.family X) := by
  change Thin (Russell.decodeFibrant (units base).classify)
  rw [Russell.decodeFibrant_classify]
  intro d first next same
  exact Sigma.ext same (heq_of_eq (Unit.ext _ _))

private theorem body_thin (X : modelPrefix.models.Obj) : Thin (body.endpoint.family X) :=
  Thin.reindex (Thin.reindex (fixed_unit X) ((prior center).map X))
    ((SignatureNativeSupportedExternalMotive.prior origin external).map X)

theorem motive_thin (X : modelPrefix.models.Obj) : Thin (motive.endpoint.family X) :=
  thinProduct ((lower (frame origin) external).family X) ((upper (frame origin) external body.endpoint).family X)
    (Thin.reindex (body_thin X) (readOpened (frame origin) external X))

private abbrev data := elimination.fixed.premises.data

private theorem motive_family (X : modelPrefix.models.Obj) : data.family.reindex (chart center X) = motive.endpoint.family X :=
  let exactName := elimination.fixed.premises.code_exact.trans
    (congrArg Term.name (Option.some.inj (elimination.fixed.premises.codeAt.symm.trans motive.checked)))
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun name => Russell.decodeFibrant ((chart center X).thenMap name)) exactName).trans
      ((congrArg Russell.decodeFibrant (motive.names X).symm).trans (Russell.decodeFibrant_classify _)))

private abbrev method_read (X : modelPrefix.models.Obj) :=
  data.family.family.realizedMap (chart center X) (congrArg Fibrant.family (motive_family X))

private abbrev method_lift (X : modelPrefix.models.Obj) :=
  data.family.family.realizedLift (chart center X) (congrArg Fibrant.family (motive_family X))

private theorem method_fits (X : modelPrefix.models.Obj) {d : Nat} (probe : (caller.input.space X).At d) :
    data.family.family.projection.apply (((caller.chart X).thenMap data.method).apply probe) =
      (chart center X).apply (((refl center).map X).apply probe) :=
  (data.method_at ((caller.chart X).apply probe)).trans
    (congrArg (fun map => map.apply probe) (chart_reflexivity center X)).symm

private def methodAt (X : modelPrefix.models.Obj) :=
  liftMap (method_lift X) ((refl center).map X) ((caller.chart X).thenMap data.method) (method_fits X)

private theorem method_over (X : modelPrefix.models.Obj) :
    (methodAt X).thenMap (motive.endpoint.family X).family.projection = (refl center).map X :=
  Map.equal_of_apply_eq fun probe => (method_lift X).lift_parameter _ _ (method_fits X probe)

/-- The original checked lexical method, lifted into the actual compact
Π total at the native reflexivity argument. -/
def nativeMethod := strictThin motive.endpoint motive.motion (refl center) methodAt method_over motive_thin

theorem nativeMethod_exact (X : modelPrefix.models.Obj) :
    (nativeMethod.map X).thenMap (method_read X).value = (caller.chart X).thenMap data.method :=
  Map.equal_of_apply_eq fun probe => (method_lift X).lift_value _ _ (method_fits X probe)

def prepared : Prepared elimination center motive :=
  ⟨⟨call.value, call.starts⟩, nativeMethod,
    strictThin_over motive.endpoint motive.motion (refl center) methodAt method_over motive_thin⟩

theorem method_observed (X : modelPrefix.models.Obj) {d : Nat} (probe : (caller.input.space X).At d) :
    prepared.MethodObserved X probe := by
  have compare := (congrArg (method_read X).value.thenMap (classify_decoded data.code).symm).trans
    (ambient_universal data.family (motive.endpoint.family X) (chart center X) (motive_family X))
  exact (congrArg (fun map => map.apply ((nativeMethod.map X).apply probe)) compare.symm).trans
    (congrArg (universeRead data.code).apply (congrArg (fun map => map.apply probe) (nativeMethod_exact X)))

private abbrev storedMethod := SignatureNativeSupportedCodeJMethod.methodPayload elimination center motive
  nativeMethod prepared.method_over

theorem method_preparation_reads : ∃ accepted,
    SignatureNativeSupportedCodeJMethod.prepare elimination center motive call storedMethod = some accepted ∧
    accepted.native = prepared :=
  SignatureNativeSupportedCodeJMethod.prepare_ofNative elimination center motive call nativeMethod prepared.method_over
    (fun X => Map.equal_of_apply_eq (method_observed X))

theorem native_fill_whole (X : modelPrefix.models.Obj) {d : Nat} (probe : (caller.input.space X).At d) :
    (method_read X).value.apply ((prepared.whole.map X).apply ((prepared.select X).apply probe)) =
      data.decoded.motive.filler (elimination.fixed.result.arguments.identity.apply ((caller.chart X).apply probe)) :=
  prepared.selected_whole X probe (call.observation X probe) (method_observed X probe)

def selected : Selected host scope functionSource 4 := Classical.choose selected_cut

theorem selected_reads : SignatureNativeRawSmallApplicationRead.read host scope functionSource 4 = some selected :=
  (Classical.choose_spec selected_cut).1

theorem selected_name : selected.code = resultFamily.name := by
  let readName : Value scope.total → Option (Map scope.total russellUniverse.{0})
    | .core (.member name _) => some name
    | _ => none
  exact (Option.some.inj (congrArg readName (Classical.choose_spec selected_cut).2)).trans result_code

private theorem selected_domain : selected.external = external := by
  have same : (⟨selected.external, selected.argument⟩ : (domain : Fibrant.{1,0} base) × Argument domain) =
      ⟨external, singleton base⟩ := Option.some.inj (selected.argumentAt.symm.trans rfl)
  exact congrArg Sigma.fst same

private abbrev bodyPrior := (SignatureNativeSupportedExternalMotive.prior origin external).thenMap (prior center)

private theorem body_names (X : modelPrefix.models.Obj) : (body.endpoint.family X).classify =
    (bodyPrior.map X).thenMap resultFamily.name :=
  (classify_reindex _ _).trans (congrArg ((SignatureNativeSupportedExternalMotive.prior origin external).map X).thenMap
    ((classify_reindex _ _).trans (congrArg ((prior center).map X).thenMap (earlierCode.names X))))

private abbrev argumentIndex (argument : Argument external) := prepared.called.thenMap (enter origin argument)

private theorem argument_prior (argument : Argument external) : (argumentIndex argument).thenMap bodyPrior = Morphism.id caller.input := by
  have original := SignatureNativeSupportedBasedCodeMotive.actualAt_prior center prepared.path
  have enterOld := congrArg (fun map => (prepared.called.thenMap map).thenMap (prior center)) (enter_prior origin argument)
  exact enterOld.trans original

theorem unit_observation {d : Nat} (point : base.At d) {first next : Russell.decoded.total.At d}
    (atFirst : first.1 = resultFamily.name.apply point) (atNext : next.1 = resultFamily.name.apply point) : first = next := by
  rcases first with ⟨firstCode, firstValue⟩
  rcases next with ⟨nextCode, nextValue⟩
  change firstCode = _ at atFirst
  change nextCode = _ at atNext
  subst firstCode
  subst nextCode
  exact Sigma.ext rfl (heq_of_eq (Unit.ext _ _))

private theorem cut_observes (argument : Argument external)
    (graph : Graph origin body (prepared.resolution.toArgument.thenMap (argumentIndex argument))) (X : modelPrefix.models.Obj) :
    (prepared.select X).thenMap ((graph.val.map X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value) =
      (caller.chart X).thenMap (observeMember selected.member) := by
  apply Map.equal_of_apply_eq
  intro d point
  let sample := (prepared.select X).apply point
  let native := (graph.val.map X).apply sample
  have graphIndex := congrArg (fun map => (map.map X).apply sample) graph.property
  have selectedIndex : (prepared.resolution.toArgument.map X).apply sample = point :=
    congrArg (fun map => map.apply point) (prepared.select_over X)
  have firstIndex : ((bodyPrior.map X).apply native.1) = point := by
    exact (congrArg (bodyPrior.map X).apply graphIndex).trans
      ((congrArg (((argumentIndex argument).thenMap bodyPrior).map X).apply selectedIndex).trans
        (congrArg (fun map => (map.map X).apply point) (argument_prior argument)))
  apply unit_observation point
  · exact ((Russell.classifyTotal (body.endpoint.family X)).over native).trans
      ((congrArg (fun map => map.apply native.1) (body_names X)).trans (congrArg resultFamily.name.apply firstIndex))
  · exact ((Russell.decoded.reindexFamilyMap selected.code).over
      (selected.member.term.name.apply ((caller.chart X).apply point))).trans
      ((congrArg selected.code.apply (selected.member.atParameter ((caller.chart X).apply point))).trans
        (congrArg (fun map => map.apply point) selected_name))

/-- The actual native dependent external cut succeeds on the fixed caller,
over its uniform resolution of the original nonliteral universe J. -/
theorem readActual_succeeds :
    (SignatureNativeResolvedInfinitaryCodeJ.readActual elimination center body domainAt prepared selected).isSome := by
  classical
  unfold SignatureNativeResolvedInfinitaryCodeJ.readActual
  rw [dite_eq_left selected_domain, Option.isSome_map]
  apply (SignatureNativeResolvedInfinitaryCodeJ.read_available_iff elimination center body domainAt prepared
    (selected_domain ▸ selected.argument) selected).mpr
  exact cut_observes (selected_domain ▸ selected.argument) _

def nativeCut := (SignatureNativeResolvedInfinitaryCodeJ.readActual elimination center body domainAt prepared selected).get
  readActual_succeeds

theorem nativeCut_reads :
    SignatureNativeResolvedInfinitaryCodeJ.readActual elimination center body domainAt prepared selected = some nativeCut :=
  (Option.some_get readActual_succeeds).symm

theorem nativeCut_observes (X : modelPrefix.models.Obj) :
    (prepared.select X).thenMap ((nativeCut.outcome.payload.value.map X).thenMap
      (Russell.classifyTotal (nativeCut.outcome.payload.family.family X)).value) = (caller.chart X).thenMap (observeMember selected.member) :=
  nativeCut.outcome.payload_observes X

private theorem attached_isSome {A : Type u} {D : Type v} {picked : Option A}
    (use : {value // picked = some value} → D) (available : picked.isSome) : (picked.attach.map use).isSome := by
  cases picked <;> simp_all

/-- In this fixture the specialized body has thin fibres, so its chosen
result is already strict on the original caller. -/
theorem strict_result_succeeds : nativeCut.outcome.strict.isSome := by
  let index := argumentIndex (nativeCut.domain_exact ▸ selected.argument)
  let value := fun X => (prepared.select X).thenMap (nativeCut.outcome.graph.val.map X)
  have over (X : modelPrefix.models.Obj) : (value X).thenMap (body.endpoint.family X).family.projection = index.map X := by
    have indexed := congrArg (fun (map : Morphism prepared.resolution.arity
      (SignatureNativeSupportedExternalMotive.opened origin external).input) => map.map X) nativeCut.outcome.graph.property
    exact (congrArg (prepared.select X).thenMap indexed).trans
      (congrArg (fun map => map.thenMap (index.map X)) (prepared.select_over X))
  let native := strictThin body.endpoint body.motion index value over body_thin
  have checked : checkMorphism value = some native := by
    classical
    unfold checkMorphism
    rw [dite_eq_left ⟨native.natural, native.preserves⟩]
    rfl
  unfold SignatureNativeResolvedInfinitaryCodeJ.Resolved.strict
  change ((checkMorphism value).attach.map _).isSome
  exact attached_isSome _ (checked.symm ▸ rfl)

def nativeResult : LocalPayload caller.input := nativeCut.outcome.strict.get strict_result_succeeds

theorem nativeResult_observes (X : modelPrefix.models.Obj) : (nativeResult.value.map X).thenMap
    (Russell.classifyTotal (nativeResult.family.family X)).value = (caller.chart X).thenMap (observeMember selected.member) :=
  nativeCut.outcome.strict_observes (Option.some_get strict_result_succeeds).symm X

section Generic

open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativeReboundInfinitaryMember (Generic fromEvaluation openedBetween openedBetween_prior)

private abbrev resolvedCaller := caller.reindex prepared.supported prepared.resolution.toArgument
private abbrev resultIndex := prepared.resolution.toArgument.thenMap prepared.called

private theorem result_parameter : resolvedCaller.parameter = resultIndex.thenMap origin.parameter := by
  change prepared.resolution.toArgument.thenMap caller.parameter =
    resultIndex.thenMap ((prior center).thenMap caller.parameter)
  exact (congrArg (fun map => prepared.resolution.toArgument.thenMap (map.thenMap caller.parameter))
    (SignatureNativeSupportedBasedCodeMotive.actualAt_prior center prepared.path)).symm

private def productValue := prepared.roof.read.thenMap (includeTotal motive.endpoint motive.motion prepared.called)

private theorem productValue_over : productValue.thenMap (projection motive.endpoint motive.motion) = resultIndex :=
  (congrArg prepared.roof.read.thenMap (includeTotal_over motive.endpoint motive.motion prepared.called)).trans
    (congrArg (fun map => map.thenMap prepared.called) prepared.roof_over)

/-- Evaluate the actual resolved output at the entire generic external
argument, retaining its native code and original chosen geometry. -/
def nativePacket : Generic resolvedCaller :=
  fromEvaluation body resolvedCaller rfl resultIndex result_parameter productValue productValue_over

private theorem packet_domain : selected.external = nativePacket.domain := selected_domain

private abbrev packetOpening := openedBetween (site := origin) resolvedCaller rfl resultIndex result_parameter external

private theorem specialization_prior (argument : Argument external) :
    ((enter resolvedCaller argument).thenMap packetOpening).thenMap bodyPrior = prepared.resolution.toArgument := by
  let entry := enter resolvedCaller argument
  have openedEarlier := openedBetween_prior (site := origin) resolvedCaller rfl resultIndex result_parameter external
  have through : ((entry.thenMap packetOpening).thenMap bodyPrior) =
      ((entry.thenMap (SignatureNativeSupportedExternalMotive.prior resolvedCaller external)).thenMap resultIndex).thenMap (prior center) :=
    congrArg (fun map => (entry.thenMap map).thenMap (prior center)) openedEarlier
  exact through.trans ((congrArg (fun map => (map.thenMap resultIndex).thenMap (prior center)) (enter_prior resolvedCaller argument)).trans
    (congrArg prepared.resolution.toArgument.thenMap (SignatureNativeSupportedBasedCodeMotive.actualAt_prior center prepared.path)))

private theorem specialization_name (argument : Argument external) (X : modelPrefix.models.Obj) :
    ((nativePacket.atArgument argument).family.family X).classify =
      (resolvedCaller.chart X).thenMap resultFamily.name := by
  let entry := enter resolvedCaller argument
  exact (classify_reindex _ _).trans ((congrArg (entry.map X).thenMap
    ((classify_reindex _ _).trans (congrArg (packetOpening.map X).thenMap (body_names X)))).trans
      (congrArg (fun map => (map.map X).thenMap resultFamily.name) (specialization_prior argument)))

theorem nativePacket_name (argument : Argument nativePacket.domain) (X : modelPrefix.models.Obj) :
    ((nativePacket.atArgument argument).family.family X).classify = (resolvedCaller.chart X).thenMap resultFamily.name :=
  specialization_name argument X

/-- Specializing the retained generic packet preserves the complete
ordinary member everywhere on the resolved caller. -/
theorem nativePacket_observes (X : modelPrefix.models.Obj) :
    let result := nativePacket.atArgument (packet_domain ▸ selected.argument)
    (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
      (resolvedCaller.chart X).thenMap (observeMember selected.member) := by
  let argument : Argument external := selected_domain ▸ selected.argument
  let value := nativePacket.atArgument argument
  apply Map.equal_of_apply_eq
  intro d point
  let old := (resolvedCaller.chart X).apply point
  let native := (value.value.map X).apply point
  have atPoint : native.1 = point :=
    congrArg (fun map => (map.map X).apply point) value.over
  apply unit_observation old
  · exact ((Russell.classifyTotal (value.family.family X)).over native).trans
      ((congrArg (value.family.family X).classify.apply atPoint).trans
        (congrArg (fun map => map.apply point) (specialization_name argument X)))
  · exact ((Russell.decoded.reindexFamilyMap selected.code).over (selected.member.term.name.apply old)).trans
      ((congrArg selected.code.apply (selected.member.atParameter old)).trans (congrArg (fun map => map.apply old) selected_name))

theorem nativePacket_checks :
    nativePacket.check selected = some (nativePacket.atArgument (packet_domain ▸ selected.argument)) :=
  nativePacket.check_replays selected packet_domain nativePacket_observes

/-- Both native routes return the exact same whole selected member. -/
theorem nativePacket_matches_cut (X : modelPrefix.models.Obj) :
    let result := nativePacket.atArgument (packet_domain ▸ selected.argument)
    (prepared.select X).thenMap ((result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value) =
      (prepared.select X).thenMap ((nativeCut.outcome.payload.value.map X).thenMap
        (Russell.classifyTotal (nativeCut.outcome.payload.family.family X)).value) :=
  (congrArg (prepared.select X).thenMap (nativePacket_observes X)).trans
    ((congrArg (fun map => map.thenMap ((caller.chart X).thenMap (observeMember selected.member)))
      (prepared.select_over X)).trans (nativeCut_observes X).symm)

end Generic

end
end NatCubical.Glue.Sections.SignatureNativeMovingProductCutNativeExample
