import CubicalSignatureNativeRawDependentMemberJOperands
import CubicalSignatureNativeRawCapturedApplications

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedPositiveMemberJ

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixPositiveCodeProducers (Producer opened)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureNativeRawDependentMemberJ (evaluate_section selectedArgument selected_reads)
open SignatureNativeRawDependentMemberJGuard (resultFamily resultMotion)
open SignatureNativeRawDependentMemberJWrittenGuard (CheckedCall Compatible)
open SignatureNativeRawDependentMemberJOperands (result_names)
open SignatureNativePrefixNativePullbackDisplays (actual)
open SignatureNativeRawCodeFrontend (CodeSlots Read readProducer readProducer_replays)
open SignatureNativeRawCapturedApplications (Captured capture)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativePrefixResolvedMemberJCall (accepted)
open SignatureBasedSourceReindex (kernelMember kernel_output)
open SignatureLexicalChartReindex (observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain first motive method last proof : RawTerm}
  (call : CheckedCall host site domain first motive method last proof)

abbrev source := RawTerm.memberJ domain first motive method last proof

abbrev code := call.checked.call.premises.data.atArguments call.checked.call.result.arguments.identity

abbrev member : MemberAt (code call) := kernelMember call.checked.call.result

abbrev lexical := (accepted call.type call.checked.start call.checked.call).output

theorem erased : (lexical call).eraseCore = some (.member (code call) (member call)) :=
  congrArg some (kernel_output call.checked.call.result)

abbrev roof := call.checked.evaluate

abbrev base := (roof call).resolution.toArgument

abbrev selection (X : P.models.Obj) := selectedArgument call.type call.checked.start call.checked.call
  call.checked.motive.1 call.checked.motive.2 call.checked.method call.checked.methodSection call.checked.represented X

theorem selection_base (X : P.models.Obj) :
    (selection call X).thenMap ((base call).map X) = Map.identityMap (site.input.space X) := rfl

theorem roof_base : (roof call).read.thenMap (projection (resultFamily call.checked) (resultMotion call.checked)) =
    base call :=
  evaluate_section call.type call.checked.start call.checked.call call.checked.motive.1 call.checked.motive.2
    call.checked.method call.checked.methodSection call.checked.represented

abbrev observation (X : P.models.Obj) := ((roof call).read.map X).thenMap
  (Russell.classifyTotal ((resultFamily call.checked).family X)).value

theorem observation_code (X : P.models.Obj) : (observation call X).thenMap Russell.decoded.projection =
    ((base call).map X).thenMap ((site.chart X).thenMap (code call)) := by
  apply Map.equal_of_apply_eq
  intro d sample
  let family := (resultFamily call.checked).family X
  exact ((Russell.classifyTotal family).over (((roof call).read.map X).apply sample)).trans
    ((congrArg family.classify.apply (congrArg (fun map => (map.map X).apply sample) (roof_base call))).trans
      (congrArg (fun map => map.apply (((base call).map X).apply sample)) (result_names call X)))

theorem selected_observes (X : P.models.Obj) :
    (selection call X).thenMap (observation call X) = (site.chart X).thenMap (observeMember (member call)) := by
  have observed := selected_reads call.type call.checked.start call.checked.call call.checked.motive.1 call.checked.motive.2
    call.checked.method call.checked.methodSection call.checked.represented X
  rw [kernel_output] at observed
  exact (Option.some.inj observed).symm

private theorem selected_decoder (X : P.models.Obj) {S : Shape P.paths}
    (body : Endpoint S) (argument : Morphism (roof call).resolution.arity S)
    {current : Term scope.total russellUniverse.{u}} {chosen : MemberAt current.name}
    {function : RawTerm} (producer : Producer host scope function)
    (aligns : producer.change.thenMap producer.domain.name = current.name)
    (chart : Map (S.space X) (scope.decoded current).total)
    (named : (body.family X).classify = chart.thenMap (producer.genericCode current aligns).name)
    (selected : (selection call X).thenMap ((argument.map X).thenMap chart) =
      (site.chart X).thenMap chosen.term.name) :
    ((reindex body argument).family X).reindex (selection call X) =
      Russell.decodeFibrant ((site.chart X).thenMap (producer.resultCode current aligns chosen).name) := by
  let family := ((reindex body argument).family X).reindex (selection call X)
  have names : family.classify = (site.chart X).thenMap (producer.resultCode current aligns chosen).name :=
    (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
      ((congrArg (selection call X).thenMap
        ((SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
          (congrArg (argument.map X).thenMap named))).trans
        ((congrArg (fun map => map.thenMap (producer.genericCode current aligns).name) selected).trans
          (congrArg (site.chart X).thenMap (producer.specializes current aligns chosen).symm)))
  exact (Russell.decodeFibrant_classify family).symm.trans (congrArg Russell.decodeFibrant names)

section Binder

variable (current : Term scope.total russellUniverse.{u})
  {chosen : MemberAt current.name} (converted : host.identity.member (member call) = some chosen)

/-- The binder is reached by a strict map on the original filler resolution.
The selected chart remembers the exact argument emitted by the lexical checker. -/
structure Binder (chosen : MemberAt current.name) (into : Site P.paths (scope.decoded current)) where
  argument : Morphism (roof call).resolution.arity into.input
  chart : ∀ X, (selection call X).thenMap ((argument.map X).thenMap (into.chart X)) =
    (site.chart X).thenMap chosen.term.name

variable {current} {into : Site P.paths (scope.decoded current)} (binder : Binder call current chosen into)
  {function bodySource : RawTerm} (producer : Producer host scope function)
  (aligns : producer.change.thenMap producer.domain.name = current.name)
  (body : Meaning host into bodySource) (paths : Motions body.endpoint)
  (generic : body.code.name = (producer.genericCode current aligns).name)

abbrev result := producer.resultCode current aligns chosen

include converted in
theorem result_checked : RawTerm.code host scope (.positiveApply function (.memberJ domain first motive method last proof)) =
    some (result producer aligns (chosen := chosen)) :=
  producer.result_checked current aligns chosen call.checked.checks (erased call) converted

/-- The whole interpreted dependent body is pulled along the full argument
on the filler arity, with its original maps and motions. -/
abbrev pullback : Endpoint (roof call).resolution.arity := reindex body.endpoint binder.argument

abbrev pullbackMotion : Motions (pullback call binder body) := reindexMotions body.endpoint binder.argument paths

include generic in
theorem selected_family (X : P.models.Obj) :
    ((pullback call binder body).family X).reindex (selection call X) =
      Russell.decodeFibrant ((site.chart X).thenMap (result producer aligns (chosen := chosen)).name) :=
  selected_decoder call X body.endpoint binder.argument producer aligns (into.chart X)
    ((Russell.classify_decodeFibrant _).trans (congrArg (into.chart X).thenMap generic)) (binder.chart X)

end Binder

section OwnResult

abbrev ownCode : Term scope.total russellUniverse.{u} := Term.named (code call)

private theorem own_decoded (X : P.models.Obj) :
    (Russell.decodeFibrant (code call)).reindex (site.chart X) = (resultFamily call.checked).family X :=
  (Russell.decodeFibrant_reindex _ _).trans ((congrArg Russell.decodeFibrant (result_names call X).symm).trans
    (Russell.decodeFibrant_classify _))

/-- The motive's own result can be used as a decoded binder even when it
lies outside the active carrier. Its chart reads the complete payload. -/
def ownChart (X : P.models.Obj) :
    FamilyMap ((resultFamily call.checked).family X).family.projection
      (Russell.decodeFibrant (code call)).family.projection (site.chart X) :=
  (Russell.decodeFibrant (code call)).family.realizedMap (site.chart X)
    (congrArg Fibrant.family (own_decoded call X))

theorem ownChart_observes (X : P.models.Obj) :
    (ownChart call X).value.thenMap (Russell.decoded.reindexFamilyMap (code call)).value =
      (Russell.classifyTotal ((resultFamily call.checked).family X)).value :=
  (congrArg (ownChart call X).value.thenMap (classify_decoded (code call)).symm).trans
    (ambient_universal _ _ _ (own_decoded call X))

variable {chosen : MemberAt (code call)} (converted : host.identity.member (member call) = some chosen)

include converted in
theorem own_selected_chart (X : P.models.Obj) :
    (selection call X).thenMap (((roof call).read.map X).thenMap (ownChart call X).value) =
      (site.chart X).thenMap chosen.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let selected := (selection call X).apply point
  let value := ((roof call).read.map X).apply selected
  apply (Russell.decoded.reindexLift (code call)).ext
  · exact ((ownChart call X).over value).trans
      ((congrArg (site.chart X).apply (congrArg (fun map => (map.map X).apply selected) (roof_base call))).trans
        (chosen.atParameter ((site.chart X).apply point)).symm)
  · exact (congrArg (fun map => map.apply value) (ownChart_observes call X)).trans
      ((congrArg (fun map => map.apply point) (selected_observes call X)).trans
        (congrArg (fun map => map.apply ((site.chart X).apply point))
          (observed_conversion host.identity converted).symm))

variable {function : RawTerm} (producer : Producer host scope function)
  (aligns : producer.change.thenMap producer.domain.name = code call)
  (body : Endpoint (total (resultFamily call.checked) (resultMotion call.checked))) (paths : Motions body)

abbrev ownPullback := reindex body (roof call).read

abbrev ownPullbackMotion := reindexMotions body (roof call).read paths

include converted in
/-- Evaluate a dependent positive body directly at the original
localized result. The kernel-selected decoder comes from the very same
roof that carries the whole argument and all its fillers. -/
theorem own_selected_family (X : P.models.Obj)
    (named : (body.family X).classify = (ownChart call X).value.thenMap (producer.genericCode (ownCode call) aligns).name) :
    ((ownPullback call body).family X).reindex (selection call X) =
      Russell.decodeFibrant ((site.chart X).thenMap (producer.resultCode (ownCode call) aligns chosen).name) :=
  selected_decoder call X body (roof call).read producer aligns (ownChart call X).value named (own_selected_chart call converted X)

end OwnResult

section Native

variable {annotation : RawTerm} (target : CodeRead host site annotation)
  {chosen : MemberAt target.code.name} (converted : host.identity.member (member call) = some chosen)

private abbrev display := actual (P := P) target.index

include converted in
private theorem fits (X : P.models.Obj) {d : Nat} (point : ((roof call).resolution.arity.space X).At d) :
    Russell.decoded.projection.apply ((observation call X).apply point) =
      ((SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) target.index).family X).classify.apply
        (((base call).map X).apply point) := by
  obtain ⟨converts, _⟩ := (host.identity.member_eq_some (member call) chosen).mp converted
  have names := (congrArg (site.chart X).thenMap (host.identity.sound converts)).trans (target.agrees X)
  exact (congrArg (fun map => map.apply point) (observation_code call X)).trans
    ((congrArg (fun map => map.apply (((base call).map X).apply point)) names).trans
      (congrArg (fun map => map.apply (((base call).map X).apply point))
        (SignatureNativeCodeLineGeometry.classify_reindex _ _)).symm)

/-- Reinsert the whole filler payload at the actual represented target
index, before selecting a representative at any particular model. -/
def atTarget (X : P.models.Obj) : Map ((roof call).resolution.arity.space X)
    ((SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) target.index).family X).family.total :=
  liftMap (Russell.classifyLift _) ((base call).map X) (observation call X) (fits call target converted X)

abbrev TargetLaws := Compatible (atTarget call target converted) (display target).motion

variable (laws : TargetLaws call target converted)

private def displayed : Morphism (roof call).resolution.arity
    (total (SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) target.index) (display target).motion) :=
  ⟨atTarget call target converted, laws.natural, laws.preserves⟩

private theorem displayed_base : (displayed call target converted laws).thenMap
    (projection (SignatureNativePrefixNativePullbackDisplays.endpoint (P := P) target.index) (display target).motion) = base call :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (Russell.classifyLift _).lift_parameter _ _ (fits call target converted X point))

abbrev resolvedNative := (displayed call target converted laws).thenMap (display target).read

theorem resolved_native_observes (X : P.models.Obj) :
    ((resolvedNative call target converted laws).map X).thenMap (nativeObservation X) = observation call X := by
  exact (congrArg (atTarget call target converted X).thenMap ((display target).payload X)).trans
    (Map.equal_of_apply_eq fun point => (Russell.classifyLift _).lift_value _ _ (fits call target converted X point))

private theorem resolved_native_index : (resolvedNative call target converted laws).thenMap
    (SignatureNativePrefixExpressions.projection P.paths) = (base call).thenMap target.index :=
  (congrArg (displayed call target converted laws).thenMap ((display target).cartesian.square)).trans
    (congrArg (fun map => map.thenMap target.index) (displayed_base call target converted laws))

private abbrev indexFits (X : P.models.Obj) :=
  congrArg (fun map => map.map X) (resolved_native_index call target converted laws).symm

private def nativeArgument : Morphism (roof call).resolution.arity (opened target).input :=
  SignatureNativePrefixArityLimits.lift target.index (SignatureNativePrefixExpressions.projection P.paths)
    (base call) (resolvedNative call target converted laws) (indexFits call target converted laws)

private theorem nativeArgument_base (X : P.models.Obj) :
    ((nativeArgument call target converted laws).map X).thenMap ((site.selectedOld target.index).map X) =
      (base call).map X :=
  SignatureNativePrefixArityLimits.lift_left _ _ _ _ _ X

private theorem nativeArgument_member (X : P.models.Obj) :
    ((nativeArgument call target converted laws).map X).thenMap ((site.selectedMember target.index).map X) =
      (resolvedNative call target converted laws).map X :=
  SignatureNativePrefixArityLimits.lift_right _ _ _ _ _ X

/-- The localized J becomes a strict argument to the ordinary positive
binder over the same resolution. The chart comparison uses the exact
kernel choice only after the binder has been reached. -/
def nativeBinder : Binder call target.code chosen (opened target) where
  argument := nativeArgument call target converted laws
  chart X := by
    let read := (nativeArgument call target converted laws).map X
    let chosenInput := selection call X
    have old := (congrArg read.thenMap (site.positive_chart_old target.code target.index target.agrees X)).trans
      (congrArg (fun map => map.thenMap (site.chart X)) (nativeArgument_base call target converted laws X))
    have payload : (read.thenMap ((opened target).chart X)).thenMap
        (Russell.decoded.reindexFamilyMap target.code.name).value = observation call X :=
      (congrArg read.thenMap (site.positive_chart_payload target.code target.index target.agrees X)).trans
        ((congrArg (fun map => map.thenMap (nativeObservation (P := P) X))
          (nativeArgument_member call target converted laws X)).trans (resolved_native_observes call target converted laws X))
    apply Map.equal_of_apply_eq
    intro d point
    apply (Russell.decoded.reindexLift target.code.name).ext
    · exact (congrArg (fun map => map.apply (chosenInput.apply point)) old).trans
        (chosen.atParameter ((site.chart X).apply point)).symm
    · exact (congrArg (fun map => map.apply (chosenInput.apply point)) payload).trans
        ((congrArg (fun map => map.apply point) (selected_observes call X)).trans
          (congrArg (fun map => map.apply ((site.chart X).apply point))
            (observed_conversion host.identity converted).symm))

end Native

section Read

variable {annotation : RawTerm} (target : CodeRead host site annotation) (slots : CodeSlots host site)

/-- A checked generic result at the actual opened domain of the producer. -/
structure BodyRead {function : RawTerm} (producer : Producer host scope function)
    (aligns : producer.change.thenMap producer.domain.name = target.code.name) where
  source : RawTerm
  read : Read host (opened target) source
  generic : read.tree.evaluate.code.name = (producer.genericCode target.code aligns).name

/-- The reader retains the original J and the accepted generic body
together with the native argument on the full resolution. -/
structure Application (function : RawTerm) where
  producer : Producer host scope function
  aligns : producer.change.thenMap producer.domain.name = target.code.name
  chosen : MemberAt target.code.name
  converted : host.identity.member (member call) = some chosen
  laws : TargetLaws call target converted
  genericBody : BodyRead target producer aligns

namespace Application

variable {call target} {function : RawTerm} (read : Application call target function)

abbrev binder := nativeBinder call target read.converted read.laws

abbrev body := read.genericBody.read.tree.evaluate

abbrev endpoint := pullback call read.binder read.body

abbrev motion := pullbackMotion call read.binder read.body (read.genericBody.read.tree.motions read.genericBody.read.leaves)

abbrev result := read.producer.resultCode target.code read.aligns read.chosen

theorem checked : RawTerm.code host scope (.positiveApply function (.memberJ domain first motive method last proof)) = some read.result :=
  result_checked call read.converted read.producer read.aligns

theorem selected (X : P.models.Obj) : (read.endpoint.family X).reindex (selection call X) =
    Russell.decodeFibrant ((site.chart X).thenMap read.result.name) :=
  selected_family call read.binder read.producer read.aligns read.body read.genericBody.generic X

/-- The argument is still a roof over the original site. It may be
composed with any further strict or localized computation on the binder. -/
def argumentRoof : Roof site.input (opened target).input :=
  ⟨(roof call).resolution, read.binder.argument⟩

theorem argument_evaluates (X : P.models.Obj) :
    (evaluateLocalized X).map read.argumentRoof.localizedMap =
      Carrier.graph ((selection call X).thenMap (read.binder.argument.map X)) :=
  SignatureNativeLocalizedFillerEvaluation.evaluate_section read.argumentRoof X (selection call X) (selection_base call X)

/-- Ordinary code reading additionally requires the entire action and
motion to descend through the same original resolution. -/
structure Descends (endpoint : Endpoint site.input) (motion : Motions endpoint) : Prop where
  endpoint_eq : reindex endpoint (base call) = read.endpoint
  motion_eq : HEq (reindexMotions endpoint (base call) motion) read.motion

variable {endpoint : Endpoint site.input} {motion : Motions endpoint} (descends : Descends read endpoint motion)

include descends in
private theorem descent_names (X : P.models.Obj) :
    (endpoint.family X).classify = (site.chart X).thenMap read.result.name := by
  have recovered : (read.endpoint.family X).reindex (selection call X) = endpoint.family X :=
    (congrArg (fun entry : Endpoint (roof call).resolution.arity => (entry.family X).reindex (selection call X))
      descends.endpoint_eq.symm).trans
      (((endpoint.family X).reindex_compose ((base call).map X) (selection call X)).trans
        ((congrArg (endpoint.family X).reindex (selection_base call X)).trans (endpoint.family X).reindex_identity))
  exact (congrArg Fibrant.classify (recovered.symm.trans (read.selected X))).trans (Russell.classify_decodeFibrant _)

private def descendedMeaning : Meaning host site (.positiveApply function (.memberJ domain first motive method last proof)) :=
  ⟨read.result, read.checked, Action.ofEndpoint site endpoint (descent_names read descends)⟩

private theorem descendedEndpoint : (descendedMeaning read descends).endpoint = endpoint :=
  Action.ofEndpoint_exact site endpoint (descent_names read descends)

def descend : Read host site (.positiveApply function (.memberJ domain first motive method last proof)) :=
  Read.known (descendedMeaning read descends) ((descendedEndpoint read descends).symm ▸ motion)

theorem descend_pulls_back : reindex (descend read descends).tree.evaluate.endpoint (base call) = read.endpoint :=
  (congrArg (fun entry => reindex entry (base call)) (descendedEndpoint read descends)).trans descends.endpoint_eq

theorem descend_motion : HEq
    (reindexMotions (descend read descends).tree.evaluate.endpoint (base call)
      ((descend read descends).tree.motions (descend read descends).leaves)) read.motion := by
  have carried : HEq (reindexMotions (descendedMeaning read descends).endpoint (base call)
      ((descendedEndpoint read descends).symm ▸ motion)) (reindexMotions endpoint (base call) motion) := by
    generalize descendedEndpoint read descends = same
    generalize (descendedMeaning read descends).endpoint = pulled at same
    cases same
    rfl
  exact carried.trans descends.motion_eq

/-- If a previously interpreted code is available, test for descent of
the full geometry along the resolution before returning an ordinary read. -/
def checkDescent (endpoint : Endpoint site.input) (motion : Motions endpoint) :
    Option {selected : Read host site (.positiveApply function (.memberJ domain first motive method last proof)) //
      ∃ descent : Descends read endpoint motion, selected = descend read descent} := by
  classical
  exact if descent : Descends read endpoint motion then some ⟨descend read descent, ⟨descent, rfl⟩⟩ else none

theorem checkDescent_exact (endpoint : Endpoint site.input) (motion : Motions endpoint) :
    (checkDescent read endpoint motion).isSome ↔ Descends read endpoint motion := by
  classical
  unfold checkDescent
  split <;> simp_all

end Application

variable {function : RawTerm}

abbrev BodyReader := (producer : Producer host scope function) →
  (aligns : producer.change.thenMap producer.domain.name = target.code.name) → Option (BodyRead target producer aligns)

variable (readBody : BodyReader target (function := function))

/-- Run the kernel conversion and check transport on the entire filler
resolution. The generic body is read in the ordinary positive binder. -/
def readWith : Option (Application call target function) := by
  classical
  exact (readProducer host scope function).bind fun producer =>
    if aligns : producer.change.thenMap producer.domain.name = target.code.name then
      (host.identity.member (member call)).attach.bind fun selected =>
        if laws : TargetLaws call target selected.property then
          (readBody producer aligns).map fun body => ⟨producer, aligns, selected.val, selected.property, laws, body⟩
        else none
    else none

theorem readWith_replays (read : Application call target function)
    (found : readBody read.producer read.aligns = some read.genericBody) : readWith call target readBody = some read := by
  classical
  unfold readWith
  rw [readProducer_replays read.producer, Option.bind_some, dite_eq_left read.aligns,
    Option.attach_eq_some _ ⟨read.chosen, read.converted⟩]
  simp only [Option.bind_some, dite_eq_left read.laws, found, Option.map_some]

/-- In particular, recover the generic body from an earlier installed
code slot using the normal captured-application lookup. -/
def readAt (function : RawTerm) : Option (Application call target function) :=
  readWith call target (function := function) fun producer aligns =>
    (capture (slots.positive target.code target.index target.agrees) (producer.genericCode target.code aligns).name).map
      fun captured => ⟨.variable captured.address, captured.read, captured.named⟩

theorem readAt_complete (read : Application call target function)
    (captured : Captured (slots.positive target.code target.index target.agrees)
      (read.producer.genericCode target.code read.aligns).name) : (readAt call target slots function).isSome := by
  obtain ⟨found, atSlot⟩ := SignatureNativeRawCapturedApplications.capture_complete captured
  let selected := { read with genericBody := ⟨.variable found.address, found.read, found.named⟩ }
  unfold readAt
  rw [readWith_replays call target _ selected (by simp only [selected, atSlot, Option.map_some])]
  rfl

end Read

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedPositiveMemberJ
