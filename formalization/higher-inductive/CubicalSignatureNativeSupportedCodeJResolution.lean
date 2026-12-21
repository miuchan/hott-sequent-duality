import CubicalSignatureNativeSupportedBasedCodeMotive
import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativeCodeEndpointTransport

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeJResolution

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism)
open SignatureNativePrefixShapePullbacks (compatibility_pullback path_pullback)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center NativePath opened arity chart refl contract reached
  actualAt actualAt_prior actualAt_chart contract_false contract_true chart_contraction chart_reflexivity chart_reached)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection liftValue liftValue_over lifted_name)
open SignatureNativePrefixFillerArities (request lower upper upper_over)
open SignatureNativePrefixFillerMotiveBaseChange (selected selected_argument selectedBox)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeCodeEndpointTransport (endpointCode opened_endpoint)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureBasedSourceReindex (universeRead kernel_output)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}

/-- A represented motive over a supported lexical chart keeps its
original raw code, actual endpoint action, whole motion and matching. -/
structure Body (host : Host.{u}) (site : Site P scope) (source : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  endpoint : Endpoint site.input
  motion : Motions endpoint
  names : ∀ X, (endpoint.family X).classify = (site.chart X).thenMap code.name
  matching : EndpointSupport P endpoint

namespace Body

section Endpoint

variable {host : Host.{u}} {site : Site P scope} {U : Universe P} {code : Term scope.total russellUniverse.{u}}
  (center : Center site U code) (display : Endpoint U.arity) (motion : Motions display)
  (names : ∀ X, (display.family X).classify = U.observe X) (matching : EndpointSupport P display)

def endpointOf : Body host (opened center) (.variable 1) where
  code := Term.named ((SignatureLexical.boundCodeLine code.name).endpoint true)
  checked := rfl
  endpoint := reindex display (reached center)
  motion := reindexMotions display (reached center) motion
  names X := (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
    ((congrArg ((reached center).map X).thenMap (names X)).trans
      (Map.equal_of_apply_eq fun point => (chart_reached center X point).symm))
  matching := reindexSupport (reached center) display (opened center).supported U.supported matching

end Endpoint

variable {host : Host.{u}} {site : Site P scope} {U : Universe P} {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof) (center : Center site U found.first)
  (display : Endpoint U.arity) (motion : Motions display)
  (names : ∀ X, (display.family X).classify = U.observe X) (matching : EndpointSupport P display)

/-- The fresh endpoint code inherits the actual upper-end display and
its matching, even when the based arity is supported through a resolution. -/
def upperEndpoint : Body host (opened center) (.variable 1) :=
  endpointOf center display motion names matching

end Body

variable {host : Host.{u}} {site : Site P scope} {U : Universe P} {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof) (center : Center site U found.first)
  (body : Body host (opened center) motive)

/-- A native call and its strict method use the real earlier resolved
arity. Their lexical observations can be tested at the selected probes. -/
structure Prepared where
  path : NativePath center
  method : Morphism site.input (total body.endpoint body.motion)
  method_over : method.thenMap (projection body.endpoint body.motion) = refl center

namespace Prepared

variable {found center body} (prepared : Prepared found center body)

private abbrev data (read : Elimination host scope start motive method endpoint proof) := read.fixed.premises.data
private abbrev over (read : Body host (opened center) motive) := projection read.endpoint read.motion

abbrev called := actualAt center prepared.path

abbrev resultDisplay := reindex body.endpoint (called prepared)

abbrev resultMotion := reindexMotions body.endpoint (called prepared) body.motion

def resultSupport : EndpointSupport P (resultDisplay prepared) :=
  reindexSupport (called prepared) body.endpoint site.supported (opened center).supported body.matching

abbrev trace := (called prepared).thenMap (contract center)

private theorem starts : prepared.method.thenMap (over body) =
    (trace prepared).thenMap (endpointMorphism (arity center) false) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let atCall := ((called prepared).map X).apply point
  have methodIndex := congrArg (fun map => (map.map X).apply point) prepared.method_over
  have lower := congrArg (fun map => (map.map X).apply atCall) (contract_false center)
  have base := congrArg (fun map => (map.map X).apply point) (actualAt_prior center prepared.path)
  exact methodIndex.trans (lower.trans (congrArg ((refl center).map X).apply base)).symm

/-- Form the literal native filler on this supported arity. Its
denominator is uniform at each actual native model. -/
def resolution : Resolution site.input :=
  Resolution.ofFiller (over body) prepared.method (trace prepared) (starts prepared) (fun X => (body.endpoint.family X).kan)

def supported : P.Supported (resolution prepared).arity :=
  fun a b fib =>
    let cone := (P.pullback a b fib).1.cone
    let basedSupport := (opened center).supported a b fib
    let bodySupport := body.matching a b fib
    let relative := compatibility_pullback cone (over body) (endpointMorphism (arity center) false)
      bodySupport (path_pullback cone basedSupport) basedSupport
    compatibility_pullback cone (request (over body) prepared.method (trace prepared) (starts prepared))
      (lower (over body)) (site.supported a b fib) (path_pullback cone bodySupport) relative

def select (X : P.models.Obj) : Map (site.input.space X) ((resolution prepared).arity.space X) :=
  selected (over body) prepared.method (trace prepared) (starts prepared) X (body.endpoint.family X).kan

theorem select_over (X : P.models.Obj) : (select prepared X).thenMap ((resolution prepared).toArgument.map X) = Map.identityMap _ :=
  selected_argument (over body) prepared.method (trace prepared) (starts prepared) X (body.endpoint.family X).kan

def whole : Morphism (resolution prepared).arity (pathShape (total body.endpoint body.motion)) :=
  SignatureNativePrefixFillerArities.whole (over body) prepared.method (trace prepared) (starts prepared)

theorem whole_cap : (whole prepared).thenMap (endpointMorphism (total body.endpoint body.motion) false) =
    (resolution prepared).toArgument.thenMap prepared.method :=
  SignatureNativePrefixFillerArities.whole_cap _ _ _ _

abbrev upperValue := upper (over body) prepared.method (trace prepared) (starts prepared)

private theorem upper_over_call : (upperValue prepared).thenMap (over body) =
    (resolution prepared).toArgument.thenMap (called prepared) := by
  refine (upper_over (over body) prepared.method (trace prepared) (starts prepared)).trans ?_
  let request := (resolution prepared).toArgument.thenMap (called prepared)
  exact (congrArg request.thenMap (contract_true center)).trans (Morphism.ext (funext fun _ => rfl))

def roof : Roof site.input (pulledTotal body.endpoint body.motion (called prepared)) :=
  ⟨resolution prepared,
    liftValue body.endpoint body.motion (called prepared) (resolution prepared).toArgument
      (upperValue prepared) (upper_over_call prepared)⟩

theorem roof_over : (roof prepared).read.thenMap (pulledProjection body.endpoint body.motion (called prepared)) =
    (resolution prepared).toArgument :=
  liftValue_over _ _ _ _ _ _

variable (X : P.models.Obj)

private theorem chosen_family : (data found).family.reindex (chart center X) = body.endpoint.family X :=
  let codeEq := found.fixed.premises.code_exact.trans
    (congrArg Term.name (Option.some.inj (found.fixed.premises.codeAt.symm.trans body.checked)))
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun code => Russell.decodeFibrant ((chart center X).thenMap code)) codeEq).trans
      ((congrArg Russell.decodeFibrant (body.names X).symm).trans (Russell.decodeFibrant_classify _)))

def readMotive : FamilyMap (body.endpoint.family X).family.projection (data found).family.family.projection (chart center X) :=
  (data found).family.family.realizedMap (chart center X) (congrArg Fibrant.family (chosen_family (found := found) (center := center) (body := body) X))

private theorem realized_preserves {A D : Context.{u}} (family : Fibrant.{u+1,u} D) (map : Map A D)
    {typed : Fibrant.{u+1,u} A} (agrees : family.reindex map = typed) :
    (family.family.realizedMap map (congrArg Fibrant.family agrees)).Preserves typed.kan family.kan := by
  cases agrees
  exact (family.family.reindexLift map).liftKan_preserves family.kan

theorem readMotive_preserves : (readMotive (found := found) (center := center) (body := body) X).Preserves
    (body.endpoint.family X).kan (data found).family.kan :=
  realized_preserves _ _ (chosen_family (found := found) (center := center) (body := body) X)

private theorem motive_observes : (readMotive (found := found) (center := center) (body := body) X).value.thenMap
    (universeRead (data found).code) = (Russell.classifyTotal (body.endpoint.family X)).value :=
  (congrArg (readMotive (found := found) (center := center) (body := body) X).value.thenMap
    (classify_decoded (data found).code).symm).trans
      (ambient_universal _ _ _ (chosen_family (found := found) (center := center) (body := body) X))

section Selected

variable {d : Nat} (point : (site.input.space X).At d)

abbrev PathObserved := (U.observe X).apply ((prepared.path.value.map X).apply point) =
  found.selected.line.value ((site.chart X).apply point)

abbrev MethodObserved := (Russell.classifyTotal (body.endpoint.family X)).value.apply ((prepared.method.map X).apply point) =
  (universeRead (data found).code).apply ((data found).method.apply ((site.chart X).apply point))

private theorem method_read (observes : MethodObserved prepared X point) :
    (readMotive (found := found) (center := center) (body := body) X).value.apply ((prepared.method.map X).apply point) =
      (data found).method.apply ((site.chart X).apply point) := by
  let previous := (prepared.method.map X).apply point
  let reading := readMotive (found := found) (center := center) (body := body) X
  let name := (site.chart X).apply point
  apply (Russell.classifyLift (data found).family).ext
  · have methodIndex := congrArg (fun map => (map.map X).apply point) prepared.method_over
    exact (reading.over previous).trans ((congrArg (chart center X).apply methodIndex).trans
      ((congrArg (fun map => map.apply point) (chart_reflexivity center X)).trans ((data found).method_at name).symm))
  · let decoding := classify_decoded (data found).code
    exact (congrArg (fun map => map.apply (reading.value.apply previous)) decoding).trans
      ((congrArg (fun map => map.apply previous) (motive_observes (found := found) (center := center) (body := body) X)).trans
        (observes.trans (congrArg (fun map => map.apply ((data found).method.apply name)) decoding).symm))

private abbrev lexicalArgument := found.fixed.result.arguments.identity.apply ((site.chart X).apply point)

private theorem kernel_chart (pathReads : PathObserved prepared X point) :
    (chart center X).apply (((called prepared).map X).apply point) = lexicalArgument (found := found) X point :=
  (actualAt_chart found center prepared.path X point pathReads).trans
    (congrArg (fun args => args.identity.apply ((site.chart X).apply point)) found.selected_arguments.symm)

private theorem selected_box (pathReads : PathObserved prepared X point) (methodReads : MethodObserved prepared X point) :
    (readMotive (found := found) (center := center) (body := body) X).mapBox
      (selectedBox (over body) prepared.method (trace prepared) (starts prepared) X point) =
    (data found).decoded.motive.box (lexicalArgument (found := found) X point) := by
  apply Box.ext_components
  · exact (chart_contraction center X (((called prepared).map X).apply point)).trans
      (congrArg (SignatureNativeSupportedBasedCodeMotive.binder (code := found.first)).pointed.contraction
        (kernel_chart prepared X point pathReads))
  · rfl
  · exact (method_read prepared X point methodReads).trans
      (congrArg (data found).method.apply (found.fixed.result.arguments.parameter_at ((site.chart X).apply point))).symm
  · intro e sub _ visible
    exact (Extent.empty_elim visible).elim

/-- At any probe with the original proof and method observations, the
chosen complete native fill is precisely the actual lexical kernel line. -/
theorem selected_whole (pathReads : PathObserved prepared X point) (methodReads : MethodObserved prepared X point) :
    (readMotive (found := found) (center := center) (body := body) X).value.apply
      (((whole prepared).map X).apply ((select prepared X).apply point)) =
    (data found).decoded.motive.filler (lexicalArgument (found := found) X point) := by
  let box := selectedBox (over body) prepared.method (trace prepared) (starts prepared) X point
  exact (FamilyMap.Preserves.filling (readMotive (found := found) (center := center) (body := body) X)
    (readMotive_preserves (found := found) (center := center) (body := body) X)
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)).trans
      ((data found).family.kan.cchmFilling.fill_equal (selected_box prepared X point pathReads methodReads) _ _)

private theorem selected_upper (pathReads : PathObserved prepared X point) (methodReads : MethodObserved prepared X point) :
    (readMotive (found := found) (center := center) (body := body) X).value.apply
      (((upperValue prepared).map X).apply ((select prepared X).apply point)) =
      ((data found).elimination found.fixed.result.arguments).apply ((site.chart X).apply point) := by
  let line := ((whole prepared).map X).apply ((select prepared X).apply point)
  let view := (readMotive (found := found) (center := center) (body := body) X).value
  exact (view.natural line (CubeSub.close true)).symm.trans
    ((congrArg (fun fill => (data found).family.family.total.restrict fill (CubeSub.close true))
      (selected_whole prepared X point pathReads methodReads)).trans
      ((data found).family.kan.cchmFilling.upper ((data found).decoded.motive.box (lexicalArgument (found := found) X point))
        (Extent.empty_allowed d)))

/-- The original kernel-selected member is recovered in the whole
universal decoded chart at the selected earlier probe. -/
theorem selected_observes (pathReads : PathObserved prepared X point) (methodReads : MethodObserved prepared X point) :
    (Russell.classifyTotal ((resultDisplay prepared).family X)).value.apply
      (((roof prepared).read.map X).apply ((select prepared X).apply point)) =
    (observeMember (jMember found)).apply ((site.chart X).apply point) := by
  let chosen := (select prepared X).apply point
  let upper := ((upperValue prepared).map X).apply chosen
  let decoded := universeRead (data found).code
  have original := found.result_observation
  rw [← found.fixed.same, kernel_output, ← found.selected_arguments] at original
  exact (congrArg (fun map => map.apply chosen) (lifted_name body.endpoint body.motion (called prepared)
    (resolution prepared).toArgument (upperValue prepared) (upper_over_call prepared) X)).trans
    ((congrArg (fun map => map.apply upper) (motive_observes (found := found) (center := center) (body := body) X).symm).trans
      ((congrArg decoded.apply (selected_upper prepared X point pathReads methodReads)).trans
        (congrArg (fun map => map.apply ((site.chart X).apply point)) (Option.some.inj original).symm)))

theorem selected_code (pathReads : PathObserved prepared X point) (methodReads : MethodObserved prepared X point) :
    ((resultDisplay prepared).family X).classify.apply point = (jCode found).apply ((site.chart X).apply point) := by
  let chosen := (select prepared X).apply point
  let terminal := ((roof prepared).read.map X).apply chosen
  let family := (resultDisplay prepared).family X
  have atBase : family.family.projection.apply terminal = point :=
    (congrArg (fun map => (map.map X).apply chosen) (roof_over prepared)).trans
      (congrArg (fun map => map.apply point) (select_over prepared X))
  let named := (site.chart X).apply point
  let lexical := (jMember found).term.name.apply named
  have lexicalBase := ((Russell.decoded.reindexFamilyMap (jCode found)).over lexical).trans
    (congrArg (jCode found).apply ((jMember found).atParameter named))
  exact (congrArg family.classify.apply atBase.symm).trans (((Russell.classifyTotal family).over terminal).symm.trans
    ((congrArg Russell.decoded.projection.apply (selected_observes prepared X point pathReads methodReads)).trans lexicalBase))

end Selected

end Prepared

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeJResolution
