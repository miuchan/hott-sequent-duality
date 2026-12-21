import CubicalSignatureNativeLocalizedPointSelection
import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativePrefixShapePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeDependentCodeJResolution

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism)
open SignatureNativePrefixShapePullbacks (path_pullback compatibility_pullback)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath arity opened chart contract refl prior binder actual
  actual_prior actual_chart chart_contraction chart_reflexivity)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection liftValue liftValue_over lifted_name)
open SignatureNativePrefixFillerArities (argument request lower upper upper_over)
open SignatureNativePrefixFillerMotiveBaseChange (selected selected_argument selectedBox)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixResolvedCodeJ (readMotive readMotive_preserves chosen_family)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeResolutionLocalization (Roof)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureBasedSourceReindex (memberCoordinates universeRead kernel_output)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method reached proof : RawTerm}
  (first : Selection site) (found : Elimination host scope start motive method reached proof)
  (center : Center host site U start found.first) (body : Meaning host (opened center) motive) (motion : Motions body.endpoint)

/-- The later method is evaluated on all of the preceding resolved
arguments. Its selected value is the original prepared kernel method. -/
structure Prepared where
  path : CallPath found center
  cap : Morphism first.resolution.arity (total body.endpoint motion)
  cap_over : cap.thenMap (projection body.endpoint motion) = first.resolution.toArgument.thenMap (refl center)
  cap_reads : ∀ X, ((first.select X).thenMap (cap.map X)).thenMap (readMotive found center body X).value =
    (site.chart X).thenMap found.fixed.premises.data.method
  matching : EndpointSupport P body.endpoint

namespace Prepared

variable {first found center body motion} (prepared : Prepared first found center body motion)

private abbrev called := actual found center prepared.path

def trace : Morphism first.resolution.arity (pathShape (arity center)) :=
  (first.resolution.toArgument.thenMap (called prepared)).thenMap (contract center)

private theorem starts : prepared.cap.thenMap (projection body.endpoint motion) =
    (trace prepared).thenMap (endpointMorphism (arity center) false) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let base := (first.resolution.toArgument.map X).apply point
  let atCall := ((called prepared).map X).apply base
  have old : ((prepared.cap.thenMap (projection body.endpoint motion)).map X).apply point =
      ((refl center).map X).apply base :=
    congrArg (fun map => (map.map X).apply point) prepared.cap_over
  have lower := congrArg (fun map => (map.map X).apply atCall)
    (SignatureNativePrefixBasedContext.contraction_false _ _ _ _)
  have same := congrArg (fun map => (map.map X).apply base) (actual_prior found center prepared.path)
  exact old.trans (lower.trans (congrArg ((refl center).map X).apply same)).symm

/-- The literal later filler is relative to the entire prior resolution. -/
def later : Resolution first.resolution.arity :=
  Resolution.ofFiller (projection body.endpoint motion) prepared.cap (trace prepared) (starts prepared)
    (fun X => (body.endpoint.family X).kan)

def laterSupported : P.Supported (later prepared).arity :=
  fun a b fib =>
    let cone := (P.pullback a b fib).1.cone
    let openedSupport := P.generated_supported (opened center).generated a b fib
    let motiveSupport := prepared.matching a b fib
    let relative := compatibility_pullback cone (projection body.endpoint motion) (endpointMorphism (arity center) false)
      motiveSupport (path_pullback cone openedSupport) openedSupport
    compatibility_pullback cone (request (projection body.endpoint motion) prepared.cap (trace prepared)
      (starts prepared)) (lower (projection body.endpoint motion))
      (first.supported a b fib) (path_pullback cone motiveSupport) relative

def laterSelect (X : P.models.Obj) :
    Map (first.resolution.arity.space X) ((later prepared).arity.space X) :=
  selected (projection body.endpoint motion) prepared.cap (trace prepared) (starts prepared) X
    (body.endpoint.family X).kan

theorem laterSelect_over (X : P.models.Obj) :
    (laterSelect prepared X).thenMap
      ((later prepared).toArgument.map X) = Map.identityMap _ :=
  selected_argument (projection body.endpoint motion) prepared.cap (trace prepared)
    (starts prepared) X (body.endpoint.family X).kan

/-- Compose the two actual uniform denominators and select the later
kernel filler at the earlier selected argument in each model. -/
def selection : Selection site :=
  first.extend (later prepared) (laterSupported prepared)
    (fun X => (first.select X).thenMap (laterSelect prepared X))
    (fun X => congrArg (first.select X).thenMap (laterSelect_over prepared X))

abbrev resolution := (selection prepared).resolution

abbrev previous := (later prepared).toArgument

theorem previous_over : (previous prepared).thenMap first.resolution.toArgument =
    (resolution prepared).toArgument := rfl

theorem previous_reads {T : Shape P.paths} (payload : Morphism first.resolution.arity T) (X : P.models.Obj) :
    ((selection prepared).select X).thenMap
      (((previous prepared).thenMap payload).map X) =
    (first.select X).thenMap (payload.map X) :=
  congrArg (fun map => map.thenMap (payload.map X))
    (congrArg (first.select X).thenMap (laterSelect_over prepared X))

def whole : Morphism (resolution prepared).arity (pathShape (total body.endpoint motion)) :=
  SignatureNativePrefixFillerArities.whole (projection body.endpoint motion) prepared.cap (trace prepared)
    (starts prepared)

/-- The lower face is the actual dependent cap on every earlier filler. -/
theorem whole_cap : (whole prepared).thenMap (endpointMorphism (total body.endpoint motion) false) =
    (previous prepared).thenMap prepared.cap :=
  SignatureNativePrefixFillerArities.whole_cap _ _ _ _

theorem whole_base : (whole prepared).thenMap (pathMorphism (projection body.endpoint motion)) =
    (previous prepared).thenMap (trace prepared) :=
  SignatureNativePrefixFillerArities.whole_base _ _ _ _

abbrev upperValue := upper (projection body.endpoint motion) prepared.cap (trace prepared) (starts prepared)

theorem upper_index : (upperValue prepared).thenMap (projection body.endpoint motion) =
    (resolution prepared).toArgument.thenMap (called prepared) := by
  have ends := upper_over (projection body.endpoint motion) prepared.cap (trace prepared) (starts prepared)
  refine ends.trans ?_
  let use := (resolution prepared).toArgument.thenMap (called prepared)
  exact (congrArg use.thenMap (SignatureNativePrefixBasedContext.contraction_true _ _ _ _)).trans
    (Morphism.ext (funext fun _ => rfl))

/-- The upper value lives in the motive specialized to the actual
written endpoint and proof of the later invocation. -/
def roof : Roof site.input (pulledTotal body.endpoint motion (called prepared)) :=
  ⟨resolution prepared,
    liftValue body.endpoint motion (called prepared) (resolution prepared).toArgument
      (upperValue prepared) (upper_index prepared)⟩

theorem roof_over : (roof prepared).read.thenMap
    (pulledProjection body.endpoint motion (called prepared)) =
      (resolution prepared).toArgument :=
  liftValue_over _ _ _ _ _ _

private abbrev data (outer : Elimination host scope start motive method reached proof) := outer.fixed.premises.data

variable (X : P.models.Obj)

private abbrev basePoint (earlier : Selection site) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :=
  (earlier.select X).apply point
private abbrev lexicalArgument (outer : Elimination host scope start motive method reached proof) (X : P.models.Obj)
    {d : Nat} (point : (site.input.space X).At d) :=
  outer.fixed.result.arguments.identity.apply ((site.chart X).apply point)

private theorem selected_box {d : Nat} (point : (site.input.space X).At d) :
    (readMotive found center body X).mapBox (selectedBox (projection body.endpoint motion) prepared.cap (trace prepared)
      (starts prepared) X (basePoint first X point)) =
      (data found).decoded.motive.box (lexicalArgument found X point) := by
  apply Box.ext_components
  · let called := called prepared
    let sample := (called.map X).apply point
    let names := chart center X
    have baseReads : (first.resolution.toArgument.map X).apply (basePoint first X point) = point :=
      congrArg (fun map => map.apply point) (first.over X)
    have callReads : names.apply sample = lexicalArgument found X point :=
      (congrArg (fun map => map.apply point) (actual_chart found center prepared.path X)).trans
        (congrArg (fun args => args.identity.apply ((site.chart X).apply point)) found.selected_arguments.symm)
    exact (congrArg (fun name => names.apply (((contract center).map X).apply ((called.map X).apply name))) baseReads).trans
      ((chart_contraction center X sample).trans (congrArg (binder (code := found.first)).pointed.contraction callReads))
  · rfl
  · exact (congrArg (fun map => map.apply point) (prepared.cap_reads X)).trans
      (congrArg (data found).method.apply (found.fixed.result.arguments.parameter_at ((site.chart X).apply point))).symm
  · intro e sub _ visible
    exact (Extent.empty_elim visible).elim

/-- The selected later fill reads the actual entire kernel line,
using the original prepared method at the earlier selected choice. -/
theorem selected_whole {d : Nat} (point : (site.input.space X).At d) :
    (readMotive found center body X).value.apply
      (((whole prepared).map X).apply
        (((selection prepared).select X).apply point)) =
    (data found).decoded.motive.filler (lexicalArgument found X point) := by
  let box := selectedBox (projection body.endpoint motion) prepared.cap (trace prepared)
    (starts prepared) X (basePoint first X point)
  exact (FamilyMap.Preserves.filling (readMotive found center body X) (readMotive_preserves found center body X)
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)).trans
      ((data found).family.kan.cchmFilling.fill_equal (selected_box prepared X point) _ _)

private theorem selected_upper : ((selection prepared).select X).thenMap
    (((upperValue prepared).map X).thenMap (readMotive found center body X).value) =
    (site.chart X).thenMap ((data found).elimination found.fixed.result.arguments) := by
  apply Map.equal_of_apply_eq
  intro d point
  let sample := ((selection prepared).select X).apply point
  let path := ((whole prepared).map X).apply sample
  let value := (readMotive found center body X).value
  exact (value.natural path (CubeSub.close true)).symm.trans
    ((congrArg (fun line => (data found).family.family.total.restrict line (CubeSub.close true))
      (selected_whole prepared X point)).trans
      ((data found).family.kan.cchmFilling.upper ((data found).decoded.motive.box (lexicalArgument found X point))
        (Extent.empty_allowed d)))

private theorem motive_observes : (readMotive found center body X).value.thenMap (universeRead (data found).code) =
    (Russell.classifyTotal (body.endpoint.family X)).value :=
  (congrArg (readMotive found center body X).value.thenMap (classify_decoded (data found).code).symm).trans
    (ambient_universal _ _ _ (chosen_family found center body X))

/-- Prepare the later cap from its full universal decoded observation.
The original reflexivity index identifies the other Cartesian coordinate. -/
def ofObservation (path : CallPath found center) (cap : Morphism first.resolution.arity (total body.endpoint motion))
    (capOver : cap.thenMap (projection body.endpoint motion) = first.resolution.toArgument.thenMap (refl center))
    (observes : ∀ X, ((first.select X).thenMap (cap.map X)).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (site.chart X).thenMap ((data found).method.thenMap (universeRead (data found).code)))
    (matching : EndpointSupport P body.endpoint) : Prepared first found center body motion where
  path := path
  cap := cap
  cap_over := capOver
  matching := matching
  cap_reads X := by
    apply Map.equal_of_apply_eq
    intro d point
    let selected := (first.select X).apply point
    let value := (cap.map X).apply selected
    let reading := readMotive found center body X
    let name := (site.chart X).apply point
    apply (Russell.classifyLift (data found).family).ext
    · have baseReads : (first.resolution.toArgument.map X).apply selected = point :=
        congrArg (fun map => map.apply point) (first.over X)
      have index : (body.endpoint.family X).family.projection.apply value = ((refl center).map X).apply point :=
        (congrArg (fun map => (map.map X).apply selected) capOver).trans (congrArg ((refl center).map X).apply baseReads)
      exact (reading.over value).trans ((congrArg (chart center X).apply index).trans
        ((congrArg (fun map => map.apply point) (chart_reflexivity center X)).trans ((data found).method_at name).symm))
    · let decoding := classify_decoded (data found).code
      have payload := (congrArg ((first.select X).thenMap (cap.map X)).thenMap
        (motive_observes (found := found) (center := center) (body := body) X)).trans (observes X)
      exact (congrArg (fun map => map.apply (reading.value.apply value)) decoding).trans
        ((congrArg (fun map => map.apply point) payload).trans
          (congrArg (fun map => map.apply ((data found).method.apply name)) decoding).symm)

abbrev resultDisplay := reindex body.endpoint (called prepared)

abbrev resultMotion := reindexMotions body.endpoint (called prepared) motion

def resultSupported : EndpointSupport P (resultDisplay prepared) :=
  reindexSupport (called prepared) body.endpoint (P.generated_supported site.generated)
    (P.generated_supported (opened center).generated) prepared.matching

/-- The dependent roof reads the original kernel-selected member in its
complete Russell chart after selecting both actual filler stages. -/
theorem selected_observes : ((selection prepared).select X).thenMap
    (((roof prepared).read.map X).thenMap
      (Russell.classifyTotal ((resultDisplay prepared).family X)).value) =
    (site.chart X).thenMap (observeMember (jMember found)) := by
  let select := (selection prepared).select X
  let upper := (upperValue prepared).map X
  let decoded := universeRead (data found).code
  have original := found.result_observation
  rw [← found.fixed.same, kernel_output, ← found.selected_arguments] at original
  exact (congrArg select.thenMap (lifted_name body.endpoint motion (called prepared)
    (resolution prepared).toArgument (upperValue prepared)
    (upper_index prepared) X)).trans
    ((congrArg (fun map => select.thenMap (upper.thenMap map)) (motive_observes (found := found) (center := center) (body := body) X).symm).trans
      ((congrArg (fun map => map.thenMap decoded) (selected_upper prepared X)).trans
        (congrArg (site.chart X).thenMap (Option.some.inj original).symm)))

/-- The selected dependent motive has the original complete lexical
classifier at every model and cubical probe. -/
theorem result_names : ((resultDisplay prepared).family X).classify = (site.chart X).thenMap (jCode found) := by
  apply Map.equal_of_apply_eq
  intro d point
  let chosen := ((selection prepared).select X).apply point
  let member := ((roof prepared).read.map X).apply chosen
  let family := (resultDisplay prepared).family X
  have base : family.family.projection.apply member = point :=
    (congrArg (fun map => (map.map X).apply chosen) (roof_over prepared)).trans
      (congrArg (fun map => map.apply point) ((selection prepared).over X))
  let payload := (jMember found).term.name.apply ((site.chart X).apply point)
  have lexicalBase := ((Russell.decoded.reindexFamilyMap (jCode found)).over payload).trans
    (congrArg (jCode found).apply ((jMember found).atParameter ((site.chart X).apply point)))
  exact (congrArg family.classify.apply base.symm).trans (((Russell.classifyTotal family).over member).symm.trans
    ((congrArg (fun map => Russell.decoded.projection.apply (map.apply point)) (selected_observes prepared X)).trans lexicalBase))

end Prepared

end
end NatCubical.Glue.Sections.SignatureNativeDependentCodeJResolution
