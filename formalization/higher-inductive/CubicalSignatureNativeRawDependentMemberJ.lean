import CubicalSignatureNativeRawDependentMemberMethod
import CubicalSignatureNativePrefixNativeResolvedCall
import CubicalSignatureNativeLocalizedFillerEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (arity opened chart)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixResolvedMemberJ (resolved jValue selectedAt readMotive same_family)
open SignatureNativePrefixResolvedMemberJCall (RepresentedProof center name accepted chosen_at selected_observation)
open SignatureNativePrefixNativeResolvedCall (chosen)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection liftValue liftValue_over)
open SignatureNativeRawDependentMemberMethod (methodPaths methodMotion)
open SignatureNativePrefixFillerArities (argument argumentUniform upper_over)
open SignatureNativePrefixArityLimits (right square)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof localized includeMaps reindex)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureBasedSourceReindex (memberCoordinates universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive source last proof : RawTerm} (type : CodeRead host site domain) (start : Endpoint type first)
  (call : JRead host scope (center type start).start motive source last proof)
  (body : Meaning host (opened type start) motive) (motion : Motions body.endpoint)
  (method : ValueRead (methodPaths type start body motion) host site source)
  (atSite : method.index = Morphism.id site.input) (represented : RepresentedProof type start call)

private abbrev laws := methodMotion type start (chosen type start call) body motion method atSite
private abbrev run := jValue type start (chosen type start call) body motion (laws type start call body motion method atSite)
private abbrev readsArgument : Morphism
    (resolved type start (chosen type start call) body motion (laws type start call body motion method atSite)) (arity type start) :=
  argument _ _ _ _

abbrev called := name type start call represented

private def fillers : Resolution (arity type start) :=
  ⟨_, readsArgument type start call body motion method atSite,
    fun X => argumentUniform _ _ _ _ X (body.endpoint.family X).kan⟩

private abbrev resolution := reindex (fillers type start call body motion method atSite) (called type start call represented)

private abbrev readFull :=
  (right (called type start call represented) (readsArgument type start call body motion method atSite)).thenMap
    (run type start call body motion method atSite)

private theorem result_over :
    (run type start call body motion method atSite).thenMap (projection body.endpoint motion) =
      readsArgument type start call body motion method atSite := by
  refine (upper_over _ _ _ _).trans ?_
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d request
  let atArgument := ((readsArgument type start call body motion method atSite).map X).apply request
  exact congrArg (fun move : Morphism (arity type start) (arity type start) => (move.map X).apply atArgument)
    (SignatureNativePrefixBasedContext.contraction_true (SignatureNativePrefixExpressions.projection P.paths) type.index
      start.value (SignatureNativePrefixBasedMotiveSite.start_index type start))

private theorem fits :
    (readFull type start call body motion method atSite represented).thenMap (projection body.endpoint motion) =
      (resolution type start call body motion method atSite represented).toArgument.thenMap (called type start call represented) := by
  let ask := called type start call represented
  let argument := readsArgument type start call body motion method atSite
  let take := right ask argument
  exact (Morphism.ext (funext fun _ => rfl)).trans
    ((congrArg take.thenMap (result_over type start call body motion method atSite)).trans
      (Morphism.ext (funext (square ask argument))).symm)

/-- The result of the original kernel lies in the actual dependent
    motive at its interpreted written endpoint and proof. The apex
    allows all fillers of the original open box. -/
def evaluate : Roof site.input (pulledTotal body.endpoint motion (called type start call represented)) :=
  ⟨resolution type start call body motion method atSite represented,
    liftValue body.endpoint motion (called type start call represented)
      (resolution type start call body motion method atSite represented).toArgument
      (readFull type start call body motion method atSite represented) (fits type start call body motion method atSite represented)⟩

theorem evaluate_section : (evaluate type start call body motion method atSite represented).read.thenMap
    (pulledProjection body.endpoint motion (called type start call represented)) =
      (evaluate type start call body motion method atSite represented).resolution.toArgument :=
  liftValue_over _ _ _ _ _ _

theorem over :
    (localized P.paths).thenDo (evaluate type start call body motion method atSite represented).localizedMap
      ((includeMaps P.paths).map (pulledProjection body.endpoint motion (called type start call represented))) =
    (includeMaps P.paths).map (Morphism.id site.input) := by
  let roof := evaluate type start call body motion method atSite represented
  refine (Roof.localized_postcompose roof (pulledProjection body.endpoint motion (called type start call represented))).trans ?_
  exact Roof.localized_prescribed _ _ ((evaluate_section type start call body motion method atSite represented).trans
    (Morphism.ext (funext fun _ => rfl)))

variable (X : P.models.Obj)

/-- The kernel-selected filler and original argument give a section of
    the native resolution at the current model. -/
def selectedArgument : Map (site.input.space X)
    ((evaluate type start call body motion method atSite represented).resolution.arity.space X) where
  apply sample := ⟨(sample, (chosen_at type start call represented body motion
    (laws type start call body motion method atSite) X).apply sample), rfl⟩
  natural sample sub := Subtype.ext (Prod.ext rfl
    ((chosen_at type start call represented body motion (laws type start call body motion method atSite) X).natural sample sub))

abbrev selectedValue := (selectedArgument type start call body motion method atSite represented X).thenMap
  ((evaluate type start call body motion method atSite represented).read.map X)

theorem selected_index :
    (selectedValue type start call body motion method atSite represented X).thenMap
      ((pulledProjection body.endpoint motion (called type start call represented)).map X) =
      Map.identityMap (site.input.space X) := by
  apply Map.equal_of_apply_eq
  intro d sample
  exact congrArg (fun map => (map.map X).apply ((selectedArgument type start call body motion method atSite represented X).apply sample))
    (evaluate_section type start call body motion method atSite represented)

theorem evaluates_at_model :
    (evaluateLocalized X).map (evaluate type start call body motion method atSite represented).localizedMap =
      Carrier.graph (selectedValue type start call body motion method atSite represented X) :=
  SignatureNativeLocalizedFillerEvaluation.evaluate_section (evaluate type start call body motion method atSite represented) X
    (selectedArgument type start call body motion method atSite represented X) rfl

/-- The selected representative reads the original written kernel
    result in the pulled motive's complete decoded chart. -/
theorem selected_reads :
    (memberCoordinates call.result.output).map (site.chart X).thenMap =
      some ((selectedValue type start call body motion method atSite represented X).thenMap
        (Russell.classifyTotal ((SignatureNativePrefixCodeLineEndpointSubstitution.reindex body.endpoint
          (called type start call represented)).family X)).value) := by
  let actual := (chosen type start call).data
  let invoked := called type start call represented
  let original := (chosen_at type start call represented body motion (laws type start call body motion method atSite) X).thenMap
    ((run type start call body motion method atSite).map X)
  let named := (Russell.classifyTotal (body.endpoint.family X)).value
  have observed : (readMotive type start (chosen type start call) body X).value.thenMap (universeRead actual.code) = named :=
    (congrArg (readMotive type start (chosen type start call) body X).value.thenMap (classify_decoded actual.code).symm).trans
      (ambient_universal actual.family (body.endpoint.family X) (chart type start X)
        (same_family type start (chosen type start call) body X))
  have originalRead : (memberCoordinates call.result.output).map (site.chart X).thenMap = some (original.thenMap named) :=
    (selected_observation type start call represented body motion (laws type start call body motion method atSite) X).trans
      (congrArg some (congrArg original.thenMap observed))
  have pulledRead := SignatureNativePrefixDecodedMemberSites.lifted_name body.endpoint motion invoked
    (resolution type start call body motion method atSite represented).toArgument
    (readFull type start call body motion method atSite represented) (fits type start call body motion method atSite represented) X
  exact originalRead.trans (congrArg some
    (congrArg (selectedArgument type start call body motion method atSite represented X).thenMap pulledRead).symm)

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJ
