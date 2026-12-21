import CubicalSignatureNativeLocalizedFillerEvaluation
import CubicalSignatureNativeRawMemberJCoherence

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedMemberJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixBasedMotiveSite (arity opened refl)
open SignatureNativePrefixResolvedMemberJCall (center RepresentedProof name)
open SignatureNativePrefixNativeResolvedCall (chosen nativeValue chosen_at selected_native_observation)
open SignatureNativeRawMemberJCoherence (carrierArgument sections result_over result)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof localized includeMaps reindex)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open SignatureNativePrefixArityLimits (right square)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureBasedSourceReindex (memberCoordinates)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motive method endpoint proof : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (call : JRead host scope (center read start).start motive method endpoint proof)
  (index : Morphism (arity read start) (indices P.paths))
  (names : ∀ X, ((opened read start).chart X).thenMap (chosen read start call).code.name =
    (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))
  (sourceMethod : Member host site method) (typed : sourceMethod.index = (refl read start).thenMap index)
  (represented : RepresentedProof read start call)

private abbrev argument := carrierArgument read start call index names sourceMethod typed
private abbrev exactInput := name read start call represented
private abbrev run := nativeValue read start call index names sourceMethod typed

/-- Interpret the original checked call at the original site by pulling
the all-filler resolution back along the actual represented proof. -/
def roof : Roof site.input (totals P.paths) :=
  let fillers : Resolution (arity read start) := ⟨_, argument read start call index names sourceMethod typed,
    (sections read start call index names sourceMethod typed).uniform⟩
  ⟨reindex fillers (exactInput read start call represented),
    (right (exactInput read start call represented) fillers.toArgument).thenMap
      (run read start call index names sourceMethod typed)⟩

/-- The localized result lies over the actual type computed at the site. -/
theorem over :
    (localized P.paths).thenDo (roof read start call index names sourceMethod typed represented).localizedMap
      ((includeMaps P.paths).map (projection P.paths)) =
    (includeMaps P.paths).map ((exactInput read start call represented).thenMap index) := by
  let current := roof read start call index names sourceMethod typed represented
  refine (Roof.localized_postcompose current (projection P.paths)).trans (Roof.localized_prescribed _ _ ?_)
  let input := exactInput read start call represented
  let p := argument read start call index names sourceMethod typed
  let second := right input p
  have agree : current.resolution.toArgument.thenMap input = second.thenMap p :=
    Morphism.ext (funext (square input p))
  exact (congrArg second.thenMap (result_over read start call index names sourceMethod typed)).trans
    (congrArg (fun map => map.thenMap index) agree.symm)

variable (X : P.models.Obj)

private def selectedSite : Map (site.input.space X)
    ((roof read start call index names sourceMethod typed represented).resolution.arity.space X) where
  apply point := ⟨(point, (chosen_at read start call index names sourceMethod typed represented X).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chosen_at read start call index names sourceMethod typed represented X).natural point sub))

theorem evaluate_exact :
    (evaluateLocalized X).map (roof read start call index names sourceMethod typed represented).localizedMap =
    Carrier.graph (result read start call index names sourceMethod typed represented X) :=
  evaluate_section (roof read start call index names sourceMethod typed represented) X
    (selectedSite read start call index names sourceMethod typed represented X) rfl

/-- The representative of the localized value is the actual selected
kernel computation. Its lexical read is the accepted original output. -/
theorem reads :
    ∃ value : Map (site.input.space X) ((totals P.paths).space X),
      (evaluateLocalized X).map (roof read start call index names sourceMethod typed represented).localizedMap = Carrier.graph value ∧
      (memberCoordinates call.result.output).map (site.chart X).thenMap = some (value.thenMap (nativeObservation X)) :=
  ⟨result read start call index names sourceMethod typed represented X,
    evaluate_exact read start call index names sourceMethod typed represented X,
    selected_native_observation read start call index names sourceMethod typed represented X⟩

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedMemberJ
