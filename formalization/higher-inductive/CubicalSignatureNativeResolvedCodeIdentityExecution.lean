import CubicalSignatureNativeResolvedCodeIdentityRebinding
import CubicalSignatureNativeRawLocalizedCodeJPoint

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityExecution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph MatchingLine)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeIdentitySource (matching)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (next ends bound header realized select earlierSite)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity resolvedArguments selectedSection)
open SignatureNativeResolvedCodeIdentityRebinding (SignedNames priorChart priorSite wholeAt rebound rebound_old rebound_fresh prepareEndpoint)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativeRawLocalizedCodeJPositive
  (Backend roof resultTotal operandMap selection selection_base selected_reads decodedRead ownCode occurrenceSupported)
open SignatureNativeResolutionLocalization (Roof localized includeMaps shapes Uniform)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (built : Generated (next lower upper).paths (arity lower upper)) (names : SignedNames lower upper)

private theorem lifts_eq {S A : Context.{u}} {left right : Map S A} {a b : SignatureSurface.Term A russellUniverse.{u}}
    (first : MatchingLine a b left) (last : MatchingLine a b right)
    (over : left = right) (line : first.line = last.line) : first.graph.lift = last.graph.lift := by
  subst right
  exact congrArg (fun matched : MatchingLine a b left => matched.graph.lift) (MatchingLine.ext line)

set_option backward.isDefEq.respectTransparency false in
/-- Selecting a joint argument recovers the original chart on the entire
    proof binder. The old argument and full path determine that chart. -/
theorem select_chart (X : Model (ends lower upper)) :
    (select lower upper X.old).thenMap ((rebound lower upper built names).chart X) =
      (bound lower upper).chart X := by
  let reboundLine := matching (priorSite lower upper built) (header lower upper) (wholeAt lower upper names) X
  let boundLine := matching (earlierSite lower upper) (header lower upper) (realized lower upper) X
  let chosen := select lower upper X.old
  change chosen.thenMap reboundLine.graph.lift = boundLine.graph.lift
  rw [← Graph.lift_pull, ← MatchingLine.graph_pull]
  apply lifts_eq
  · exact congrArg (fun m => m.thenMap (site.chart X.old)) (selectedSection lower upper X)
  · change ((wholeAt lower upper names X).line.substitute chosen) = _
    exact (congrArg (fun line => line.substitute chosen) (rebound_fresh lower upper built names X)).symm.trans
      ((SignatureNativeResolvedCodeIdentityRebinding.rebound_selected lower upper built names X).trans
        (SignatureNativeRawGroundCodePaths.resolvedFresh_line lower upper X))

variable {start motive method reached : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method reached (.variable 0))

abbrev Prepared := (backend : Backend (site := rebound lower upper built names) found) ×
  EndpointSupport (next lower upper) backend.motiveRead.endpoint

variable (ready : Prepared lower upper built names found)

/-- The filler computation over the entire common resolution, followed
    by its original resolution projection to the written argument. -/
def returnRoof : Roof (bound lower upper).input (resultTotal found ready.1) :=
  ⟨SignatureNativeResolutionLocalization.extend (resolvedArguments lower upper) (roof found ready.1).resolution, (roof found ready.1).read⟩

abbrev Return := (result : Shape (next lower upper).paths) × Roof (bound lower upper).input result

def package : Return lower upper :=
  ⟨resultTotal found ready.1, returnRoof lower upper built names found ready⟩

set_option backward.isDefEq.respectTransparency false in
/-- Execute the checked endpoint motive and return its actual localized result roof. -/
def execute (members : MemberReader host (rebound lower upper built names)) (endpointMotive : motive = .variable 1) :
    Option (Return lower upper) :=
  @Option.map (Prepared lower upper built names found) (Return lower upper)
    (package lower upper built names found) (prepareEndpoint lower upper built names found members endpointMotive)

/-- The exact arity of the execution has the original matching support. -/
def returnSupported : (next lower upper).Supported (returnRoof lower upper built names found ready).resolution.arity :=
  occurrenceSupported found ready.1 ready.2

abbrev returnSelection (X : Model (ends lower upper)) :=
  (select lower upper X.old).thenMap (selection found ready.1 X)

theorem returnSelection_over (X : Model (ends lower upper)) :
    (returnSelection lower upper built names found ready X).thenMap
      ((returnRoof lower upper built names found ready).resolution.toArgument.map X) = Map.identityMap _ := by
  change (select lower upper X.old).thenMap
    (((selection found ready.1 X).thenMap ((roof found ready.1).resolution.toArgument.map X)).thenMap
      ((resolvedArguments lower upper).toArgument.map X)) = _
  exact (congrArg (fun m => (select lower upper X.old).thenMap
    (m.thenMap ((resolvedArguments lower upper).toArgument.map X))) (selection_base found ready.1 X)).trans
      (selectedSection lower upper X)

theorem return_evaluates (X : Model (ends lower upper)) :
    (evaluateLocalized X).map (returnRoof lower upper built names found ready).localizedMap =
      Carrier.graph ((returnSelection lower upper built names found ready X).thenMap ((operandMap found ready.1).map X)) :=
  evaluate_section (returnRoof lower upper built names found ready) X
    (returnSelection lower upper built names found ready X) (returnSelection_over lower upper built names found ready X)

set_option backward.isDefEq.respectTransparency false in
theorem execute_reads (members : MemberReader host (rebound lower upper built names))
    (endpointMotive : motive = .variable 1)
    (prepared : prepareEndpoint lower upper built names found members endpointMotive = some ready) :
    execute lower upper built names found members endpointMotive =
      some (package lower upper built names found ready) :=
  congrArg (Option.map (package lower upper built names found)) prepared

/-- Read back the result arity and roof from an actual successful execution. -/
theorem package_reads : package lower upper built names found ready =
    ⟨resultTotal found ready.1, returnRoof lower upper built names found ready⟩ := rfl

/-- Localization recovers the complete interpreted return after composition
    with the uniform projection from the two successive resolutions. -/
theorem localized_reads :
    (localized (next lower upper).paths).thenDo
      ((includeMaps (next lower upper).paths).map (returnRoof lower upper built names found ready).resolution.toArgument)
      (returnRoof lower upper built names found ready).localizedMap =
    (includeMaps (next lower upper).paths).map (operandMap found ready.1) :=
  (returnRoof lower upper built names found ready).after_argument
    (includeMaps (next lower upper).paths) (Localization.inverts (D := shapes (next lower upper).paths) Uniform)

/-- The whole return reads its exact dependent result over the rebound
    proof context on every filler, before choosing any section. -/
theorem return_decoded_base (X : Model (ends lower upper)) :
    (decodedRead found ready.1 X).thenMap (Russell.decodeFibrant (ownCode found).name).family.projection =
      ((roof found ready.1).resolution.toArgument.map X).thenMap ((rebound lower upper built names).chart X) :=
  SignatureNativeRawLocalizedCodeJPoint.decoded_read_base found ready.1 X

/-- Erasing the newly bound proof gives the original argument on every
    filler, via exactly the composite uniform projection. -/
theorem return_old_base (X : Model (ends lower upper)) :
    (decodedRead found ready.1 X).thenMap ((Russell.decodeFibrant (ownCode found).name).family.projection.thenMap
      (baseProjection (scope := scope) (header lower upper).type)) =
      ((returnRoof lower upper built names found ready).resolution.toArgument.map X).thenMap (site.chart X.old) := by
  change (((decodedRead found ready.1 X).thenMap (Russell.decodeFibrant (ownCode found).name).family.projection).thenMap
      (baseProjection (scope := scope) (header lower upper).type)) = _
  exact (congrArg (fun m => m.thenMap (baseProjection (scope := scope) (header lower upper).type))
    (return_decoded_base lower upper built names found ready X)).trans
      (congrArg (((roof found ready.1).resolution.toArgument.map X).thenMap) (rebound_old lower upper built names X))

theorem return_reads (X : Model (ends lower upper)) :
    (returnSelection lower upper built names found ready X).thenMap (decodedRead found ready.1 X) =
      ((bound lower upper).chart X).thenMap (jMember found).term.name := by
  change (select lower upper X.old).thenMap ((selection found ready.1 X).thenMap (decodedRead found ready.1 X)) = _
  exact (congrArg (select lower upper X.old).thenMap (selected_reads found ready.1 X)).trans
    (congrArg (fun m => m.thenMap (jMember found).term.name) (select_chart lower upper built names X))

variable {S : Shape (next lower upper).paths} (change : Morphism S (bound lower upper).input)

/-- Pull back the whole execution roof along a strict argument change. -/
def reindexReturn : Roof S (resultTotal found ready.1) :=
  (Roof.direct change).compose (returnRoof lower upper built names found ready)

theorem reindex_localized :
    (reindexReturn lower upper built names found ready change).localizedMap =
      (localized (next lower upper).paths).thenDo ((includeMaps (next lower upper).paths).map change)
        (returnRoof lower upper built names found ready).localizedMap := by
  unfold reindexReturn
  rw [Roof.localized_compose, Roof.localized_prescribed (Roof.direct change) change
    (Morphism.ext (funext fun _ => rfl))]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityExecution
