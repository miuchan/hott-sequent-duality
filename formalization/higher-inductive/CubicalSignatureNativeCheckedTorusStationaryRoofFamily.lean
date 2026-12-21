import CubicalSignatureFiniteMarkedCoverCone
import CubicalSignatureNativeCheckedTorusStationaryCommonRoof
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureNativeCheckedTorusRoofGraphMarks

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusStationaryRoofFamily

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (pushed roofCategory pushRefinement)
open SignatureNativeCheckedTorusRoofGraphMarks (pushRefinement_marked)
open SignatureNativeCheckedTorusStationaryCommonRoof (refinePushed refinePushed_marked)
open SignatureNativeSmallAttachmentStationaryCommonRoof (common toUpper toUpper_marked)
open SignatureFiniteMarkedCoverCone (commonRoof)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))

private abbrev attached := attachment site.input Globular.{u}

variable {X Y : Model (attached site)} {R : Roof site.input Globular.{u} (X := X) (Y := Y)}
  {degree : Nat} (motions : Fin degree → ReifiedMotion site.input Globular.{u} R)

private abbrev stationary (i : Fin degree) := common site.input Globular.{u} (motions i)

/-- All the given stationary paths share a single marked refinement over
    the original graph-pushed boundary, with every specified triangle kept. -/
def comparison :=
  @commonRoof _ (@Marks K P site.input Globular.{u})
    (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)) X Y (pushed site small R)
    degree (stationary site motions)
    (fun i => refinePushed site small (motions i)) (fun i => refinePushed_marked site small (motions i))

abbrev toGraph := (comparison site small motions).boundaryMap
abbrev toGraph_marked := (comparison site small motions).boundary_marked

/-- One and the same roof refines every specified stationary upper face. -/
def upperLeg (i : Fin degree) : Cocycle.Refinement (@Marks K P site.input Globular.{u})
    (comparison site small motions).apex (motions i).upper :=
  (roofCategory site X Y).thenDo ((comparison site small motions).legs i) (toUpper site.input Globular.{u} (motions i))

theorem upperLeg_marked (i : Fin degree) : Marked (attached site) (upperLeg site small motions i).value :=
  (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)).composition
    ((comparison site small motions).legs_marked i) (toUpper_marked site.input Globular.{u} (motions i))

/-- The maps to the fixed graph boundary agree before localization. -/
theorem boundary_triangle (i : Fin degree) :
    (roofCategory site X Y).thenDo ((comparison site small motions).legs i) (refinePushed site small (motions i)) =
      toGraph site small motions :=
  (comparison site small motions).triangles i

section Varying

variable (roofs : Fin degree → Roof site.input Globular.{u} (X := X) (Y := Y))
  (edges : ∀ i, Cocycle.Refinement (@Marks K P site.input Globular.{u}) (roofs i) R)
  (edgeMarks : ∀ i, Marked (attached site) (edges i).value)
  (readings : ∀ i, ReifiedMotion site.input Globular.{u} (roofs i))

private abbrev mid (i : Fin degree) := common site.input Globular.{u} (readings i)

private def via (i : Fin degree) :
    Cocycle.Refinement (@Marks K P site.input Globular.{u}) (mid site roofs readings i) (pushed site small R) :=
  (roofCategory site X Y).thenDo (refinePushed site small (readings i)) (pushRefinement site small (edges i))

include edgeMarks in
private theorem via_marked (i : Fin degree) : Marked (attached site) (via site small roofs edges readings i).value :=
  (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)).composition
    (refinePushed_marked site small (readings i)) (pushRefinement_marked site small (edges i) (edgeMarks i))

/-- Normalize a finite family of varying roofs over a prescribed marked
    boundary roof. The common lower roof retains both original legs and all
    strict comparisons to the pushed boundary. -/
def comparisonOver :=
  @commonRoof _ (@Marks K P site.input Globular.{u})
    (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)) X Y (pushed site small R)
    degree (mid site roofs readings) (via site small roofs edges readings) (via_marked site small roofs edges edgeMarks readings)

abbrev overBoundary := (comparisonOver site small roofs edges edgeMarks readings).boundaryMap

abbrev overBoundary_marked := (comparisonOver site small roofs edges edgeMarks readings).boundary_marked

/-- Every one of the complete stationary upper names receives a marked
    refinement from the same roof, even when the original apices vary. -/
def upperLegOver (i : Fin degree) : Cocycle.Refinement (@Marks K P site.input Globular.{u})
    (comparisonOver site small roofs edges edgeMarks readings).apex (readings i).upper :=
  (roofCategory site X Y).thenDo ((comparisonOver site small roofs edges edgeMarks readings).legs i)
    (toUpper site.input Globular.{u} (readings i))

theorem upperLegOver_marked (i : Fin degree) : Marked (attached site)
    (upperLegOver site small roofs edges edgeMarks readings i).value :=
  (SignatureNativeSmallAttachmentHypercovers.hypercovers (attached site)).composition
    ((comparisonOver site small roofs edges edgeMarks readings).legs_marked i) (toUpper_marked site.input Globular.{u} (readings i))

theorem boundary_triangle_over (i : Fin degree) :
    (roofCategory site X Y).thenDo ((comparisonOver site small roofs edges edgeMarks readings).legs i)
      (via site small roofs edges readings i) = overBoundary site small roofs edges edgeMarks readings :=
  (comparisonOver site small roofs edges edgeMarks readings).triangles i

end Varying

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusStationaryRoofFamily
