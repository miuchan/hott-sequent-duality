import CubicalSignatureNativePiGraphHomotopy
import CubicalSignatureNativeKanArgumentGraphTransport

namespace NatCubical.Glue.Sections.SignatureNativeKanPiGraphHomotopy

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeArgumentGraphContraction (drawer)
open SignatureNativeKanArgumentGraphTransport (extendCompact extendCompact_over
  compactComparison compactComparison_lower compactComparison_upper compactComparison_over)
open SignatureNativePiGraphHomotopy (GraphPaths whole whole_lower whole_upper whole_projects)
open SignatureNativePiClockComparison (GraphArguments clockLower productMotionWithSection)
open DependentProduct (ArgumentSection compactMapWithSection)
open SmallDisplayedProducts (fibrant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u

noncomputable section
set_option maxHeartbeats 1200000

variable {B : Context.{u}} (P : Prefix B) {M N : P.models.Obj} (f : P.models.Hom M N)
  {Q : Context.{u}}

private abbrev display := native P.paths
private abbrev earlier := (display P).family M
private abbrev apex := (display P).family (P.paths f).apex
private abbrev later := (display P).family N

variable {Z : Fibrant.{u+1,u} (earlier P (M := M)).family.total} {T : Fibrant.{u+1,u} (apex P f).family.total}
  {Y : Fibrant.{u+1,u} (later P (N := N)).family.total}
  (drawBody : FamilyMap Z.family.projection T.family.projection (drawer P f).value)
  (original : Map Q (fibrant (earlier P (M := M)) Z).family.total)

/-- The ordinary Kan transport on the native argument contraction
    supplies the whole relative body comparison at all graph probes. -/
def graphPaths : GraphPaths (drawer P f) drawBody original (extendCompact P f drawBody original)
    (extendCompact_over P f drawBody original) where
  whole := compactComparison P f drawBody original
  lower := compactComparison_lower P f drawBody original
  upper := compactComparison_upper P f drawBody original
  projects := compactComparison_over P f drawBody original

private abbrev base := (indices P.paths).motion f
private abbrev lower := (display P).motions.value f
private abbrev finish := (display P).endpoint.change f

variable (body : Map T.family.total (paths Y.family.total))
  (bodyOver : body.thenMap (applyPaths Y.family.projection) = T.family.projection.thenMap (lower P f))
  (endBody : FamilyMap Z.family.projection Y.family.projection (finish P f).value)
  (bodyGraph : drawBody.value.thenMap body = endBody.value.thenMap (constant Y.family.total))
  (clock : ArgumentSection (clockLower (base P f) (lower P f) ((display P).motions.projects f)))
  (ordinary : ArgumentSection (finish P f))
  (clockGraph : GraphArguments (base P f) (lower P f) ((display P).motions.projects f) (drawer P f) (finish P f) clock ordinary)

/-- The native comparison for the extension chosen by ordinary Kan
    composition is a path between entire Π trajectories. -/
def compare : Map Q (paths (paths (fibrant (later P (N := N)) Y).family.total)) :=
  whole (drawer P f) drawBody original (extendCompact P f drawBody original) (extendCompact_over P f drawBody original)
    (base P f) (lower P f) body ((display P).motions.projects f) bodyOver (finish P f)
    ((indices P.paths).motion_graph f) clock ordinary clockGraph (graphPaths P f drawBody original)

include bodyGraph in
theorem compare_direct :
    (compare P f drawBody original body bodyOver clock ordinary clockGraph).thenMap
        (endpoint (paths (fibrant (later P (N := N)) Y).family.total) false) =
      (original.thenMap (compactMapWithSection (finish P f) endBody ordinary).value).thenMap
        (constant (fibrant (later P (N := N)) Y).family.total) :=
  whole_lower (drawer P f) drawBody original (extendCompact P f drawBody original) (extendCompact_over P f drawBody original)
    (base P f) (lower P f) body ((display P).motions.projects f) bodyOver (finish P f) endBody
    ((indices P.paths).motion_graph f) bodyGraph clock ordinary clockGraph (graphPaths P f drawBody original)

theorem compare_moved :
    (compare P f drawBody original body bodyOver clock ordinary clockGraph).thenMap
        (endpoint (paths (fibrant (later P (N := N)) Y).family.total) true) =
      (extendCompact P f drawBody original).thenMap
        (productMotionWithSection (base P f) (lower P f) body ((display P).motions.projects f) bodyOver clock) :=
  whole_upper (drawer P f) drawBody original (extendCompact P f drawBody original) (extendCompact_over P f drawBody original)
    (base P f) (lower P f) body ((display P).motions.projects f) bodyOver (finish P f)
    ((indices P.paths).motion_graph f) clock ordinary clockGraph (graphPaths P f drawBody original)

theorem compare_projects :
    (compare P f drawBody original body bodyOver clock ordinary clockGraph).thenMap
        (applyPaths (applyPaths (fibrant (later P (N := N)) Y).family.projection)) =
      (((original.thenMap (fibrant (earlier P (M := M)) Z).family.projection).thenMap ((indices P.paths).change f)).thenMap
        (constant ((indices P.paths).space N))).thenMap (constant (paths ((indices P.paths).space N))) :=
  whole_projects (drawer P f) drawBody original (extendCompact P f drawBody original) (extendCompact_over P f drawBody original)
    (base P f) (lower P f) body ((display P).motions.projects f) bodyOver (finish P f)
    ((indices P.paths).motion_graph f) clock ordinary clockGraph (graphPaths P f drawBody original)

end
end NatCubical.Glue.Sections.SignatureNativeKanPiGraphHomotopy
