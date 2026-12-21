import CubicalSignatureNativeCheckedTorusLoggedRawWedge
import CubicalSignatureNativeCheckedTorusLoggedWedge

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedInstall

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusLoggedGeometry (src dst geometry same_base parameterIso parameter_value chartIso chart_over)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusAnchorNameReadback (lexical_original_reads)
open SignatureNativeCheckedTorusWedgeAgreement (lexical_seed)
open SignatureNativeCheckedTorusHornReplacement (atQ wedgeIn)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeTorusLoggedNameCover (carrier liftedName wedgeGraph lifted_wedge)
open SignatureNativeTorusLoggedReadback (Chart)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.checked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

private abbrev Source := src site host converts X
private abbrev Target := dst site host converts X size small
private abbrev Cover := geometry site host converts X size small
private abbrev base := parameterIso (same_base site host converts X size small)
private abbrev read := chartIso site host converts X size small

private theorem exact_project {d : Nat} (point : (carrier (Source site host converts X)).At d) :
    (Target site host converts X size small).projection.apply ((read site host converts X size small).forward.apply point) =
      (base site host converts X size small).forward.apply
        ((SignatureNativeLoggedKanCover.over
          (SignatureNativeTorusLoggedNameCover.Labels (Source site host converts X))
          (SignatureNativeTorusHornRequestImage.slice (Source site host converts X).reader)).apply point) := by
  let taggedQ : (Source site host converts X).scope.total.At d := (SignatureNativeLoggedKanCover.over
    (SignatureNativeTorusLoggedNameCover.Labels (Source site host converts X))
    (SignatureNativeTorusHornRequestImage.slice (Source site host converts X).reader)).apply point
  have same : (Source site host converts X).scope.total = (Target site host converts X size small).scope.total :=
    same_base site host converts X size small
  have retained : HEq ((parameterIso same).forward.apply taggedQ) taggedQ :=
    @parameter_value.{u} (Source site host converts X).scope.total (Target site host converts X size small).scope.total same d taggedQ
  have output : HEq ((Target site host converts X size small).projection.apply
      ((read site host converts X size small).forward.apply point)) taggedQ :=
    SignatureNativeCheckedTorusLoggedGeometry.chart_over_heq site host converts X size small point
  exact eq_of_heq (output.trans retained.symm)

private theorem wedge_reads :
    (wedgeMap (Source site host converts X).reader).thenMap
      ((wedgeGraph (Source site host converts X)).value.thenMap (read site host converts X size small).forward) =
    (tensor (Map.identityMap Wedge.{u}) (base site host converts X size small).forward).thenMap
      (wedgeMap (Target site host converts X size small).reader) := by
  let T := Target site host converts X size small
  let W := Cover site host converts X size small
  let toLex := recoveredIso site host converts W
  apply Map.equal_of_apply_eq
  intro d p
  let q := (base site host converts X size small).forward.apply p.2
  let qGeom := SignatureNativeCheckedTorusLoggedGeometry.inputParameter site host converts X size small p.2
  have paramRead : HEq q qGeom := (parameter_value (same_base site host converts X size small) p.2).trans
    (SignatureNativeCheckedTorusLoggedGeometry.inputParameter_heq site host converts X size small p.2).symm
  have named := SignatureNativeCheckedTorusLoggedWedge.read_wedge_at site host converts W p.1 q qGeom paramRead
  have physical := SignatureNativeCheckedTorusLoggedGeometry.physical_wedge site host converts X size small p
  exact physical.symm.trans
    ((congrArg toLex.forward.apply named.symm).trans
      (toLex.forward_backward ((wedgeMap T.reader).apply (p.1, q))))

/-- Read the logged cover in the actual recovered four-model using
    its exact labelled original wedge. -/
def chart : Chart (Source site host converts X) (Target site host converts X size small) where
  base := base site host converts X size small
  family := read site host converts X size small
  projects := exact_project site host converts X size small
  wedge := wedge_reads site host converts X size small

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedInstall
