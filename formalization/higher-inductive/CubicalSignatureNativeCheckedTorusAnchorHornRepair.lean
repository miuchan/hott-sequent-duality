import CubicalSignatureNativeTorusRequestCorrection
import CubicalSignatureNativeCheckedTorusAnchorEndpointReads
import CubicalSignatureNativeCheckedTorusAnchorStationarity

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorHornRepair

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusCheckedFillers (ambient)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusAnchorNameReadback (localObject)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusPathMatching (displayFromLocal displayFromLocal_preserves)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeCheckedTorusAnchorEndpointReads (oldSeed wedge_fixed selected_ends)
open SignatureNativeCheckedTorusAnchorStationarity (coherent_fixed)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentAnchorConnector (coherentApex coherentDecode coherentDecode_preserves)
open SignatureNativeJointAnchorChoice (anchorOver anchorKan)
open SignatureNativeJointAnchorMatching (Boundary matching targetBoundary comparisonEndpoints)
open SignatureNativeJointAnchorConnector (Connector finalPath)
open SignatureNativeJointAnchorPathCorrection (path_end_reads)
open SignatureNativeTorusAnchorHornCorrection (pathRead atEnd)
open SignatureNativeTorusRequestCorrection (hornsCorrection)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private abbrev shape := attachment site.input Globular.{u}

variable {X Y : Model (shape site)} {R : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (M : ReifiedMotion site.input Globular.{u} R) (smallOld : Small.{u} R.apex.total)
  (smallRight : Small.{u} Y.total)
  (keepLeft : R.left.display.value.Preserves R.apex.family.kan X.family.kan)

private abbrev W := coherentApex site.input Globular.{u} M smallOld smallRight keepLeft
private abbrev S := localObject site host converts (W site M smallOld smallRight keepLeft)
private abbrev left := R.left.display.value
private abbrev right := R.right.display.value
private abbrev uniform := Classical.choice R.cover.2

def chart := (displayFromLocal site host converts (W site M smallOld smallRight keepLeft)).thenFamily
  (coherentDecode site.input Globular.{u} M smallOld smallRight keepLeft)

theorem chart_preserves :
    (chart site host converts M smallOld smallRight keepLeft).Preserves
      (ambient (S site host converts M smallOld smallRight keepLeft).reader)
      (anchorKan (left (R := R)) (right (R := R)) R.apex.family.kan X.family.kan Y.family.kan
        (uniform (R := R)) keepLeft) :=
  FamilyMap.Preserves.thenFamily
    (displayFromLocal_preserves site host converts (W site M smallOld smallRight keepLeft))
    (coherentDecode_preserves site.input Globular.{u} M smallOld smallRight keepLeft)

private abbrev before := original site host converts (W site M smallOld smallRight keepLeft)

abbrev joint := (chart site host converts M smallOld smallRight keepLeft).value.thenMap
  ((matching (left (R := R)) (right (R := R))).thenMap (targetBoundary (left (R := R)) (right (R := R))))

private abbrev observed := pathRead (S site host converts M smallOld smallRight keepLeft).reader
  (left (R := R)) (right (R := R)) (chart site host converts M smallOld smallRight keepLeft)

private def visibleEnd (side : Bool) : Map (Boundary (left (R := R)) (right (R := R))) Y.total :=
  ⟨fun b => ((comparisonEndpoints (left (R := R)) (right (R := R))).apply b).point side,
    fun b sub => congrArg (fun v => v.point side)
      ((comparisonEndpoints (left (R := R)) (right (R := R))).natural b sub)⟩

private theorem reads (side : Bool) :
    (observed site host converts M smallOld smallRight keepLeft).thenMap (endpoint Y.total side) =
      (joint site host converts M smallOld smallRight keepLeft).thenMap (visibleEnd site (R := R) side) :=
  Map.equal_of_apply_eq fun p => path_end_reads (left (R := R)) (right (R := R))
    ((chart site host converts M smallOld smallRight keepLeft).value.apply p) side

private theorem fixed :
    (oldSeed (S site host converts M smallOld smallRight keepLeft) (before site host converts M smallOld smallRight keepLeft)).thenMap
      (observed site host converts M smallOld smallRight keepLeft) =
    (oldSeed (S site host converts M smallOld smallRight keepLeft) (before site host converts M smallOld smallRight keepLeft)).thenMap
      (((observed site host converts M smallOld smallRight keepLeft).thenMap (endpoint Y.total false)).thenMap (constant Y.total)) :=
  (coherent_fixed site host converts M smallOld smallRight keepLeft).trans
    (congrArg (fun f : Map (Connector (left (R := R)) (right (R := R))) Y.total => ((oldSeed (S site host converts M smallOld smallRight keepLeft)
      (before site host converts M smallOld smallRight keepLeft)).thenMap
      (chart site host converts M smallOld smallRight keepLeft).value).thenMap (f.thenMap (constant Y.total)))
      (SignatureNativeJointAnchorConnector.compare_lower (left (R := R)) (right (R := R))).symm)

variable (fits : Compatible (S site host converts M smallOld smallRight keepLeft)
  (before site host converts M smallOld smallRight keepLeft) (joint site host converts M smallOld smallRight keepLeft))

/-- The actual coherent checked anchor has an endpoint-fixed right
    correction on the union of its two original request images.
    The only matching premise is the exact two-apex compatibility. -/
abbrev correction :=
  @hornsCorrection host (S site host converts M smallOld smallRight keepLeft).scope
    (S site host converts M smallOld smallRight keepLeft).reader
    R.apex.total (site.input.space R.apex.old) X.total Y.total
    (site.input.space X.old) (site.input.space Y.old) R.apex.project X.project Y.project
    (site.input.change R.left.old) (site.input.change R.right.old) (left (R := R)) (right (R := R))
    R.apex.family.kan X.family.kan Y.family.kan (uniform (R := R)) keepLeft _
    (chart site host converts M smallOld smallRight keepLeft) (chart_preserves site host converts M smallOld smallRight keepLeft)
    (wedge_fixed _ (before site host converts M smallOld smallRight keepLeft) _
      (fixed site host converts M smallOld smallRight keepLeft))
    (selected_ends _ (before site host converts M smallOld smallRight keepLeft)
      (joint site host converts M smallOld smallRight keepLeft) _ (visibleEnd site (R := R))
      (reads site host converts M smallOld smallRight keepLeft) (fixed site host converts M smallOld smallRight keepLeft) fits)

end

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorHornRepair
