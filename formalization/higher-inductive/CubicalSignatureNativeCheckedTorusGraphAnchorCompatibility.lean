import CubicalSignatureNativeCheckedTorusGraphAnchorName
import CubicalSignatureNativeTorusSingleLegReselection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorCompatibility

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_reads nativeLeg_horns)
open SignatureNativeCheckedTorusChartRetag (recoveredIso recordedIso leg_reads)
open SignatureNativeCheckedTorusGraphAnchorName (rawAnchor localAnchor initial chart request)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeTorusSingleLegReselection (compatible_along)
open SignatureNativeAttachmentAnchoredFactor (anchorLeft anchor_preserves initialName initial_reads)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

private theorem inverse_square {A B C D : Context.{u}} (first : Iso A B) (next : Iso C D)
    (physical : Map A C) (lexical : Map B D)
    (reads : physical.thenMap next.forward = first.forward.thenMap lexical) :
    first.backward.thenMap physical = lexical.thenMap next.backward := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (next.backward_forward (physical.apply (first.backward.apply p))).symm.trans
    ((congrArg (fun map => next.backward.apply (map.apply (first.backward.apply p))) reads).trans
     (congrArg (fun point => next.backward.apply (lexical.apply point)) (first.forward_backward p)))

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X : RecordedModel (D site host converts)} {Y : Model (shape site)}
  (f : Arrow ((view site host converts).obj X) Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} Y.total)

private abbrev W := rawAnchor site f smallX smallY
private abbrev strictLeft := anchorLeft f smallX smallY (initialName f smallX smallY) (initial_reads f smallX smallY)

private abbrev earlier : (installed site host converts).models.Hom
    (recovered site host converts (W site host converts f smallX smallY)) X.old :=
  nativeLeg site host converts (strictLeft site host converts f smallX smallY)

private abbrev lexical := (D site host converts).family (earlier site host converts f smallX smallY)

private theorem request_transport :
    request site host converts f smallX smallY =
      (lexical site host converts f smallX smallY).value.thenMap (recordedIso site host converts X).backward :=
  inverse_square (recoveredIso site host converts (W site host converts f smallX smallY)) (recordedIso site host converts X)
    (strictLeft site host converts f smallX smallY).value (lexical site host converts f smallX smallY).value
    (leg_reads site host converts (strictLeft site host converts f smallX smallY))

private abbrev old := localAnchor site host converts f smallX smallY
private abbrev next := (D site host converts).object X.old
private abbrev base := (D site host converts).base (earlier site host converts f smallX smallY)
private abbrev move := (lexical site host converts f smallX smallY).value
private abbrev physicalRead := (recordedIso site host converts X).backward

private theorem keepsHorns :
    PreservesHorns (old site host converts f smallX smallY) (next site host converts (X := X))
      (base site host converts f smallX smallY) (move site host converts f smallX smallY) :=
  nativeLeg_horns site host converts (strictLeft site host converts f smallX smallY)
    (anchor_preserves f smallX smallY (initialName f smallX smallY) (initial_reads f smallX smallY))

private theorem exactName :
    (initial site host converts f smallX smallY).map.value.thenMap (move site host converts f smallX smallY) =
      (tensor (Map.identityMap Globular.{u}) (base site host converts f smallX smallY)).thenMap X.geometry.map.value :=
  nativeLeg_reads site host converts (strictLeft site host converts f smallX smallY)

private theorem fitsAt :
    Compatible (old site host converts f smallX smallY) (initial site host converts f smallX smallY)
      ((move site host converts f smallX smallY).thenMap (physicalRead site host converts (X := X))) :=
  compatible_along (initial site host converts f smallX smallY) X.geometry
    (base site host converts f smallX smallY) (move site host converts f smallX smallY)
    (keepsHorns site host converts f smallX smallY) (exactName site host converts f smallX smallY)
    (physicalRead site host converts (X := X))

/-- The anchored reselector's genuine compatibility premise is
    discharged by the original strict source name and the projected
    chosen operations of the one-sided anchor. -/
theorem fits : Compatible
    (localAnchor site host converts f smallX smallY) (initial site host converts f smallX smallY)
    (request site host converts f smallX smallY) :=
  (request_transport site host converts f smallX smallY).symm ▸ fitsAt site host converts f smallX smallY

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphAnchorCompatibility
