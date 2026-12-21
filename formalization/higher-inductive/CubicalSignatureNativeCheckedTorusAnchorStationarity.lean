import CubicalSignatureNativeCheckedTorusAnchorMatching
import CubicalSignatureNativeCheckedTorusAnchorNameReadback
import CubicalSignatureNativeSmallAttachmentAnchorReadback

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorStationarity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusAnchorNameReadback (original_images localObject physical)
open SignatureNativeCheckedTorusAnchorMatching (together)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (seedIn)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentAnchorConnector
  (apex coherentApex joint jointOld jointPath joint_old joint_path originalRight)
open SignatureNativeSmallAttachmentReselectedAnchor (rightTrack)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

private abbrev shape := attachment site.input Globular.{u}

variable {X Y : Model (shape site)} {R : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (M : ReifiedMotion site.input Globular.{u} R) (smallOld : Small.{u} R.apex.total)
  (smallRight : Small.{u} Y.total)

private abbrev physicalApex := apex site.input Globular.{u} M smallOld smallRight
private abbrev fullJoint := joint site.input Globular.{u} M smallOld smallRight
private abbrev track := (fullJoint site M smallOld smallRight).thenMap (jointPath (R := R))
private abbrev lower := ((fullJoint site M smallOld smallRight).thenMap (jointOld (R := R))).thenMap
  (R.right.value.thenMap (constant Y.total))

private abbrev witnessed := SignatureNativeSmallAttachmentAnchorReadback.physical Globular.{u} M smallOld smallRight

private theorem geometric :
    (physicalApex site M smallOld smallRight).name.value.thenMap (track site M smallOld smallRight) =
      (physicalApex site M smallOld smallRight).name.value.thenMap (lower site M smallOld smallRight) := by
  apply Map.equal_of_apply_eq
  intro d point
  let C := witnessed site M smallOld smallRight
  let old := originalRight site.input Globular.{u} M smallOld smallRight
  have line := joint_path site.input Globular.{u} M smallOld smallRight
    ((physicalApex site M smallOld smallRight).name.value.apply point)
  have fixed := C.fixed point
  have read := congrArg (fun map => Y.total.restrict (map.apply point) BoundSides.CubeSub.weaken) old.reads
  have lower :=
    congrArg (fun map => Y.total.restrict (R.right.value.apply (map.apply
      ((physicalApex site M smallOld smallRight).name.value.apply point))) BoundSides.CubeSub.weaken)
      (joint_old site.input Globular.{u} M smallOld smallRight)
  exact line.trans (fixed.trans (read.symm.trans lower.symm))

/-- The exact raw right observation is already constant on the old
    whole name, read in the recovered lexical selected seed. -/
theorem fixed :
    (((atQ (localObject site host converts (physicalApex site M smallOld smallRight)) seedIn).thenMap
      (original site host converts (physicalApex site M smallOld smallRight)).map.value)).thenMap
      ((physical site host converts (physicalApex site M smallOld smallRight)).forward.thenMap (track site M smallOld smallRight)) =
    (((atQ (localObject site host converts (physicalApex site M smallOld smallRight)) seedIn).thenMap
      (original site host converts (physicalApex site M smallOld smallRight)).map.value)).thenMap
      ((physical site host converts (physicalApex site M smallOld smallRight)).forward.thenMap (lower site M smallOld smallRight)) :=
  congrArg (atQ (localObject site host converts (physicalApex site M smallOld smallRight)) seedIn).thenMap
    (original_images site host converts (physicalApex site M smallOld smallRight)
      (track site M smallOld smallRight) (lower site M smallOld smallRight) (geometric site M smallOld smallRight))

variable (leftChosen : R.left.display.value.Preserves R.apex.family.kan X.family.kan)

private abbrev coherent :=
  coherentApex site.input Globular.{u} M smallOld smallRight leftChosen
private abbrev coherentChart :=
  physical site host converts (coherent site M smallOld smallRight leftChosen)
private abbrev coherentObject :=
  localObject site host converts (coherent site M smallOld smallRight leftChosen)
private abbrev coherentName :=
  (atQ (coherentObject site host converts M smallOld smallRight leftChosen) seedIn).thenMap
    (original site host converts (coherent site M smallOld smallRight leftChosen)).map.value

/-- Rechoosing the Kan operation of the anchor does not move the original
    name or its stationary complete right observation. -/
theorem coherent_fixed :
    (coherentName site host converts M smallOld smallRight leftChosen).thenMap
      ((coherentChart site host converts M smallOld smallRight leftChosen).forward.thenMap
        (track site M smallOld smallRight)) =
    (coherentName site host converts M smallOld smallRight leftChosen).thenMap
      ((coherentChart site host converts M smallOld smallRight leftChosen).forward.thenMap
        (lower site M smallOld smallRight)) :=
  congrArg (atQ (coherentObject site host converts M smallOld smallRight leftChosen) seedIn).thenMap
    (original_images site host converts (coherent site M smallOld smallRight leftChosen)
      (track site M smallOld smallRight) (lower site M smallOld smallRight) (geometric site M smallOld smallRight))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorStationarity
