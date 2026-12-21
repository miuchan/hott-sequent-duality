import CubicalSignatureNativeCheckedTorusAnchorMatching
import CubicalSignatureNativeCheckedTorusAnchorNameReadback
import CubicalSignatureNativeCheckedTorusSelectedPath

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusReselectedAnchor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusRecordedFull (lift lift_reads lift_global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusAnchorMatching (together selected_reads)
open SignatureNativeCheckedTorusJointReplacement (Compatible)
open SignatureNativeCheckedTorusAnchorNameReadback (localObject physical geometricName keepsDisplay joint_images)
open SignatureNativeCheckedTorusChartRetag (projection_reads)
open SignatureNativeSmallAttachmentAnchorConnector
  (apex joint jointKan jointIndex joint_index jointOld jointNew jointPath joint_old joint_new joint_path)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison)
open SignatureNativeSmallAttachmentReselectedAnchor (Reselection fromJoint anchor_reselected rightTrack)
open SignatureNativeSmallAttachmentModels (Model Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentStationaryRoofReading (originalImage)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev marks := @RecordedMarked K P scope site host (@converts)
private abbrev markReads := @mark_agrees K P scope site host (@converts)

private def strict : StrictLift (view site host converts) :=
  @StrictLift.mk (@recorded K P scope site host (@converts)) (category (shape site)) (view site host converts)
    (@lift K P scope site host (@converts)) (@lift_reads K P scope site host (@converts)) (@lift_global K P scope site host (@converts))

private theorem read_arity {A B C : Context.{u}} (chart : CubicalMaps.Iso A B)
    (geometric : Map A C) (lexical : Map B C) (same : chart.forward.thenMap lexical = geometric) :
    chart.backward.thenMap geometric = lexical :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (chart.backward.apply point)) same).symm.trans
      (congrArg lexical.apply (chart.forward_backward point))

private theorem display_index (W : Model (shape site)) :
    (physical site host converts W).forward.thenMap W.project = (localObject site host converts W).projection :=
  read_arity _ _ _ (projection_reads site host converts W)

section Geometric

variable {X Y : Model (shape site)}
  {R : SignatureNativeSmallAttachmentRoofConnector.Roof site.input Globular.{u} (X := X) (Y := Y)}
  (motion : ReifiedMotion site.input Globular.{u} R) (smallOld : Small.{u} R.apex.total) (smallRight : Small.{u} Y.total)

abbrev physicalApex : Model (shape site) := apex site.input Globular.{u} motion smallOld smallRight
private abbrev S := localObject site host converts (physicalApex site motion smallOld smallRight)
private abbrev physicalChart := physical site host converts (physicalApex site motion smallOld smallRight)
private abbrev before := original site host converts (physicalApex site motion smallOld smallRight)
private abbrev geometricJoint := joint site.input Globular.{u} motion smallOld smallRight

/-- Compatibility asks that the actual selected horns retain the
    original apex, the normalized apex, and the entire right trajectory. -/
abbrev Fits :=
  Compatible (S site host converts motion smallOld smallRight) (before site host converts motion smallOld smallRight)
    (together site.input Globular.{u} motion smallOld smallRight
      (S site host converts motion smallOld smallRight) (physicalChart site host converts motion smallOld smallRight))

private theorem parameter_reads :
    (together site.input Globular.{u} motion smallOld smallRight
      (S site host converts motion smallOld smallRight) (physicalChart site host converts motion smallOld smallRight)).thenMap
        (jointIndex site.input (R := R)) =
      (S site host converts motion smallOld smallRight).projection :=
  (congrArg (physicalChart site host converts motion smallOld smallRight).forward.thenMap
    (joint_index site.input Globular.{u} motion smallOld smallRight)).trans
      (display_index site host converts (physicalApex site motion smallOld smallRight))

variable (fits : Fits site host converts motion smallOld smallRight)

private abbrev reselectedName :=
  SignatureNativeCheckedTorusAnchorMatching.selected site.input Globular.{u} motion smallOld smallRight
    (S site host converts motion smallOld smallRight) (physicalChart site host converts motion smallOld smallRight)
    (before site host converts motion smallOld smallRight) (jointIndex site.input (R := R))
    (parameter_reads site host converts motion smallOld smallRight) fits

/-- The actual recorded model recovered from the reselected connector. -/
abbrev anchoredModel : RecordedModel (D site host converts) :=
  ⟨recovered site host converts (physicalApex site motion smallOld smallRight),
    reselectedName site host converts motion smallOld smallRight fits⟩

private theorem joint_held :
    (reselectedName site host converts motion smallOld smallRight fits).map.value.thenMap
      ((physicalChart site host converts motion smallOld smallRight).forward.thenMap (geometricJoint site motion smallOld smallRight)) =
    (before site host converts motion smallOld smallRight).map.value.thenMap
      ((physicalChart site host converts motion smallOld smallRight).forward.thenMap (geometricJoint site motion smallOld smallRight)) :=
  selected_reads site.input Globular.{u} motion smallOld smallRight
    (S site host converts motion smallOld smallRight) (physicalChart site host converts motion smallOld smallRight)
    (before site host converts motion smallOld smallRight) (jointIndex site.input (R := R))
    (parameter_reads site host converts motion smallOld smallRight) fits (Map.identityMap _)

private abbrev comparison := SignatureNativeSmallAttachmentAnchorReadback.physical Globular.{u} motion smallOld smallRight

/-- The reselected native name still sees the very same complete
    comparison data on the small physical connector. -/
theorem reads_reselected :
    Reselection (comparison site motion smallOld smallRight)
      ((view site host converts).obj (anchoredModel site host converts motion smallOld smallRight fits)) :=
  fromJoint (comparison site motion smallOld smallRight) (geometricJoint site motion smallOld smallRight)
    (jointOld (R := R)) (jointNew site.input Globular.{u} motion) (jointPath (R := R))
    (joint_old site.input Globular.{u} motion smallOld smallRight)
    (joint_new site.input Globular.{u} motion smallOld smallRight)
    (Map.equal_of_apply_eq (joint_path site.input Globular.{u} motion smallOld smallRight))
    (keepsDisplay site host converts (physicalApex site motion smallOld smallRight)
      (reselectedName site host converts motion smallOld smallRight fits).map)
    (joint_images site host converts (physicalApex site motion smallOld smallRight)
      (reselectedName site host converts motion smallOld smallRight fits).map (geometricJoint site motion smallOld smallRight)
      (joint_held site host converts motion smallOld smallRight fits))

end Geometric


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusReselectedAnchor
