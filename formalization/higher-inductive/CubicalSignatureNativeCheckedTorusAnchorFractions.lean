import CubicalSignatureNativeSmallAttachmentAnchorReadback
import CubicalSignatureNativeCheckedTorusSelectedPath

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorFractions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusRecordedFull (lift lift_reads lift_global)
open SignatureNativeSmallAttachmentModels (Model category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison anchor_selected)
open SignatureNativeSmallAttachmentStationaryRoofReading (originalImage)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev shape := attachment site.input Globular.{u}
private abbrev sourceModels := @recorded K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev marks := @RecordedMarked K P scope site host (@converts)
private abbrev markReads := @mark_agrees K P scope site host (@converts)

private def strict : StrictLift (view site host converts) :=
  @StrictLift.mk (sourceModels site host converts) (category (shape site)) (view site host converts)
    (@lift K P scope site host (@converts)) (@lift_reads K P scope site host (@converts)) (@lift_global K P scope site host (@converts))

private def chosenPath (Y : (sourceModels site host converts).Obj) : (sourceModels site host converts).Obj :=
  @SignatureNativeCheckedTorusSelectedPath.selected K P scope site host (@converts) Y

private theorem chosenPath_reads (Y : (sourceModels site host converts).Obj) :
    (view site host converts).obj (chosenPath site host converts Y) =
      SignatureNativeSmallAttachmentPointwisePath.model (shape site) ((view site host converts).obj Y) :=
  @SignatureNativeCheckedTorusSelectedPath.selected_reads K P scope site host (@converts) Y

private abbrev rendered (X : (sourceModels site host converts).Obj) : Model (shape site) :=
  (view site host converts).obj X
private abbrev ChosenRoof (X Y : (sourceModels site host converts).Obj) :=
  Cocycle (D := sourceModels site host converts) (marks site host converts) X Y

private abbrev image {X Y : (sourceModels site host converts).Obj} (source : ChosenRoof site host converts X Y) :
    SignatureNativeSmallAttachmentRoofConnector.Roof site.input Globular.{u} (X := rendered site host converts X)
      (Y := rendered site host converts Y) :=
  originalImage (view site host converts) (marks site host converts) (markReads site host converts) source

attribute [local irreducible] chosenPath

variable {X Y connector : (sourceModels site host converts).Obj} (old new : ChosenRoof site host converts X Y)
  (comparison : GeometricComparison Globular.{u} (rendered site host converts connector)
    (image site host converts old) (image site host converts new))

/-- A stationary comparison on an actual selected connector gives
    equality in the original recorded localization. The path chart
    comes from the checked pointwise path object of the fixed target. -/
abbrev equal_fractions :=
  @anchor_selected K P site.input (shape site) (sourceModels site host converts)
    (view site host converts) (strict site host converts) (marks site host converts) (markReads site host converts)
    X Y connector (chosenPath site host converts Y) old new (chosenPath_reads site host converts Y)
    comparison.toOld comparison.toNew comparison.markedNew comparison.leftAgrees comparison.baseAgrees comparison.line
    comparison.fixed comparison.lower comparison.upper

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorFractions
