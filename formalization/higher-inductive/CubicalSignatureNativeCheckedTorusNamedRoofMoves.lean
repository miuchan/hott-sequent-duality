import CubicalSignatureNativeCheckedTorusNamedRoofData
import CubicalSignatureNativeCheckedTorusRoofMotion
import CubicalSignatureNativeCheckedTorusNamedLeg
import CubicalSignatureNativeCheckedTorusNamedMotion
import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeSmallAttachmentMovingRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (familyArrow)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns retain introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal nameAt motionAt motionAt_reads motionAt_fixed_leg)
open SignatureNativeCheckedTorusJointReplacement
  (jointMap jointLeft jointRight jointBase joint_left joint_right joint_base joint_compatible_iff canonicalApex
    displayLine displayLine_start displayLine_leg displayLine_selected)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentMovingNames (end_named)
open SignatureNativeCheckedTorusNamedLeg (namedLeg)
open SignatureNativeCheckedTorusNamedMotion (namedMotion)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move endFunctor)
open SignatureNativeSmallAttachmentMovingRoofs (fixed stationaryMove startRoof roof StationaryRefinement)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option maxHeartbeats 900000

private abbrev checkedDiagram := @diagram K P scope site host converts
private abbrev attached := attachment site.input Globular.{u}

section Named

variable {X Y : (installed site host converts).models.Obj}

private abbrev scopeAt (X : (installed site host converts).models.Obj) :=
  (checkedDiagram site host converts).object X

private abbrev chartName (X : (installed site host converts).models.Obj) :=
  FamilyMap (snd Globular.{u} (scopeAt site host converts X).scope.total)
    (scopeAt site host converts X).projection (Map.identityMap _)

private abbrev chartLine (X : (installed site host converts).models.Obj) :=
  RelativeMapHomotopy (snd Globular.{u} (scopeAt site host converts X).scope.total)
    (scopeAt site host converts X).projection

variable (source : chartName site host converts X) (line : chartLine site host converts X)
  (starts : (line.atEnd false).value = source.value)

private abbrev moving :=
  @namedMotion K P scope site host converts Globular.{u} X source line starts

variable (f : (installed site host converts).models.Hom X Y)
  (target : chartName site host converts Y)
  (reads : source.value.thenMap ((checkedDiagram site host converts).family f).value =
    (tensor (Map.identityMap Globular.{u}) ((checkedDiagram site host converts).base f)).thenMap target.value)
  (held : ∀ {d : Nat} (point : (Product Globular.{u} (scopeAt site host converts X).scope.total).At d),
    ((checkedDiagram site host converts).family f).value.apply (line.line point) =
      (scopeAt site host converts Y).E.restrict
        (((checkedDiagram site host converts).family f).value.apply (source.value.apply point)) CubeSub.weaken)

private abbrev namedTarget := @nameAt K P scope site host converts Y Globular.{u} target
private abbrev namedStart := @nameAt K P scope site host converts X Globular.{u} source
private abbrev strictLeg := @namedLeg K P scope site host converts Globular.{u} X Y f source target reads

set_option maxHeartbeats 1300000 in
include held in
private theorem stationary_reads {d : Nat} (point : ((attached site).total (namedStart site host converts source).old).At d) :
    (strictLeg site host converts source f target reads).value.apply
      ((@motionAt K P scope site host converts Globular.{u} X line).line point) =
    (namedTarget site host converts target).total.restrict
      ((namedTarget site host converts target).name.value.apply
        (((attached site).map (strictLeg site host converts source f target reads).old).value.apply point)) CubeSub.weaken :=
  let leg := strictLeg site host converts source f target reads
  (@motionAt_fixed_leg K P scope site host converts Globular.{u} X Y f line source (@held) d point).trans
    (congrArg (fun (map : Map ((attached site).total (namedStart site host converts source).old)
      (namedTarget site host converts target).total) =>
        (namedTarget site host converts target).total.restrict (map.apply point) CubeSub.weaken) leg.reads)

private def moveNamed :
    Move (moving site host converts source line starts) (fixed (namedTarget site host converts target)) :=
  @stationaryMove K P site.input (attached site) (moving site host converts source line starts)
    (namedTarget site host converts target) (strictLeg site host converts source f target reads)
    (@stationary_reads K P scope site host converts X Y source line f target reads (@held))

end Named

variable {left right : RecordedModel (checkedDiagram site host converts)}
  (data : @Setup (installed site host converts).models (checkedDiagram site host converts) left right)

private abbrev nativeModels := (@installed K P scope site host converts).models
private abbrev quoteName := (@Setup.before (nativeModels site host converts) (checkedDiagram site host converts) left right data).map
private abbrev sourceOld := @Setup.old (nativeModels site host converts) (checkedDiagram site host converts) left right data
private def sourceLine := @Setup.localLine (nativeModels site host converts) (checkedDiagram site host converts) left right data
private abbrev firstArrow := @Setup.first (nativeModels site host converts) (checkedDiagram site host converts) left right data
private abbrev nextArrow := @Setup.next (nativeModels site host converts) (checkedDiagram site host converts) left right data

private theorem source_starts :
    ((sourceLine site host converts data).atEnd false).value = (quoteName site host converts data).value :=
  @Setup.starts (nativeModels site host converts) (checkedDiagram site host converts) left right data

variable (mark : (installed site host converts).Marked (firstArrow site host converts data))

abbrev firstMove :=
  @moveNamed K P scope site host converts (sourceOld site host converts data) left.old
    (quoteName site host converts data) (sourceLine site host converts data)
    (source_starts site host converts data)
    (firstArrow site host converts data) left.geometry.map
    (@Setup.first_reads (nativeModels site host converts) (checkedDiagram site host converts) left right data)
    (@Setup.holdsFirst (nativeModels site host converts) (checkedDiagram site host converts) left right data)

abbrev nextMove :=
  @moveNamed K P scope site host converts (sourceOld site host converts data) right.old
    (quoteName site host converts data) (sourceLine site host converts data)
    (source_starts site host converts data)
    (nextArrow site host converts data) right.geometry.map
    (@Setup.next_reads (nativeModels site host converts) (checkedDiagram site host converts) left right data)
    (@Setup.holdsNext (nativeModels site host converts) (checkedDiagram site host converts) left right data)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion
