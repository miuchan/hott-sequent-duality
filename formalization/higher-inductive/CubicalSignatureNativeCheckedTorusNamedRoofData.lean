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

private def readMotion {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
    {left right : RecordedModel D} (data : Setup D left right) {Result : Type (u+1)}
    (render : ∀ X : C.Obj,
      ∀ (source : FamilyMap (snd Globular.{u} (D.object X).scope.total)
        (D.object X).projection (Map.identityMap _))
        (line : RelativeMapHomotopy (snd Globular.{u} (D.object X).scope.total) (D.object X).projection),
        (line.atEnd false).value = source.value → Result) : Result :=
  render data.old data.before.map data.localLine data.starts

variable {left right : RecordedModel (checkedDiagram site host converts)}
  (data : @Setup (installed site host converts).models (checkedDiagram site host converts) left right)

private abbrev nativeModels := (@installed K P scope site host converts).models
private abbrev quoteName := (@Setup.before (nativeModels site host converts) (checkedDiagram site host converts) left right data).map
private abbrev sourceOld := @Setup.old (nativeModels site host converts) (checkedDiagram site host converts) left right data
private def sourceLine := @Setup.localLine (nativeModels site host converts) (checkedDiagram site host converts) left right data
private abbrev firstArrow := @Setup.first (nativeModels site host converts) (checkedDiagram site host converts) left right data
private abbrev nextArrow := @Setup.next (nativeModels site host converts) (checkedDiagram site host converts) left right data

abbrev start := @nameAt K P scope site host converts (sourceOld site host converts data) Globular.{u}
  (quoteName site host converts data)

abbrev leftModel := (@global K P scope site host converts).obj left
abbrev rightModel := (@global K P scope site host converts).obj right

abbrev firstLeg :=
  @namedLeg K P scope site host converts Globular.{u} (sourceOld site host converts data) left.old
    (firstArrow site host converts data) (quoteName site host converts data) left.geometry.map
    (@Setup.first_reads (nativeModels site host converts) (checkedDiagram site host converts) left right data)

abbrev nextLeg :=
  @namedLeg K P scope site host converts Globular.{u} (sourceOld site host converts data) right.old
    (nextArrow site host converts data) (quoteName site host converts data) right.geometry.map
    (@Setup.next_reads (nativeModels site host converts) (checkedDiagram site host converts) left right data)

variable (mark : (installed site host converts).Marked (firstArrow site host converts data))

section InheritedMark

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusPrefix.installed

include mark in
theorem first_marked : Marked (attached site) (firstLeg site host converts data) :=
  (@SignatureNativeCheckedTorusWedge.mark_agrees K P scope site host converts
    (sourceOld site host converts data) left.old (firstArrow site host converts data)).mpr mark

end InheritedMark

private theorem source_starts :
    ((sourceLine site host converts data).atEnd false).value = (quoteName site host converts data).value :=
  @Setup.starts (nativeModels site host converts) (checkedDiagram site host converts) left right data

abbrev motion : Motion (attached site) :=
  @readMotion (nativeModels site host converts) (checkedDiagram site host converts) left right data
    (Motion (attached site)) (@namedMotion K P scope site host converts Globular.{u})

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion
