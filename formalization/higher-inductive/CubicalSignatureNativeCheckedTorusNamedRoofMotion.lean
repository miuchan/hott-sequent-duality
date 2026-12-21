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

private theorem movedEnd (target : chartName site host converts X) (side : Bool)
    (ends : (line.atEnd side).value = target.value) :
    ((endFunctor (attached site) side).obj (moving site host converts source line starts)) =
      @nameAt K P scope site host converts X Globular.{u} target :=
  end_named (attached site) (@nameAt K P scope site host converts X Globular.{u} source)
    (@motionAt K P scope site host converts Globular.{u} X line) side
    (@nameAt K P scope site host converts X Globular.{u} target).name
    (@motionAt_reads K P scope site host converts Globular.{u} X line target side ends)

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

private abbrev chosenName := @Setup.chosen (installed site host converts).models (checkedDiagram site host converts) left right data

abbrev checkedApex :=
  @retain (installed site host converts).models (checkedDiagram site host converts)
    (chosenName site host converts data)

private abbrev NameIn {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C) (X : C.Obj) :=
  FamilyMap (snd Globular.{u} (D.object X).scope.total) (D.object X).projection (Map.identityMap _)

private abbrev LineIn {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C) (X : C.Obj) :=
  RelativeMapHomotopy (snd Globular.{u} (D.object X).scope.total) (D.object X).projection

private theorem readEnd {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
    {left right : RecordedModel D} (data : Setup D left right) {Moving Model : Type (u+1)}
    (render : ∀ X : C.Obj, ∀ (source : NameIn D X) (line : LineIn D X), (line.atEnd false).value = source.value → Moving)
    (evaluate : Moving → Model) (readName : ∀ X : C.Obj, NameIn D X → Model)
    (reads : ∀ X : C.Obj, ∀ (source : NameIn D X) (line : LineIn D X) (starts : (line.atEnd false).value = source.value)
      (upper : NameIn D X), (line.atEnd true).value = upper.value → evaluate (render X source line starts) = readName X upper) :
    evaluate (render data.old data.before.map data.localLine data.starts) =
      readName data.chosen.old data.chosen.geometry.map :=
  reads data.old data.before.map data.localLine data.starts data.chosen.geometry.map data.selects

section GlobalRead

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusPrefix.installed

private theorem global_reads (named : RecordedModel (checkedDiagram site host converts)) :
    @nameAt K P scope site host converts named.old Globular.{u} named.geometry.map =
      (@global K P scope site host converts).obj named := rfl

end GlobalRead

/-- The upper apex of the stationary motion is the selected recorded model. -/
theorem final_recorded :
    (endFunctor (attached site) true).obj (motion site host converts data) =
      (@global K P scope site host converts).obj (chosenName site host converts data) :=
  (@readEnd (nativeModels site host converts) (checkedDiagram site host converts) left right data
    (Motion (attached site)) (SignatureNativeSmallAttachmentModels.Model (attached site))
    (@namedMotion K P scope site host converts Globular.{u})
    (endFunctor (attached site) true).obj
    (fun X name => @nameAt K P scope site host converts X Globular.{u} name)
    (fun X source line lower upper reads =>
      @movedEnd K P scope site host converts X source line lower upper true reads)).trans
    (global_reads site host converts (chosenName site host converts data))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion
