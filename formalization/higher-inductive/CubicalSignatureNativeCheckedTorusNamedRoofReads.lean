import CubicalSignatureNativeCheckedTorusNamedRoofMotion
import CubicalSignatureNativeCheckedTorusNamedRoofMoves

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
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns models introduce retain introduce_retain)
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
open RoofLocalization (Functor)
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

universe x

private theorem retainImage {C : SortCategory.{v,w}} {Model : Type x} (D : Diagram.{u,v,w} C)
    (read : RecordedModel D → Model) (X : RecordedModel D) :
    read X = read (introduce D (retain D X)) :=
  congrArg read (introduce_retain D X).symm

variable {left right : RecordedModel (checkedDiagram site host converts)}
  (data : @Setup (installed site host converts).models (checkedDiagram site host converts) left right)

private abbrev selectedName := @Setup.chosen (installed site host converts).models
  (checkedDiagram site host converts) left right data

/-- The upper native read is the image of the retained fifth field. -/
theorem final_reads :
    (endFunctor (attached site) true).obj (motion site host converts data) =
      (@global K P scope site host converts).obj
        (@introduce (installed site host converts).models (checkedDiagram site host converts) (checkedApex site host converts data)) :=
  (@final_recorded K P scope site host converts left right data).trans
    (@retainImage (installed site host converts).models (SignatureNativeSmallAttachmentModels.Model (attached site))
      (checkedDiagram site host converts) (@global K P scope site host converts).obj
      (selectedName site host converts data))


section Readbacks

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusPrefix.installed

theorem motion_start : (motion site host converts data).start = start site host converts data := rfl

theorem first_start : (firstMove site host converts data).start = firstLeg site host converts data := rfl

theorem next_start : (nextMove site host converts data).start = nextLeg site host converts data := rfl

end Readbacks

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofMotion
