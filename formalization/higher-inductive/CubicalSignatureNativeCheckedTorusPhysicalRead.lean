import CubicalSignatureNativeCheckedTorusPhysicalReadData

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalRead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofSetup (setup)
open SignatureNativeCheckedTorusRoofRetag (recover_name nativeLeg_display atRecovered)
open SignatureNativeCheckedTorusRoofMotion
  (Setup motion start firstLeg nextLeg firstMove nextMove first_start next_start final_recorded)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg smallApex left_marked)
open SignatureNativeCheckedTorusPhysicalMotion (reified_path left_chart right_chart)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof physical normalProject towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion (reified)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move endFunctor)
open SignatureNativeSmallAttachmentMovingRoofs (fixed roof)
open SignatureNativeSmallKanDisplay (decode)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open SignatureNativeCheckedTorusPhysicalReadData (readArrows upperApex attached D view refined leftPathLeg rightPathLeg
  physicalSmall prepared moving leftMove rightMove startsAtPath first_move_eq next_move_eq)

universe u v w x y

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] SignatureNativeCheckedTorusRoofSetup.setup

variable {X Y : RecordedModel (D site host converts)}
  (R : Roof site.input Globular.{u} (X := (view site host converts).obj X) (Y := (view site host converts).obj Y))
  (smallA : Small.{u} R.apex.total) (smallY : Small.{u} ((view site host converts).obj Y).total)

private def tellFrames :=
  @readArrows K P site.input Globular.{u} ((view site host converts).obj X) ((view site host converts).obj Y)
    R (physicalSmall site host converts R smallA smallY) (refined site host converts R smallA smallY)
    (moving site host converts R smallA smallY) (startsAtPath site host converts R smallA smallY)
    (reified_path site R smallA smallY).symm

private def tellLeft :=
  @tellFrames K P scope site host converts X Y R smallA smallY (leftMove site host converts R smallA smallY)

private def tellLegs :=
  @tellLeft K P scope site host converts X Y R smallA smallY (rightMove site host converts R smallA smallY)

private def tellGeometry :=
  @tellLegs K P scope site host converts X Y R smallA smallY
    (leftPathLeg site host converts R smallA smallY) (rightPathLeg site host converts R smallA smallY)

private def tellEquations :=
  @tellGeometry K P scope site host converts X Y R smallA smallY
    (first_move_eq site host converts R smallA smallY) (next_move_eq site host converts R smallA smallY)

/-- The actual named motion reads on the physical joint path apex, with
    the same strict legs and the same whole upper roof. -/
def read :=
  @tellEquations K P scope site host converts X Y R smallA smallY
    (heq_of_eq (left_chart site R smallA smallY)) (heq_of_eq (right_chart site R smallA smallY))
    HEq.rfl HEq.rfl (left_marked site R.left R.right R.cover smallA smallY)

abbrev motionOnPath := (read site host converts R smallA smallY).val

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalRead
