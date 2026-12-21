import CubicalSignatureNativeCheckedTorusRoofMotion
import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusPathMatching
import CubicalSignatureNativeCheckedTorusPathGraph

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofSetup

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (original recover_selected nativeLeg nativeLeg_reads nativeLeg_marked nativeLeg_horns)
open SignatureNativeCheckedTorusRoofMotion (Setup)
open SignatureNativeCheckedTorusPathReification
  (apex leftLeg rightLeg left_preserves right_preserves left_marked nativeApex)
open SignatureNativeCheckedTorusPathMatching (lexicalJointKan)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private abbrev pref := (installed site host converts).models
private abbrev D := @diagram K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev Models := category (shape site)

private abbrev named (item : RecordedModel (D site host converts)) : Model (shape site) := (@global K P scope site host converts).obj item

private theorem read_horns {A B : (pref site host converts).Obj} (f : (pref site host converts).Hom A B)
    (preserves : PreservesHorns (checked site host converts A) (checked site host converts B)
      ((D site host converts).base (X := A) (Y := B) f) ((D site host converts).family (X := A) (Y := B) f).value) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base (X := A) (Y := B) f) ((D site host converts).family (X := A) (Y := B) f).value :=
  preserves

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

variable {X Y : RecordedModel (D site host converts)}
  (R : Cocycle (D := Models site) (Marked (shape site)) (named site host converts X) (named site host converts Y))
  (small : Small.{u} R.apex.total) (smallY : Small.{u} (named site host converts Y).total)

private abbrev refined : Model (shape site) :=
  apex site R.left R.right R.cover small smallY

private abbrev leftLeg' : Arrow (refined site host converts R small smallY) (named site host converts X) :=
  leftLeg site R.left R.right R.cover small smallY

private abbrev rightLeg' : Arrow (refined site host converts R small smallY) (named site host converts Y) :=
  rightLeg site R.left R.right R.cover small smallY

private abbrev leftExact :=
  @recover_selected K P scope site host converts X

private abbrev rightExact :=
  @recover_selected K P scope site host converts Y

private abbrev inspected :=
  nativeApex site host converts R.left R.right R.cover small smallY

private abbrev leftNative : (pref site host converts).Hom (inspected site host converts R small smallY) X.old :=
  @nativeLeg K P scope site host converts (refined site host converts R small smallY) X
    (leftLeg' site host converts R small smallY)

private abbrev rightNative : (pref site host converts).Hom (inspected site host converts R small smallY) Y.old :=
  @nativeLeg K P scope site host converts (refined site host converts R small smallY) Y
    (rightLeg' site host converts R small smallY)

/-- Read the geometric joint path apex as a simultaneous lexical
    lifting problem preserving the original two roof legs. -/
def setup : @Setup (pref site host converts) (D site host converts) X Y where
  old := nativeApex site host converts R.left R.right R.cover small smallY
  before := original site host converts (refined site host converts R small smallY)
  first := leftNative site host converts R small smallY
  next := rightNative site host converts R small smallY
  first_reads := @nativeLeg_reads K P scope site host converts (refined site host converts R small smallY) X
    (leftLeg' site host converts R small smallY)
  next_reads := @nativeLeg_reads K P scope site host converts (refined site host converts R small smallY) Y
    (rightLeg' site host converts R small smallY)
  first_horns := read_horns site host converts (leftNative site host converts R small smallY)
    (@nativeLeg_horns K P scope site host converts (refined site host converts R small smallY) X
    (leftLeg' site host converts R small smallY) (left_preserves site R.left R.right R.cover small smallY))
  next_horns := read_horns site host converts (rightNative site host converts R small smallY)
    (@nativeLeg_horns K P scope site host converts (refined site host converts R small smallY) Y
    (rightLeg' site host converts R small smallY) (right_preserves site R.left R.right R.cover small smallY))
  kan := lexicalJointKan site host converts R.left R.right R.cover small smallY
    (leftName := X) (rightName := Y) (leftExact site host converts (X := X)) (rightExact site host converts (Y := Y))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofSetup
