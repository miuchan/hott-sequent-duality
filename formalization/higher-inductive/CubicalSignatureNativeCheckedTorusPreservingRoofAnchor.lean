import CubicalSignatureNativeCheckedTorusPreservingRoofFraction
import CubicalSignatureNativeCheckedTorusPreservingAlternateFraction
import CubicalSignatureNativeCheckedTorusRecordedRoofReading
import CubicalSignatureNativeCheckedTorusRecordedPreserves
import CubicalSignatureLocalizedRoofPreservingAction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofAnchor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader GeometricRoof)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureLocalizedRoofAnchors (presentRoof)
open SignatureLocalizedRoofPreservingAction (Anchors)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
  SignatureNativeSmallAttachmentModels.category
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev S := @recorded K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev named := @global K P scope site host (@converts)
private abbrev weak := @RecordedMarked K P scope site host (@converts)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (read : @PhysicalReader K P scope site host (@converts))

section Single

variable {X Y : RecordedModel (D site host converts)} (R : RecordedRoof site host converts X Y)

private abbrev original :=
  @presentRoof (S site host converts) (category (shape site)) (named site host converts)
    (@Marks K P site.input Globular.{u}) (weak site host converts) (@mark_agrees K P scope site host (@converts)) X Y R

private abbrev stock :=
  @SignatureNativeCheckedTorusRecordedRoofReading.chosen K P scope site host (@converts) small (@read) X Y
    (original site host converts R)

variable (leftKeeps : Preserves site host converts R.left) (rightKeeps : Preserves site host converts R.right)

include leftKeeps rightKeeps in
/-- The chosen normalization of a preserving recorded roof retains
    its actual fraction in the original recorded localization. -/
theorem fraction :
    Localization.fraction (weak site host converts) (stock site host converts small (@read) R) =
      Localization.fraction (weak site host converts) R := by
  let old := original site host converts R
  let select := stock site host converts small (@read) R
  let moved := @SignatureNativeCheckedTorusRecordedRoofReading.motion K P scope site host (@converts) small (@read) X Y old
  let alternate := @SignatureNativeCheckedTorusPreservingAlternateRoof.alternate K P scope site host (@converts)
    R.apex X Y old.left old.right rightKeeps old.cover
  have firstRead := @SignatureNativeCheckedTorusRecordedRoofReading.chosen_upper K P scope site host (@converts) small (@read) X Y old
  have nextRead := @SignatureNativeCheckedTorusPreservingAlternateRoof.reads K P scope site host (@converts) R.apex X Y
    old.left old.right rightKeeps old.cover
  exact (@SignatureNativeCheckedTorusPreservingRoofFraction.equal K P scope site host (@converts) X Y old moved
    leftKeeps rightKeeps select alternate firstRead nextRead).trans
      (@SignatureNativeCheckedTorusPreservingAlternateFraction.equal K P scope site host (@converts)
        X Y R rightKeeps alternate nextRead).symm

end Single

/-- The preserving anchors required by the generic ordinary roof
    action hold for the repository's chosen normalized roofs. -/
theorem anchors :
    @Anchors (S site host converts) (category (shape site)) (named site host converts)
      (@Marks K P site.input Globular.{u}) (weak site host converts) (@mark_agrees K P scope site host (@converts))
      (fun {X Y} R => Localization.fraction (weak site host converts)
        (@SignatureNativeCheckedTorusRecordedRoofReading.chosen K P scope site host (@converts) small (@read) X Y R))
      (@Preserves K P scope site host (@converts)) :=
  fun R left right => fraction site host converts small (@read) R left right

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofAnchor
