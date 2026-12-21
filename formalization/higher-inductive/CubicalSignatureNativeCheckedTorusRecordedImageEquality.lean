import CubicalSignatureNativeCheckedTorusRecordedEquivalence
import CubicalSignatureNativeCheckedTorusFifthLocalized

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedImageEquality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusRecordedEquivalence (faithful_image)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel)
open SignatureNativeCheckedTorusFifthLocalized (intoImage original_project)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureLocalizedRoofRefinements (originalAmbient)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option maxHeartbeats 1400000

private abbrev records := @recorded K P scope site host converts
private abbrev named := @global K P scope site host converts
private abbrev D := @diagram K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev weak := @RecordedMarked K P scope site host converts
private abbrev receives := @mark_agrees K P scope site host converts

abbrev recordedComparison :=
  originalAmbient (named site host converts) (@Marked K P site.input (shape site))
    (@weak K P scope site host converts) (@receives K P scope site host converts)

def RecordedFaithful : Prop :=
  ∀ {X Y : (records site host converts).Obj}
    {first next : (Localization.category (@weak K P scope site host converts)).Hom X Y},
    (recordedComparison site host converts).map first =
      (recordedComparison site host converts).map next → first = next

private abbrev usesRecorded (reflect : RecordedFaithful site host converts) :=
  @faithful_image (installed site host converts).models (D site host converts)
    (installed site host converts).Marked (category (shape site)) (named site host converts)
    (@Marked K P site.input (shape site)) (@receives K P scope site host converts) (@reflect)

private abbrev usesNames (reflect : RecordedFaithful site host converts) :=
  @usesRecorded K P scope site host converts reflect (@presentModel K P scope site host converts)

private abbrev usesImage (reflect : RecordedFaithful site host converts) :=
  @usesNames K P scope site host converts reflect (@intoImage K P scope site host converts)

/-- It is enough to reflect equality in the recorded localization.
    This reflects equality for the original inherited fifth arrows
    under the existing comparison into the selected geometric image. -/
abbrev intoImage_faithful (reflect : RecordedFaithful site host converts) :=
  @usesImage K P scope site host converts reflect (by exact @original_project K P scope site host converts)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedImageEquality
