import CubicalSignatureNativeTorusRecordedModels
import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureLocalizedCocyclePresentation
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureNativeCheckedTorusFifthLocalized
import CubicalSignatureNativeSmallAttachmentMovingRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthRoofCriterion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofNerves
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel)
open SignatureNativeCheckedTorusFifthLocalized (intoImage original_project)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryReplacement image_full_from_stationary)

universe u

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

noncomputable abbrev geometric := category (attachment site.input Globular.{u})

abbrev geometricMarks {X Y : (geometric site).Obj} (arrow : (geometric site).Hom X Y) : Prop :=
  Marked (attachment site.input Globular.{u}) arrow

noncomputable abbrev GeometricLocalization := Localization.category (D := geometric site) (@geometricMarks K P scope site)

/-- Every geometric localized arrow has a representative by an original marked roof. -/
theorem represents {X Y : (geometric site).Obj} (arrow : (GeometricLocalization site).Hom X Y) :
    ∃ roof : Cocycle (@geometricMarks K P scope site) X Y, Localization.fraction (@geometricMarks K P scope site) roof = arrow :=
  Localization.fraction_surjective (@geometricMarks K P scope site) (hypercovers (attachment site.input Globular.{u})) arrow

/-- Equality of two geometric roof representatives is precisely connectedness
    through strict refinements of original marked roofs. -/
theorem represents_equality {X Y : (geometric site).Obj} (first next : Cocycle (@geometricMarks K P scope site) X Y) :
    Localization.fraction (@geometricMarks K P scope site) first = Localization.fraction (@geometricMarks K P scope site) next ↔
      Nonempty (Nerve.EdgePath (Cocycle.category (@geometricMarks K P scope site) X Y) first next) :=
  Localization.fraction_eq_iff (@geometricMarks K P scope site) (hypercovers (attachment site.input Globular.{u})) first next

noncomputable section

variable (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev checkedAttachment := attachment site.input Globular.{u}
private abbrev native := fifth site host converts
private abbrev view := @fifthGlobal K P scope site host (@converts)

def selectedLift : StrictLift (view site host converts) :=
  @SignatureNativeCheckedTorusFifthFull.strictLift K P scope site host (@converts)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

/-- The replacement criterion for the original five-declaration presentation. -/
abbrev RoofReplacement :=
  @StationaryReplacement K P site.input (checkedAttachment site) (native site host converts)
    (view site host converts)

private abbrev imageCriterion (replace : RoofReplacement site host converts) :=
  @image_full_from_stationary K P site.input (checkedAttachment site) (native site host converts)
    (view site host converts) (selectedLift site host converts)
    replace (@SignatureNativeCheckedTorusRecordedArrows.Native.Marked K P scope site host converts)
    (@fifth_mark_agrees K P scope site host (@converts)) (@presentModel K P scope site host converts)
    (@intoImage K P scope site host converts)

/-- A stationary replacement for each ambient roof makes the
    comparison from the inherited fifth localization full. -/
abbrev intoImage_full (replace : RoofReplacement site host converts) :=
  @imageCriterion K P scope site host (@converts) (@replace) (@original_project K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthRoofCriterion
