import CubicalSignatureNativeCheckedTorusFifthRoofCriterion
import CubicalSignatureLocalizedRoofWordDescent

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofEquality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel)
open SignatureNativeCheckedTorusFifthLocalized (intoImage original_project)
open SignatureNativeCheckedTorusFifthRoofCriterion (geometric geometricMarks)
open SignatureLocalizedRoofWordDescent (Normalization image_faithful)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option maxHeartbeats 1100000

private abbrev checkedAttachment := attachment site.input Globular.{u}
private abbrev native := fifth site host converts
private abbrev view := @fifthGlobal K P scope site host (@converts)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

private abbrev actualMark :=
  @SignatureNativeCheckedTorusRecordedArrows.Native.Marked K P scope site host converts

/-- The equality conditions on ambient roofs, with the literal fifth
    arrows and their original marked denominators. -/
abbrev RoofAction :=
  @Normalization (native site host converts) (geometric site) (view site host converts)
    (@geometricMarks K P scope site) (hypercovers (checkedAttachment site))
    (@actualMark K P scope site host converts)

private abbrev wordCriterion (normal : RoofAction site host converts) :=
  @image_faithful (native site host converts) (geometric site) (view site host converts)
    (@geometricMarks K P scope site) (hypercovers (checkedAttachment site))
    (@actualMark K P scope site host converts) normal
    (@fifth_mark_agrees K P scope site host (@converts))

private abbrev namedCriterion (normal : RoofAction site host converts) :=
  @wordCriterion K P scope site host (@converts) normal (@presentModel K P scope site host converts)

private abbrev faithfulCriterion (normal : RoofAction site host converts) :=
  @namedCriterion K P scope site host (@converts) normal (@intoImage K P scope site host converts)

/-- A roof action reflects equality for the actual native fifth
    localization, including words involving inverses. -/
abbrev intoImage_faithful (normal : RoofAction site host converts) :=
  @faithfulCriterion K P scope site host (@converts) normal (by exact @original_project K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofEquality
