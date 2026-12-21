import CubicalSignatureNativeCheckedTorusGraphNameCharts

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOutgoingCast

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusGraphNameCharts (Frame Outgoing earlier physical_read)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts
private abbrev geometric (X : RecordedModel (D site host converts)) : Model (shape site) := (view site host converts).obj X

variable (X : RecordedModel (D site host converts)) {Y Z : Model (shape site)}
  (same : Y = geometric site host converts X) (f : Arrow Y Z)

/-- Retain the entire geometric map on the same selected source
    model, without reselecting any of the structure data. -/
def frame : Frame site host converts :=
  @Outgoing.mk (recorded site host converts) (category (shape site)) (view site host converts) X Z
    (@MarkedComma.castArrow (category (shape site)) Y Z (geometric site host converts X) Z same rfl f)

/-- The lifted earlier arrow acts by the original geometric display
    map before the exact source name transport. -/
theorem display_reads :
    HEq (familyArrow site host converts (earlier site host converts (frame site host converts X same f))) f.display := by
  subst Y
  exact physical_read site host converts (frame site host converts X rfl f)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOutgoingCast
