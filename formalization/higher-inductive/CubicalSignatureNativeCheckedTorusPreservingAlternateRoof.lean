import CubicalSignatureNativeCheckedTorusPreservingAlternateLegs

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateRoof

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPreservingPath (selected_reads)
open SignatureNativeCheckedTorusConnectorTriangles (UpperReads)
open SignatureNativeCheckedTorusPreservingAlternateLegs (actual physical geometric left right left_marked left_reads right_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev applied := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev named (R : RecordedModel (D site host converts)) : Model (applied site) :=
  (@global K P scope site host (@converts)).obj R

variable {A X Y : RecordedModel (D site host converts)}
  (f : Arrow (named site host converts A) (named site host converts X))
  (g : Arrow (named site host converts A) (named site host converts Y))
  (keeps : g.display.value.Preserves (named site host converts A).family.kan (named site host converts Y).family.kan)
  (mark : Marked (applied site) f)

/-- The original source roof names the already selected pointwise path
    apex and its exact checked left and right arrows. -/
def alternate :=
  @Cocycle.mk (@recorded K P scope site host (@converts)) (@RecordedMarked K P scope site host (@converts))
    X Y (actual site host converts g keeps)
    (left site host converts f g keeps) (right site host converts g keeps) (left_marked site host converts f g keeps mark)

theorem reads :
    @UpperReads K P scope site host (@converts) X Y (geometric site host converts f g keeps mark)
      (alternate site host converts f g keeps mark) :=
  ⟨(@selected_reads K P scope site host (@converts) A Y g keeps).symm,
    left_reads site host converts f g keeps, right_reads site host converts g keeps⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingAlternateRoof
