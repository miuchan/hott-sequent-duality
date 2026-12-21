import CubicalSignatureNativeAttachmentPreservationReflection
import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusRecordedPreserves

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphBridgePreservation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry
  (physical geometricInto anchorGeometry factorGeometry anchorName anchorName_reads)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeAttachmentPreservationReflection (graph_bridge_iff)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((global site host converts).obj X).total)
  (smallY : Small.{u} ((global site host converts).obj Y).total)

/-- The actual fifth-declaration graph bridge between the two checked
    presentations preserves chosen Kan exactly when the original map does. -/
theorem geometricInto_iff :
    (geometricInto site host converts f smallX smallY).display.value.Preserves
      (anchorGeometry site host converts f smallX smallY).family.kan
      (factorGeometry site host converts f smallX smallY).family.kan ↔
    Preserves site host converts f :=
  @graph_bridge_iff K P site.input (shape site) ((global site host converts).obj X) ((global site host converts).obj Y)
    (physical site host converts f) smallX smallY (anchorName site host converts f smallX smallY)
    (anchorName_reads site host converts f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphBridgePreservation
