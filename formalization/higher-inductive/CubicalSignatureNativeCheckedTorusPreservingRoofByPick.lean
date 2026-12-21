import CubicalSignatureNativeCheckedTorusPreservingRoofAnchor
import CubicalSignatureNativeCheckedTorusRecordedFaithfulByPick
import CubicalSignatureNativeCheckedTorusRoofNormalization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofByPick

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader)
open SignatureNativeCheckedTorusRecordedFaithfulByPick (Anchor)
open SignatureNativeCheckedTorusPreservingRoofAnchor (anchors)
open SignatureNativeCheckedTorusRoofNormalization (reader)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))

/-- The recorded preserving-roof theorem supplies the anchor for the
    same physical reader used by the native faithfulness construction. -/
theorem anchor (read : @PhysicalReader K P scope site host (@converts)) :
    @Anchor K P scope site host (@converts) small (@read) :=
  @anchors K P scope site host (@converts) small (@read)

/-- Synchronize the native anchor with the repository's canonical
    physical normalization reader. -/
theorem default_anchor :
    @Anchor K P scope site host (@converts) small (@reader K P scope site host (@converts)) :=
  @anchor K P scope site host (@converts) small (@reader K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofByPick
