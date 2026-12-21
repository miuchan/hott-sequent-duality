import CubicalSignatureNativeCheckedTorusRecordedFaithfulByPick
import CubicalSignatureNativeCheckedTorusRecordedImageEquality
import CubicalSignatureNativeCheckedTorusRecordedFactors
import CubicalSignatureNativeCheckedTorusGraphSelectedFactor
import CubicalSignatureNativeCheckedTorusPreservingRoofByPick
import CubicalSignatureNativeCheckedTorusRoofNormalization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFaithfulness

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedFaithfulByPick (Anchor fromChecks)
open SignatureNativeCheckedTorusRecordedImageEquality (intoImage_faithful)
open SignatureNativeCheckedTorusRecordedPreserves (PreservingFractions)
open SignatureNativeCheckedTorusRecordedFactors (GraphChecks)
open SignatureNativeCheckedTorusRoofNormalization (reader)
open SignatureNativeCheckedTorusPreservingRoofByPick (default_anchor)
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
set_option maxHeartbeats 1300000

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (anchor : Anchor site host converts small (@reader K P scope site host (@converts)))
  (factors : PreservingFractions site host converts)

private abbrev reflect :=
  @fromChecks K P scope site host (@converts) small (@reader K P scope site host (@converts)) anchor factors

/-- Exact chosen-Kan anchors and chosen-Kan fractions give faithfulness
    for the original marked fifth localization into its geometric image. -/
abbrev fromPreserving :=
  @intoImage_faithful K P scope site host (@converts)
    (@reflect K P scope site host (@converts) small anchor factors)

/-- By the canonical original-roof anchoring theorem, chosen-Kan
    fractions alone suffice for faithfulness of the native comparison. -/
abbrev fromFractions :=
  @fromPreserving K P scope site host (@converts) small
    (@default_anchor K P scope site host (@converts) small) factors

/-- The actual pushed completions suffice once they read the two
    original J squares under the inherited native checks. -/
abbrev fromGraphChecks (checked : GraphChecks site host converts) :=
  @fromFractions K P scope site host (@converts) small
    (@SignatureNativeCheckedTorusRecordedFactors.fromChecks K P scope site host (@converts) small (@checked))

/-- The comparison from the original marked fifth model category to
    its named geometric localization reflects equality of arrows. -/
abbrev faithful :=
  @fromGraphChecks K P scope site host (@converts) small
    (@SignatureNativeCheckedTorusGraphSelectedFactor.selected_packet K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFaithfulness
