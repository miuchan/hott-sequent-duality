import CubicalSignatureNativeCheckedTorusGraphSelectedFactor
import CubicalSignatureLocalizedIdentityImageEquivalence
import CubicalSignatureNativeCheckedTorusFaithfulness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusCategoricalEquivalence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel rawToSelected)
open SignatureNativeCheckedTorusFifthLocalized (intoImage objects)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth Marked)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusRecordedPreserves (PreservingFractions)
open SignatureNativeCheckedTorusRoofNormalization (full)
open SignatureNativeCheckedTorusFaithfulness (fromFractions)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open LocalizedEquivalence (fullImageIdentityEquivalence)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (factors : PreservingFractions site host converts)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Native := Localization.category (D := fifth site host converts) (@Marked K P scope site host (@converts))
private abbrev Geometric := Localized (attachment site.input Globular.{u})

/-- Invert the original marked fifth comparison with its literal selected image. -/
abbrev intoSelected :=
  @fullImageIdentityEquivalence (Native site host converts) (Geometric site) (@presentModel K P scope site host (@converts))
    (@intoImage K P scope site host (@converts)) (@objects K P scope site host (@converts))
    (@full K P scope site host (@converts) small)
    (@fromFractions K P scope site host (@converts) small factors)

/-- The inherited native marked localization and the raw four-face torus
    localization are equivalent, given preserving fractions for strict arrows. -/
abbrev toRaw :=
  ((@intoSelected K P scope site host (@converts) small factors).val).through
    (@rawToSelected K P scope site host (@converts) small)

/-- The two native J checks on each pushed graph completion suffice
    for the explicit equivalence with the raw torus localization. -/
abbrev toRawFromGraphChecks (checked : SignatureNativeCheckedTorusRecordedFactors.GraphChecks site host converts) :=
  @toRaw K P scope site host (@converts) small
    (@SignatureNativeCheckedTorusRecordedFactors.fromChecks K P scope site host (@converts) small (@checked))

/-- The original marked fifth localization is equivalent to the raw
    four-face torus localization when the input arities are degreewise small. -/
abbrev equivalence :=
  @toRawFromGraphChecks K P scope site host (@converts) small
    (@SignatureNativeCheckedTorusGraphSelectedFactor.selected_packet K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusCategoricalEquivalence
