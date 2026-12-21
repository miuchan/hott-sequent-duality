import CubicalSignatureNativeCheckedTorusRecordedRoofReading
import CubicalSignatureNativeCheckedTorusRecordedRefinement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusReadRefinement

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader GeometricRoof)
open SignatureNativeCheckedTorusRecordedRoofReading (motion chosen chosen_upper)
open SignatureNativeCheckedTorusRecordedRefinement (fraction_eq)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev D := @diagram K P scope site host (@converts)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (read : @PhysicalReader K P scope site host (@converts))
  {X Y : RecordedModel (D site host converts)}
  {R T : @GeometricRoof K P scope site host (@converts) X Y}
  (edge : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)

/-- Reading the two physical witnesses across one geometric refinement
    gives equal fractions in the original recorded localization. -/
abbrev selected_eq :=
  @fraction_eq K P scope site host (@converts) X Y R T edge
    (@motion K P scope site host (@converts) small (@read) X Y R)
    (@motion K P scope site host (@converts) small (@read) X Y T)
    (@chosen K P scope site host (@converts) small (@read) X Y R)
    (@chosen K P scope site host (@converts) small (@read) X Y T)
    (@chosen_upper K P scope site host (@converts) small (@read) X Y R)
    (@chosen_upper K P scope site host (@converts) small (@read) X Y T)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusReadRefinement
