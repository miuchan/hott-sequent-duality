import CubicalSignatureNativeCheckedTorusLoggedGeometry

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeTorusLoggedNameCover (carrier Labels kan)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallKanDisplay (decode decode_preserves)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 600000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

abbrev rawProjection := SignatureNativeLoggedKanCover.over (Labels (src site host converts X))
  (SignatureNativeTorusHornRequestImage.slice (src site host converts X).reader)

private theorem raw_parameter : site.input.space (geometry site host converts X size small).old =
    (src site host converts X).scope.total := rfl

/-- Read the physically small logged display back into its original
    raw logged carrier using the exact parameter comparison. -/
def rawDecode : FamilyMap (geometry site host converts X size small).project
    (rawProjection site host converts X) (parameterIso (raw_parameter site host converts X size small)).forward :=
  decode (rawProjection site host converts X) (SignatureNativeTorusLoggedNameCover.small _ size small)

theorem rawDecode_preserves : (rawDecode site host converts X size small).Preserves
    (geometry site host converts X size small).family.kan (kan (src site host converts X)) :=
  decode_preserves (rawProjection site host converts X) (SignatureNativeTorusLoggedNameCover.small _ size small) (kan _)

theorem rawDecode_base_heq {d : Nat}
    (point : (site.input.space (geometry site host converts X size small).old).At d) :
    HEq ((parameterIso (raw_parameter site host converts X size small)).forward.apply point) point :=
  parameter_value (raw_parameter site host converts X size small) point

theorem chart_back_reads : (chartIso site host converts X size small).backward =
    (recoveredIso site host converts (geometry site host converts X size small)).backward.thenMap
      (rawDecode site host converts X size small).value := rfl

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedGeometry
