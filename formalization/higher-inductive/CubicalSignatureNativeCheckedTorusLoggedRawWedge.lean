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
open SignatureNativeCheckedTorusHornReplacement (wedgeIn)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeTorusLoggedNameCover (liftedName lifted_wedge wedgeGraph)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option maxHeartbeats 650000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

def inputParameter {d : Nat} (p : (src site host converts X).scope.total.At d) :
    (site.input.space (geometry site host converts X size small).old).At d := p

theorem inputParameter_heq {d : Nat} (p : (src site host converts X).scope.total.At d) :
    HEq (inputParameter site host converts X size small p) p := HEq.rfl

theorem physical_name {d : Nat} (point : (Product Globular.{u} (src site host converts X).scope.total).At d) :
    (recoveredIso site host converts (geometry site host converts X size small)).forward.apply
      ((geometry site host converts X size small).name.value.apply
        (inputParameter site host converts X size small point.2, point.1)) =
    (chartIso site host converts X size small).forward.apply
      ((liftedName (src site host converts X) X.geometry).value.apply point) := rfl

/-- Evaluating the geometric wedge is exactly the original wedge
    followed by the logged graph and its small reification. -/
theorem physical_wedge {d : Nat} (point : (Product Wedge.{u} (src site host converts X).scope.total).At d) :
    (recoveredIso site host converts (geometry site host converts X size small)).forward.apply
      ((geometry site host converts X size small).name.value.apply (inputParameter site host converts X size small point.2, wedgeIn.apply point.1)) =
    (chartIso site host converts X size small).forward.apply
      ((wedgeGraph (src site host converts X)).value.apply ((wedgeMap (src site host converts X).reader).apply point)) := by
  have raw := congrArg (fun map => map.apply point) (lifted_wedge (src site host converts X) X.geometry)
  exact congrArg (chartIso site host converts X size small).forward.apply raw

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedGeometry
