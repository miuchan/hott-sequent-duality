import CubicalSignatureNativeCheckedTorusGraphCharts
import CubicalSignatureNativeCheckedTorusChartRetag

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphChartReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusGraphCharts (base chart boundary)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeTorusRecordedModels (Globular)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable (origin : (installed site host converts).models.Obj)
  {actual : SignatureNativePrefixUniverseModels.Model site.input}
  (reads : display site host converts origin = actual)

theorem base_heq : HEq (base site host converts origin reads)
    (Map.identityMap (boundary site host converts origin).scope.total) := by
  cases reads
  rfl

theorem base_apply_heq {d : Nat} (point : (boundary site host converts origin).scope.total.At d) :
    HEq ((base site host converts origin reads).apply point) point := by
  cases reads
  rfl

theorem chart_value_recovered (W : Model (attachment site.input Globular.{u})) :
    (chart site host converts (recovered site host converts W) (recovered_display site host converts W)).value =
      (recoveredIso site host converts W).backward := rfl

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphChartReadback
