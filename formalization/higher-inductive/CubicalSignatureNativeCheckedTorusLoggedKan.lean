import CubicalSignatureNativeCheckedTorusLoggedRawDecode
import CubicalSignatureNativeCheckedTorusGraphChartReadback

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedKan

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusLoggedGeometry (src dst geometry newOld same_base parameterIso parameter_value chartIso chart_over rawDecode rawDecode_preserves
  rawDecode_base_heq chart_back_reads)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeTorusLoggedNameCover (carrier kan Labels)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeSmallKanDisplay (decode decode_preserves)
open SignatureNativeCheckedTorusGraphCharts (chart preserves boundary)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusGraphChartReadback (base_apply_heq chart_value_recovered)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.checked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem backward_value {A B : Context.{u}} (same : A = B) {d : Nat} (p : B.At d) :
    HEq ((parameterIso same).backward.apply p) p := by cases same; rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

private abbrev Source := src site host converts X
private abbrev Target := dst site host converts X size small
private abbrev Cover := geometry site host converts X size small
private abbrev base := parameterIso (same_base site host converts X size small)
private abbrev iso := chartIso site host converts X size small
private abbrev over := SignatureNativeLoggedKanCover.over (Labels (Source site host converts X))
  (SignatureNativeTorusHornRequestImage.slice (Source site host converts X).reader)

private theorem exact_project {d : Nat} (point : (carrier (Source site host converts X)).At d) :
    (Target site host converts X size small).projection.apply ((iso site host converts X size small).forward.apply point) =
      (base site host converts X size small).forward.apply ((over site host converts X).apply point) := by
  let extent := (over site host converts X).apply point
  have h : HEq ((base site host converts X size small).forward.apply extent) extent :=
    parameter_value (same_base site host converts X size small) extent
  exact eq_of_heq ((SignatureNativeCheckedTorusLoggedGeometry.chart_over_heq site host converts X size small point).trans h.symm)

def lexicalDecode : FamilyMap (Target site host converts X size small).projection (over site host converts X)
    (base site host converts X size small).backward where
  value := (iso site host converts X size small).backward
  over point :=
    ((base site host converts X size small).backward_forward
      ((over site host converts X).apply ((iso site host converts X size small).backward.apply point))).symm.trans
    (congrArg (base site host converts X size small).backward.apply
      ((exact_project site host converts X size small ((iso site host converts X size small).backward.apply point)).symm.trans
        (congrArg (Target site host converts X size small).projection.apply
          ((iso site host converts X size small).forward_backward point))))

/-- The exact native decoder retains the logged chosen Kan operation. -/
theorem lexicalDecode_preserves : (lexicalDecode site host converts X size small).Preserves
    (SignatureNativeTorusCheckedFillers.ambient (Target site host converts X size small).reader) (kan (Source site host converts X)) := by
  let new := Target site host converts X size small
  let earlier := Cover site host converts X size small
  let native := newOld site host converts X size small
  let readings := recovered_display site host converts earlier
  let lexical := chart site host converts native readings
  let intoRaw := rawDecode site host converts X size small
  let full := lexicalDecode site host converts X size small
  intro d box allowed
  have chosenFirst := preserves site host converts native readings box allowed
  have chosenNext := rawDecode_preserves site host converts X size small (lexical.mapBox box) allowed
  have values := chart_value_recovered site host converts earlier
  have totalEq : lexical.value.thenMap intoRaw.value = full.value :=
    (congrArg (fun m => m.thenMap intoRaw.value) values).trans (chart_back_reads site host converts X size small).symm
  have chartBase := base_apply_heq site host converts native readings box.parameter
  have rawBase := rawDecode_base_heq site host converts X size small
    ((SignatureNativeCheckedTorusGraphCharts.base site host converts native readings).apply box.parameter)
  have requiredBase := backward_value (same_base site host converts X size small) box.parameter
  have input : intoRaw.mapBox (lexical.mapBox box) = full.mapBox box := by
    apply Box.ext_components
    · exact eq_of_heq (rawBase.trans (chartBase.trans requiredBase.symm))
    · rfl
    · exact congrArg (fun m => m.apply box.cap) totalEq
    · intro e sub first next
      exact congrArg (fun m => m.apply (box.side.value sub first)) totalEq
  have exactValue := congrArg (fun m => m.apply ((SignatureNativeTorusCheckedFillers.ambient new.reader).compose box allowed)) totalEq
  exact exactValue.symm.trans ((congrArg intoRaw.value.apply chosenFirst).trans
    (chosenNext.trans ((kan (Source site host converts X)).compose_equal input allowed allowed)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedKan
