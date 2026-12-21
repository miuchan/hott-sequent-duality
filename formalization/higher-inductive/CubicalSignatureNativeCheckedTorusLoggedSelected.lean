import CubicalSignatureNativeCheckedTorusLoggedInstall
import CubicalSignatureNativeCheckedTorusLoggedKan

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedSelected

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusLoggedGeometry (src dst newOld geometry same_base parameterIso inputParameter
  inputParameter_heq physical_name)
open SignatureNativeCheckedTorusLoggedWedge (read_name_at)
open SignatureNativeCheckedTorusAnchorNameReadback (physical)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusLoggedInstall (chart)
open SignatureNativeCheckedTorusLoggedKan (lexicalDecode lexicalDecode_preserves)
open SignatureNativeTorusLoggedNameCover (kan)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.checked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (X : RecordedModel (@diagram K P scope site host converts))
  (size : Small.{u} (src site host converts X).scope.total) (small : Small.{u} (src site host converts X).E)

/-- The rechecked cover's exact logged Kan, on the installed native chart. -/
theorem exact_read : (SignatureNativeTorusLoggedReadback.decode
    (src site host converts X) (dst site host converts X size small)
    (chart site host converts X size small)).Preserves
      (SignatureNativeTorusCheckedFillers.ambient (dst site host converts X size small).reader)
      (kan (src site host converts X)) :=
  lexicalDecode_preserves site host converts X size small

/-- The actual selected record on the logged cover, reusing the
    original native parsing and chosen J computations. -/
def cover : RecordedModel (@diagram K P scope site host converts) :=
  ⟨newOld site host converts X size small,
    SignatureNativeTorusLoggedReadback.recorded
      (src site host converts X) (dst site host converts X size small)
      (chart site host converts X size small) (exact_read site host converts X size small) X.geometry⟩


private theorem backward_value {A B : Context.{u}} (same : A = B) {d : Nat} (p : B.At d) :
    HEq ((parameterIso same).backward.apply p) p := by cases same; exact HEq.rfl

private theorem same_name : (cover site host converts X size small).geometry.map =
    (original site host converts (geometry site host converts X size small)).map := by
  let W := geometry site host converts X size small
  let shade := dst site host converts X size small
  let iso := recoveredIso site host converts W
  let equal := same_base site host converts X size small
  let base := parameterIso equal
  apply FamilyMap.equal_of_value_eq
  intro d point
  let old := base.backward.apply point.2
  let geometric := inputParameter site host converts X size small old
  have parameter : HEq point.2 geometric :=
    (backward_value equal point.2).symm.trans (inputParameter_heq site host converts X size small old).symm
  have geomName := physical_name site host converts X size small (point.1, old)
  have origName := read_name_at site host converts W point.1 point.2 geometric parameter
  exact geomName.symm.trans ((congrArg iso.forward.apply origName.symm).trans
    (iso.forward_backward ((original site host converts W).map.value.apply point)))

/-- Rendering the actual selected record keeps the entire previously
    constructed physical logged cover, including the fifth name. -/
theorem cover_reads : (@global K P scope site host (@converts)).obj (cover site host converts X size small) =
    geometry site host converts X size small :=
  (congrArg (nameAt (Shape := Globular.{u}) site host converts (newOld site host converts X size small))
    (same_name site host converts X size small)).trans
  (recover_name site host converts (geometry site host converts X size small))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusLoggedSelected
