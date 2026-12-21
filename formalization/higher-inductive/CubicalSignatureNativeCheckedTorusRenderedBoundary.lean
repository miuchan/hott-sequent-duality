import CubicalSignatureNativeCheckedTorusSelectedName
import CubicalSignatureNativeCheckedTorusOutgoingLeg
import CubicalSignatureNativeCheckedTorusSelectedSeedDescent

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRenderedBoundary

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (recover_selected)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedTorusRoofRetag (original)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusOutgoingLeg (name_reads preserves_horns arity_epic)
open SignatureNativeCheckedTorusSelectedSeedDescent (selected_seed)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev attached := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)

section Checks

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

variable (X : RecordedModel (D site host converts))

private abbrev rendered : Model (attached site) := (@global K P scope site host (@converts)).obj X

private abbrev unit : Arrow (rendered site host converts X) (rendered site host converts X) :=
  Arrow.id (rendered site host converts X)

private theorem unit_keeps : (unit site host converts X).display.value.Preserves
    (rendered site host converts X).family.kan (rendered site host converts X).family.kan := by
  intro d box allowed
  let same := site.input.change_id (rendered site host converts X).old
  have exactBox : (unit site host converts X).display.value.mapBox box = box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) same) rfl rfl (fun _ _ _ => rfl)
  exact (rendered site host converts X).family.kan.compose_equal exactBox.symm allowed allowed

/-- A given recorded model already provides both J checks for the
    geometric name used as a prescribed boundary. -/
theorem checks : ChecksJ site host converts (rendered site host converts X) :=
  (selected_iff site host converts (rendered site host converts X)).mp
    (selected_seed X.geometry (original site host converts (rendered site host converts X)) _ _
      (@name_reads K P scope site host (@converts) X (rendered site host converts X) (unit site host converts X))
      (@preserves_horns K P scope site host (@converts) X (rendered site host converts X)
        (unit site host converts X) (@unit_keeps K P scope site host (@converts) X))
      (@arity_epic K P scope site host (@converts) X (rendered site host converts X) (unit site host converts X)
        (fun _ point => ⟨point, congrArg (fun map => map.apply point) (site.input.change_id (rendered site host converts X).old)⟩)))

end Checks

private theorem read_injective {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) (d : Nat) :
    Function.Injective (@(readSame same).apply d) := by
  cases same
  exact fun _ _ equal => equal

private theorem name_heq {first next : Model (attached site)} (same : first = next) : HEq first.name next.name := by
  cases same
  rfl

private theorem name_injective (old : (installed site host converts).models.Obj)
    {first next : Recorded ((D site host converts).object old)}
    (same : nameAt site host converts old first.map = nameAt site host converts old next.map) : first = next := by
  have sameMap : first.map = next.map := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    have sameName : (nameAt site host converts old first.map).name = (nameAt site host converts old next.map).name :=
      eq_of_heq (name_heq site same)
    have visible := congrArg (fun name => name.value.apply point.swap) sameName
    change (readSame _).apply (first.map.value.apply point) =
      (readSame _).apply (next.map.value.apply point) at visible
    exact read_injective _ d visible
  cases first
  cases next
  cases sameMap
  rfl

private theorem rendered_same {A B : RecordedModel (D site host converts)} (old : A.old = B.old)
    (same : (global site host converts).obj A = (global site host converts).obj B) : A = B := by
  rcases A with ⟨a, first⟩
  rcases B with ⟨b, next⟩
  change a = b at old
  subst b
  exact congrArg (RecordedModel.mk a) (name_injective site host converts a same)

/-- Equality of the geometric names reflects equality of the original
    selected checker models, including their whole dependent names. -/
theorem global_obj_injective : Function.Injective (@global K P scope site host (@converts)).obj := by
  intro A B same
  have readOld := congrArg (recovered site host converts) same
  have left := recover_selected site host converts A
  have right := recover_selected site host converts B
  exact rendered_same site host converts (left.symm.trans (readOld.trans right)) same

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRenderedBoundary
