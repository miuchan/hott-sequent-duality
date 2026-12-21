import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusSelectedSeedDescent
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureLocalizedInitialCone
import CubicalSignatureNativeCheckedTorusOutgoingLeg
import CubicalSignatureNativeSmallAttachmentSelectedPath

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedPath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns retain introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth recorded presentation RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_family recovered_display preserves_kan)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name recover_selected)
open SignatureNativeTorusHornPreservation (native_preserves_horns)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentPointwisePath (constant constant_kan evaluate evaluate_marked split)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private abbrev attached := attachment site.input Globular.{u}
private abbrev Old := (installed site host converts).models
private abbrev D := @diagram K P scope site host converts

private theorem global_reads (old : (Old site host converts).Obj)
    (name : Recorded ((D site host converts).object old)) :
    (@global K P scope site host converts).obj (RecordedModel.mk old name) =
      @nameAt K P scope site host converts old Globular.{u} name.map := rfl

variable (X : RecordedModel (D site host converts))

private abbrev origin : Model (attached site) := (@global K P scope site host converts).obj X

abbrev geometric : Model (attached site) :=
  SignatureNativeSmallAttachmentPointwisePath.model (attached site) (origin site host converts X)

private abbrev constantGeom : Arrow (origin site host converts X) (geometric site host converts X) :=
  constant (attached site) (origin site host converts X)

private abbrev recoveredPath : (Old site host converts).Obj := recovered site host converts (geometric site host converts X)
private abbrev pathName := (original site host converts (geometric site host converts X)).map

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

open SignatureNativeCheckedTorusOutgoingLeg (name_reads preserves_horns arity_epic)

private theorem constant_seed :
    (atQ ((D site host converts).object (recoveredPath site host converts X)) seedIn).thenMap
      (pathName site host converts X).value = horns ((D site host converts).object (recoveredPath site host converts X)) :=
  SignatureNativeCheckedTorusSelectedSeedDescent.selected_seed X.geometry
    (original site host converts (geometric site host converts X)) _ _
    (@name_reads K P scope site host converts X (geometric site host converts X) (constantGeom site host converts X))
    (@preserves_horns K P scope site host converts X (geometric site host converts X) (constantGeom site host converts X)
      (constant_kan (attached site) (origin site host converts X)))
    (@arity_epic K P scope site host converts X (geometric site host converts X) (constantGeom site host converts X)
      (fun _ point => ⟨point, congrArg (fun map => map.apply point) (site.input.change_id (origin site host converts X).old)⟩))

/-- The pointwise stationary path display carries the originally
    checked fifth declaration, with its entire name taken constantly. -/
def selected : RecordedModel (D site host converts) :=
  ⟨recoveredPath site host converts X, ⟨pathName site host converts X, constant_seed site host converts X⟩⟩

theorem selected_reads :
    origin site host converts (selected site host converts X) = geometric site host converts X :=
  (global_reads site host converts (recoveredPath site host converts X)
    ⟨pathName site host converts X, constant_seed site host converts X⟩).trans
      (recover_name site host converts (geometric site host converts X))


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedPath
