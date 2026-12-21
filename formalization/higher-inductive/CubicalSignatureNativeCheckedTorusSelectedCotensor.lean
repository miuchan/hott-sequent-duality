import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusSelectedSeedDescent
import CubicalSignatureNativeCheckedTorusOutgoingLeg
import CubicalSignatureNativeSmallAttachmentCotensor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (WithHorns RecordedModel presentFunctor retain introduce introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt fifthGlobal)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusOutgoingLeg (name_reads preserves_horns arity_epic)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model constant constant_kan)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u v w

noncomputable section

section Original

variable {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
  {attached : Attachment arity} {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  (render : Functor (SignatureNativeCheckedTorusRecordedArrows.models D) (category attached))
  (choose : RecordedModel D → RecordedModel D)

private def installChosen (X : (WithHorns D).Obj) : (WithHorns D).Obj :=
  retain D (choose (introduce D X))

private theorem installChosen_reads (rank : Nat)
    (reads : ∀ X, render.obj (choose X) = model attached (render.obj X) rank)
    (X : (WithHorns D).Obj) :
    ((presentFunctor D).comp render).obj (installChosen D choose X) =
      model attached (((presentFunctor D).comp render).obj X) rank :=
  (congrArg render.obj (introduce_retain D (choose (introduce D X)))).trans (reads (introduce D X))

end Original

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private abbrev attached := attachment site.input Globular.{u}
private abbrev Old := (installed site host converts).models
private abbrev D := @diagram K P scope site host converts

private theorem global_reads (old : (Old site host converts).Obj)
    (name : Recorded ((D site host converts).object old)) :
    (@global K P scope site host converts).obj (RecordedModel.mk old name) =
      @nameAt K P scope site host converts old Globular.{u} name.map := rfl

variable (X : RecordedModel (D site host converts)) (rank : Nat)

private abbrev origin : Model (attached site) := (@global K P scope site host converts).obj X

abbrev geometric : Model (attached site) := model (attached site) (origin site host converts X) rank

private abbrev constantGeom : Arrow (origin site host converts X) (geometric site host converts X rank) :=
  constant (attached site) (origin site host converts X) rank

private abbrev recoveredCotensor : (Old site host converts).Obj :=
  recovered site host converts (geometric site host converts X rank)

private abbrev cotensorName := (original site host converts (geometric site host converts X rank)).map

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

private theorem constant_seed :
    (atQ ((D site host converts).object (recoveredCotensor site host converts X rank)) seedIn).thenMap
      (cotensorName site host converts X rank).value =
        horns ((D site host converts).object (recoveredCotensor site host converts X rank)) :=
  SignatureNativeCheckedTorusSelectedSeedDescent.selected_seed X.geometry
    (original site host converts (geometric site host converts X rank)) _ _
    (@name_reads K P scope site host converts X (geometric site host converts X rank) (constantGeom site host converts X rank))
    (@preserves_horns K P scope site host converts X (geometric site host converts X rank) (constantGeom site host converts X rank)
      (constant_kan (attached site) (origin site host converts X) rank))
    (@arity_epic K P scope site host converts X (geometric site host converts X rank) (constantGeom site host converts X rank)
      (fun _ point => ⟨point, congrArg (fun map => map.apply point) (site.input.change_id (origin site host converts X).old)⟩))

/-- The full rank cotensor carries the original checker-selected horns
    and constant fifth name. -/
def selected : RecordedModel (D site host converts) :=
  ⟨recoveredCotensor site host converts X rank,
    ⟨cotensorName site host converts X rank, constant_seed site host converts X rank⟩⟩

theorem selected_reads :
    origin site host converts (selected site host converts X rank) = geometric site host converts X rank :=
  (global_reads site host converts (recoveredCotensor site host converts X rank)
    ⟨cotensorName site host converts X rank, constant_seed site host converts X rank⟩).trans
      (recover_name site host converts (geometric site host converts X rank))

set_option maxHeartbeats 1500000

attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed

private abbrev chosenCotensor (rank : Nat) (X : RecordedModel (D site host converts)) :=
  @selected K P scope site host (@converts) X rank

/-- Reinstall the selected cotensor in the original five-declaration category. -/
abbrev native (rank : Nat) (Y : (fifth site host converts).Obj) : (fifth site host converts).Obj :=
  installChosen (D site host converts) (chosenCotensor site host converts rank) Y

theorem native_reads (rank : Nat) (Y : (fifth site host converts).Obj) :
    (fifthGlobal site host converts).obj (native site host converts rank Y) =
      model (attached site) ((fifthGlobal site host converts).obj Y) rank :=
  installChosen_reads (D site host converts) (@global K P scope site host (@converts))
    (chosenCotensor site host converts rank) rank (fun X => @selected_reads K P scope site host (@converts) X rank) Y

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensor
