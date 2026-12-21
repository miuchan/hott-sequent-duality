import CubicalSignatureNativeCheckedTorusChartRetag
import CubicalSignatureNativeSmallAttachmentReselectedAnchor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorNameReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusChartRetag (recoveredIso)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusRecordedGlobal (nameAt)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) :=
  ⟨Prod.swap, fun _ _ => rfl⟩

private theorem name_keeps {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {cell : Context.{u}} {first next : Model (attachment arity cell)} (same : first = next) :
    (readName (chosen := first) (original := next) (congrArg Model.display same)).value = next.name.value := by
  cases same
  rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev shape := attachment site.input Globular.{u}

variable (W : Model (shape site))

abbrev localObject := checked site host converts (recovered site host converts W)

abbrev Name := FamilyMap (snd Globular.{u} (localObject site host converts W).scope.total)
  (localObject site host converts W).projection (Map.identityMap _)

abbrev physical : Iso (localObject site host converts W).E W.total :=
  (recoveredIso site host converts W).symm

variable (name : Name site host converts W)

abbrev geometricName : Model (shape site) :=
  @nameAt K P scope site host (@converts) (recovered site host converts W) Globular.{u} name

theorem keepsDisplay : (geometricName site host converts W name).display = W.display :=
  recovered_display site host converts W

private theorem geometric_name :
    (readName (chosen := geometricName site host converts W name) (original := W)
      (keepsDisplay site host converts W name)).value = (swap.thenMap name.value).thenMap (physical site host converts W).forward := by
  rfl

variable {T : Context.{u}} (joint : Map W.total T)

private abbrev before := (original site host converts W).map

/-- A held lexical request reads as the same held request on the
    selected global name, including the entire exterior arity. -/
theorem joint_images
    (held : name.value.thenMap ((physical site host converts W).forward.thenMap joint) =
      (before site host converts W).value.thenMap ((physical site host converts W).forward.thenMap joint)) :
    (readName (chosen := geometricName site host converts W name) (original := W)
      (keepsDisplay site host converts W name)).value.thenMap joint = W.name.value.thenMap joint :=
  (congrArg (fun map => map.thenMap joint) (geometric_name site host converts W name)).trans
    ((congrArg swap.thenMap held).trans
      ((congrArg (fun map => map.thenMap joint) (geometric_name site host converts W (before site host converts W))).symm.trans
        (congrArg (fun map => map.thenMap joint) (name_keeps (recover_name site host converts W)))))

/-- The recovered original lexical name reads as the literal physical
    name, with only the order of the two parameters exchanged. -/
theorem lexical_original_reads :
    (before site host converts W).value.thenMap (physical site host converts W).forward =
      swap.thenMap W.name.value := by
  have selected : (swap.thenMap (before site host converts W).value).thenMap (physical site host converts W).forward =
      W.name.value :=
    (geometric_name site host converts W (before site host converts W)).symm.trans
      (name_keeps (recover_name site host converts W))
  apply Map.equal_of_apply_eq
  rintro d ⟨point, parameter⟩
  exact congrArg (fun read => read.apply (parameter, point)) selected

/-- A whole-name equality on the physical display can be read in
    the unmodified lexical name, including all exterior parameters. -/
theorem original_images {T : Context.{u}} (first next : Map W.total T)
    (agrees : W.name.value.thenMap first = W.name.value.thenMap next) :
    (before site host converts W).value.thenMap ((physical site host converts W).forward.thenMap first) =
      (before site host converts W).value.thenMap ((physical site host converts W).forward.thenMap next) := by
  have displayReads : W.name.value =
      (swap.thenMap (before site host converts W).value).thenMap (physical site host converts W).forward :=
    (name_keeps (recover_name site host converts W)).symm.trans
      (geometric_name site host converts W (before site host converts W))
  have images := (congrArg (fun map => map.thenMap first) displayReads).symm.trans
    (agrees.trans (congrArg (fun map => map.thenMap next) displayReads))
  exact Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.swap) images

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusAnchorNameReadback
