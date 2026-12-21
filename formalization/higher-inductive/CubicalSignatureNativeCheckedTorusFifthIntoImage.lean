import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeCheckedTorusMarkedReplacement
import CubicalSignatureLocalizedFullImage
import CubicalSignatureMarkedCommaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthIntoImage

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open LocalizedEquivalence (fullImage includeFullImage)

universe u v w x

noncomputable section

section Factor

variable {D : SortCategory.{u,v}} {C : SortCategory.{w,x}}
  (view : Functor D C) (chosen : D.Obj → C.Obj) (objects : view.obj = chosen)

private def factor : Functor D (fullImage chosen) := by
  subst chosen
  exact ⟨id, view.map, view.map_id, view.map_comp⟩

private theorem factor_project :
    (factor view chosen objects).comp (includeFullImage chosen) = view := by
  subst chosen
  cases view
  rfl

variable (marks : ∀ {X Y}, D.Hom X Y → Prop)
  (inverts : ∀ {X Y} (f : D.Hom X Y), marks f → Inverse (view.map f))

include inverts in
private def factor_inverts {X Y : D.Obj} (f : D.Hom X Y) (marked : marks f) :
    Inverse ((factor view chosen objects).map f) := by
  subst chosen
  let reverse := inverts f marked
  exact ⟨reverse.inv, reverse.forward_inv, reverse.inv_forward⟩

/-- Descend a marked functor into its full image, with the given
    object presentation and all ambient arrows between those objects. -/
def descendImage : Functor (Localization.category marks) (fullImage chosen) :=
  Localization.descend marks (factor view chosen objects) (factor_inverts view chosen objects marks inverts)

/-- The full-image inclusion reads precisely the original ambient
    functor after localization. -/
theorem descendImage_project :
    (descendImage view chosen objects marks inverts).comp (includeFullImage chosen) =
      Localization.descend marks view inverts := by
  apply Localization.descend_ext marks
  exact (congrArg (fun functor => functor.comp (includeFullImage chosen))
    (Localization.descend_graph marks (factor view chosen objects) (factor_inverts view chosen objects marks inverts))).trans
    ((factor_project view chosen objects).trans (Localization.descend_graph marks view inverts).symm)

end Factor
section Ambient

variable {D : SortCategory.{u,v}} {C : SortCategory.{w,x}}
  (view : Functor D C) (weak : ∀ {X Y}, C.Hom X Y → Prop)

abbrev pulledMarks {X Y : D.Obj} (f : D.Hom X Y) := weak (view.map f)

private abbrev toAmbient := view.comp (Localization.includeMaps (D := C) weak)

private def invertsAmbient {X Y : D.Obj} (f : D.Hom X Y) (marked : pulledMarks view weak f) :
    Inverse ((toAmbient view weak).map f) :=
  Localization.inverts (D := C) weak (view.map f) marked

variable (chosen : D.Obj → C.Obj) (objects : view.obj = chosen)

def markedImage : Functor (Localization.category (D := D) (pulledMarks view weak))
    (fullImage (C := Localization.category (D := C) weak) chosen) :=
  descendImage (toAmbient view weak) chosen objects (pulledMarks view weak) (invertsAmbient view weak)

theorem markedImage_project : (markedImage view weak chosen objects).comp
      (includeFullImage (C := Localization.category (D := C) weak) chosen) =
    Localization.descend (D := D) (pulledMarks view weak) (toAmbient view weak) (invertsAmbient view weak) :=
  descendImage_project (toAmbient view weak) chosen objects (pulledMarks view weak) (invertsAmbient view weak)

end Ambient

section Native

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel selectedPresentation)
open SignatureNativeSmallAttachmentModels (Marked category)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeTorusRecordedModels (Globular)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

abbrev source := fifth site host converts
abbrev target := Localized (attachment site.input Globular.{u})

abbrev sourceMarks {X Y : (source site host converts).Obj} (f : (source site host converts).Hom X Y) :=
  (installed site host converts).Marked f.val.old.val

private abbrev geometric := category (attachment site.input Globular.{u})

private abbrev targetMarks {X Y : (geometric site).Obj} (f : (geometric site).Hom X Y) :=
  Marked (attachment site.input Globular.{u}) f

/-- Use the given checked model as its own index in the full ambient
    image of the original globular presentation. -/
abbrev image := fullImage (C := target site) (presentModel site host converts)

abbrev originalAmbient : Functor (source site host converts) (target site) :=
  @Functor.comp (source site host converts) (geometric site) (target site)
    (fifthGlobal site host converts) (Localization.includeMaps (D := geometric site) (targetMarks site))

set_option maxHeartbeats 650000 in
theorem objects_agree (X : (source site host converts).Obj) :
    (originalAmbient site host converts).obj X = presentModel site host converts X :=
  rfl

private abbrev names_agree :
    (originalAmbient site host converts).obj = presentModel site host converts :=
  funext (objects_agree site host converts)

end Native
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthIntoImage
