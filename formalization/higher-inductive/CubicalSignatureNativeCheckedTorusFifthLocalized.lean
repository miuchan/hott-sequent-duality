import CubicalSignatureNativeCheckedTorusFifthIntoImage

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthLocalized

open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusFifthIntoImage (descendImage descendImage_project)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open LocalizedEquivalence (fullImage includeFullImage)

universe u v w x

noncomputable section

section Generic

variable {D : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor D C)
  (sourceMark : ∀ {X Y}, D.Hom X Y → Prop) (targetMark : ∀ {X Y}, C.Hom X Y → Prop)
  (mark : ∀ {X Y} (f : D.Hom X Y), targetMark (view.map f) ↔ sourceMark f)

private abbrev ambient := view.comp (Localization.includeMaps (D := C) targetMark)

include mark in
private def inverses {X Y} (f : D.Hom X Y) (p : sourceMark f) : Inverse ((ambient view targetMark).map f) :=
  Localization.inverts targetMark (view.map f) ((mark f).mpr p)

variable (selected : D.Obj → C.Obj) (names : (ambient view targetMark).obj = selected)

/-- The lifted functor has the original strict objects and projects to
    the specified functor on ambient localized arrows. -/
private structure Lifted where
  value : Functor (Localization.category sourceMark) (fullImage (C := Localization.category targetMark) selected)
  obj_eq : value.obj = id
  project : value.comp (includeFullImage (C := Localization.category targetMark) selected) =
    Localization.descend sourceMark (ambient view targetMark) (inverses view sourceMark targetMark mark)
  original_project : ((Localization.includeMaps sourceMark).comp value).comp (includeFullImage (C := Localization.category targetMark) selected) =
    ambient view targetMark

private def lift : Lifted view sourceMark targetMark mark selected where
  value := descendImage (ambient view targetMark) selected names sourceMark (inverses view sourceMark targetMark mark)
  obj_eq := by subst selected; rfl
  project := descendImage_project (ambient view targetMark) selected names sourceMark (inverses view sourceMark targetMark mark)
  original_project :=
    (congrArg (Localization.includeMaps sourceMark).comp
      (descendImage_project (ambient view targetMark) selected names sourceMark (inverses view sourceMark targetMark mark))).trans
      (Localization.descend_graph sourceMark (ambient view targetMark) (inverses view sourceMark targetMark mark))

end Generic

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusMarkedReplacement (presentModel)
open SignatureNativeCheckedTorusFifthIntoImage (objects_agree)
open SignatureNativeSmallAttachmentModels (category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

set_option maxHeartbeats 1500000 in
private theorem chosenNames :
    (ambient (fifthGlobal site host converts)
      (@SignatureNativeSmallAttachmentModels.Marked B P site.input (attachment site.input Globular.{u}))).obj =
      presentModel site host converts := by
  funext X
  exact @objects_agree B P scope site host (@converts) X

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

set_option maxHeartbeats 1000000 in
private abbrev actual :=
  @lift (fifth site host converts) (category (attachment site.input Globular.{u}))
    (fifthGlobal site host converts)
    (@SignatureNativeCheckedTorusRecordedArrows.Native.Marked B P scope site host (@converts))
    (@SignatureNativeSmallAttachmentModels.Marked B P site.input (attachment site.input Globular.{u}))
    (@fifth_mark_agrees B P scope site host (@converts))
    (presentModel site host converts) (chosenNames site host converts)

/-- The native whole-horn strict fifth localization maps to the full
    ambient localized image of those same checked objects. -/
abbrev intoImage := (actual site host converts).value

abbrev objects := (actual site host converts).obj_eq

abbrev project := (actual site host converts).project

abbrev original_project := (actual site host converts).original_project

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthLocalized
