import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureLocalizedRoofPreservingAction
import CubicalSignatureNativePreservingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedPreserves

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option maxHeartbeats 250000

private abbrev source := @recorded K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev D := @diagram K P scope site host (@converts)

private def keeps {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {A : SignatureNativeSmallAttachmentModels.Attachment arity} {X Y : Model A} (f : Arrow X Y) : Prop :=
  f.display.value.Preserves X.family.kan Y.family.kan

private theorem keeps_id {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {A : SignatureNativeSmallAttachmentModels.Attachment arity} (X : Model A) : keeps (Arrow.id X) := by
  intro d box allowed
  have comparison : (FamilyMap.identityFamily X.project).mapBox box = (Arrow.id X).display.value.mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_id X.old)).symm rfl rfl
      (fun _ _ _ => rfl)
  exact (FamilyMap.identity_preserves X.family.kan box allowed).trans
    (X.family.kan.compose_equal comparison allowed allowed)

private theorem keeps_comp {K : Context.{u}} {P : Prefix K} {arity : SignatureNativePrefixExpressions.Shape P.paths}
    {A : SignatureNativeSmallAttachmentModels.Attachment arity} {X Y Z : Model A} {f : Arrow X Y} {g : Arrow Y Z}
    (first : keeps f) (next : keeps g) : keeps (f.thenDo g) :=
  SignatureNativePreservingPathFactorization.compose_keeps A first next

attribute [local irreducible] keeps

/-- A recorded arrow keeps the originally chosen Kan operations when
    its actual global displayed map preserves those operations. -/
abbrev Preserves {X Y : (source site host converts).Obj} (f : (source site host converts).Hom X Y) :=
  keeps ((view site host converts).map (a := X) (b := Y) f)

theorem preserves_id (X : (source site host converts).Obj) :
    Preserves site host converts ((source site host converts).id X) :=
  (congrArg (fun arrow : Arrow ((view site host converts).obj X) ((view site host converts).obj X) => keeps arrow)
    ((view site host converts).map_id X)).mpr (keeps_id ((view site host converts).obj X))

theorem preserves_comp {X Y Z : (source site host converts).Obj}
    {f : (source site host converts).Hom X Y} {g : (source site host converts).Hom Y Z}
    (first : Preserves site host converts f) (next : Preserves site host converts g) :
    Preserves site host converts ((source site host converts).thenDo f g) :=
  (congrArg (fun arrow : Arrow ((view site host converts).obj X) ((view site host converts).obj Z) => keeps arrow)
    ((view site host converts).map_comp f g)).mpr (keeps_comp first next)

attribute [local semireducible] keeps

/-- Every original strict arrow has a fraction of chosen-preserving
    arrows in the original recorded localization. -/
abbrev PreservingFractions :=
  @SignatureLocalizedRoofPreservingAction.Fractions (source site host converts)
    (@RecordedMarked K P scope site host (@converts)) (@Preserves K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedPreserves
