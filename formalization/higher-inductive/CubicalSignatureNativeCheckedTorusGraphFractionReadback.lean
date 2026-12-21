import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusLiftedFractions
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphFractionReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusGraphGeometry
  (physical anchorRecorded anchorGeometry anchor_exact factorGeometry geometricInto geometricAnchor geometricLeft
   geometricRight left_triangle right_triangle left_mark anchor_mark left_chosen right_chosen)
open SignatureNativeCheckedTorusLiftedFractions (recordedCategory geometricCategory view marked geometricMark keeps)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected selected_reads)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v x y
noncomputable section

structure Output {S : SortCategory.{u,v}} {C : SortCategory.{x,y}} (view : Functor S C)
    (marked : ∀ {X Y}, S.Hom X Y → Prop) (keeps : ∀ {X Y}, C.Hom X Y → Prop)
    {X Y : S.Obj} (f : S.Hom X Y) where
  roof : Cocycle marked X Y
  left : keeps (view.map roof.left)
  right : keeps (view.map roof.right)
  reads : Localization.fraction marked roof = (Localization.includeMaps marked).map f

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev S := recordedCategory site host converts
private abbrev C := geometricCategory site
private abbrev name := view site host converts
private abbrev weak := @marked K P scope site host converts
private abbrev tested := @keeps K P scope site
private abbrev mark := @geometricMark K P scope site

section GenericFrame

variable {X Y A V : (S site host converts).Obj} (f : (S site host converts).Hom X Y)
  {a v : (C site).Obj} (first : a = (name site host converts).obj A)
  (second : v = (name site host converts).obj V)
  (left : (C site).Hom v ((name site host converts).obj X))
  (right : (C site).Hom v ((name site host converts).obj Y))
  (anchor : (C site).Hom a ((name site host converts).obj X)) (into : (C site).Hom a v)
  (leftMarked : mark site left) (anchorMarked : mark site anchor)
  (leftReads : (C site).thenDo into left = anchor)
  (rightReads : (C site).thenDo into right = (C site).thenDo anchor ((name site host converts).map f))
  (leftKeeps : tested site left) (rightKeeps : tested site right)

attribute [local irreducible] recordedCategory geometricCategory view keeps

include first second in
/-- The literal geometric apex names can be retained across exact
    displayed-model equalities while lifting the whole fraction. -/
def assemble : Output (name site host converts) (weak site host converts) (tested site) f := by
  subst a
  subst v
  let result := SignatureNativeCheckedTorusLiftedFractions.fraction site host converts left right leftMarked
  exact ⟨result,
    SignatureNativeCheckedTorusLiftedFractions.left_preserves site host converts left right leftMarked leftKeeps,
    SignatureNativeCheckedTorusLiftedFractions.right_preserves site host converts left right leftMarked rightKeeps,
    SignatureNativeCheckedTorusLiftedFractions.fraction_reads site host converts f left right anchor into leftMarked
      anchorMarked leftReads rightReads⟩

end GenericFrame

private abbrev D := @diagram K P scope site host converts
private abbrev readObject (X : RecordedModel (D site host converts)) : (S site host converts).Obj := X

private abbrev readArrow {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y) :
    (S site host converts).Hom (readObject site host converts X) (readObject site host converts Y) := f

private abbrev readGeometry (X : Model (attachment site.input Globular.{u})) : (C site).Obj := X

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((global site host converts).obj X).total)
  (smallY : Small.{u} ((global site host converts).obj Y).total)
  (checks : ChecksJ site host converts (factorGeometry site host converts f smallX smallY))

abbrev vertex :=
  selected site host converts (factorGeometry site host converts f smallX smallY) checks

private abbrev vertex_reads :=
  (selected_reads site host converts (factorGeometry site host converts f smallX smallY) checks).symm

private abbrev placeAnchor : (S site host converts).Obj :=
  readObject site host converts (anchorRecorded site host converts f smallX smallY)

private abbrev placeVertex : (S site host converts).Obj :=
  readObject site host converts (vertex site host converts f smallX smallY checks)

private abbrev frameResult :=
  @assemble K P scope site host converts (readObject site host converts X) (readObject site host converts Y)
    (placeAnchor site host converts f smallX smallY) (placeVertex site host converts f smallX smallY checks)
    (readArrow site host converts f)
    (readGeometry site (anchorGeometry site host converts f smallX smallY))
    (readGeometry site (factorGeometry site host converts f smallX smallY))
    (anchor_exact site host converts f smallX smallY) (vertex_reads site host converts f smallX smallY checks)

/-- Lower the actual graph factorization once its pushed name reads
    as the original native checker selection. -/
abbrev result :=
  frameResult site host converts f smallX smallY checks
    (geometricLeft site host converts f smallX smallY) (geometricRight site host converts f smallX smallY)
    (geometricAnchor site host converts f smallX smallY) (geometricInto site host converts f smallX smallY)
    (left_mark site host converts f smallX smallY) (anchor_mark site host converts f smallX smallY)
    (left_triangle site host converts f smallX smallY) (right_triangle site host converts f smallX smallY)
    (left_chosen site host converts f smallX smallY) (right_chosen site host converts f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphFractionReadback
