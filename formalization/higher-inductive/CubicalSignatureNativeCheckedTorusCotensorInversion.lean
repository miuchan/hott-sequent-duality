import CubicalSignatureNativeCheckedTorusSelectedCotensorArrows
import CubicalSignatureNativeCheckedTorusWithHornsPath
import CubicalSignatureNativeSmallAttachmentCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusCotensorInversion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth Marked)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeCheckedTorusSelectedCotensorArrows (evaluate evaluate_reads constant constant_reads constant_evaluate)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open SignatureNativeUniverseCotensorContraction (origin)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)

universe u v w x y

noncomputable section

section Transport

private theorem comp_reads {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (view : Functor S C)
    {X Y : S.Obj} {A B : C.Obj} (source : view.obj X = A) (target : view.obj Y = B)
    {first : S.Hom X Y} {next : S.Hom Y X} {a : C.Hom A B} {b : C.Hom B A}
    (firstRead : view.map first = MarkedComma.castArrow source.symm target.symm a)
    (nextRead : view.map next = MarkedComma.castArrow target.symm source.symm b) :
    view.map (S.thenDo first next) = MarkedComma.castArrow source.symm source.symm (C.thenDo a b) := by
  subst A
  subst B
  rw [view.map_comp, firstRead, nextRead]
  rfl

private theorem id_reads {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (view : Functor S C)
    {X : S.Obj} {A : C.Obj} (source : view.obj X = A) :
    view.map (S.id X) = MarkedComma.castArrow source.symm source.symm (C.id A) := by
  subst A
  exact view.map_id X

private theorem equal_of_named_line {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {attached : Attachment arity} {S : SortCategory.{v,w}} (view : Functor S (category attached))
    (strict : StrictLift view) (weak : ∀ {X Y}, S.Hom X Y → Prop)
    (agrees : ∀ {X Y} (arrow : S.Hom X Y), SignatureNativeSmallAttachmentModels.Marked attached (view.map arrow) ↔ weak arrow)
    {X path : S.Obj} (pathReads : view.obj path = SignatureNativeSmallAttachmentPointwisePath.model attached (view.obj X))
    {A : Model attached} (physical : view.obj X = A) (base : P.models.Hom A.old A.old)
    (line : RelativeMapHomotopy (A.project.thenMap (arity.change base)) A.project)
    (stationary : FixesAttachment attached A (source := A) base line)
    {first next : S.Hom X X} {a b : Arrow A A}
    (firstRead : view.map first = MarkedComma.castArrow (A := category attached) physical.symm physical.symm a)
    (nextRead : view.map next = MarkedComma.castArrow (A := category attached) physical.symm physical.symm b)
    (firstBase : a.old = base) (nextBase : b.old = base)
    (lower : (line.atEnd false).value = a.value) (upper : (line.atEnd true).value = b.value) :
    (Localization.includeMaps weak).map first = (Localization.includeMaps weak).map next := by
  subst A
  exact SignatureNativeSmallAttachmentSelectedPath.equal_of_relative view strict weak agrees pathReads base line stationary
    first next ((congrArg Arrow.old firstRead).trans firstBase) ((congrArg Arrow.old nextRead).trans nextBase)
    ((congrArg Arrow.value firstRead).trans lower.symm) ((congrArg Arrow.value nextRead).trans upper.symm)

end Transport

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev shape := attachment site.input Globular.{u}
private abbrev S := fifth site host converts
private abbrev G := category (shape site)
private abbrev view := @fifthGlobal K P scope site host (@converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthRoofCriterion.selectedLift K P scope site host (@converts)
private abbrev marks := @Marked K P scope site host (@converts)
private abbrev L := Localization.category (D := S site host converts) (@marks K P scope site host (@converts))
private abbrev maps := Localization.includeMaps (D := S site host converts) (@marks K P scope site host (@converts))

variable (Y : (S site host converts).Obj) (rank : Nat)

private abbrev N := @native K P scope site host (@converts) rank Y
private abbrev F := (view site host converts).obj Y
private abbrev A := SignatureNativeSmallAttachmentCotensor.model (shape site) (F site host converts Y) rank
private abbrev rendered := @native_reads K P scope site host (@converts) rank Y

open SignatureNativeCheckedTorusWithHornsPath (pathModel pathModel_reads)
open SignatureNativeSmallAttachmentCotensor (line line_fixes line_lower line_upper)

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

private abbrev topPath := @pathModel K P scope site host (@converts) (N site host converts Y rank)
private abbrev cap := @constant K P scope site host (@converts) Y rank
private abbrev eval := @evaluate K P scope site host (@converts) Y rank (origin rank)
private abbrev fromAmbient := SignatureNativeSmallAttachmentCotensor.evaluate (shape site) (F site host converts Y) (origin rank)
private abbrev toAmbient := SignatureNativeSmallAttachmentCotensor.constant (shape site) (F site host converts Y) rank

private abbrev backwards := (S site host converts).thenDo (eval site host converts Y rank) (cap site host converts Y rank)
private abbrev geomBackwards := (fromAmbient site host converts Y rank).thenDo (toAmbient site host converts Y rank)

private abbrev readBackwards :=
  @comp_reads (S site host converts) (G site) (view site host converts)
    (N site host converts Y rank) Y (A site host converts Y rank) (F site host converts Y)
    (rendered site host converts Y rank) rfl (eval site host converts Y rank) (cap site host converts Y rank)
    (fromAmbient site host converts Y rank) (toAmbient site host converts Y rank)
    (@evaluate_reads K P scope site host (@converts) Y rank (origin rank))
    (@constant_reads K P scope site host (@converts) Y rank)

private theorem contraction : (maps site host converts).map (backwards site host converts Y rank) =
    (maps site host converts).map ((S site host converts).id (N site host converts Y rank)) :=
  @equal_of_named_line K P site.input (shape site) (S site host converts) (view site host converts)
    (strict site host converts) (@marks K P scope site host (@converts)) (@fifth_mark_agrees K P scope site host (@converts))
    (N site host converts Y rank) (topPath site host converts Y rank)
    (@pathModel_reads K P scope site host (@converts) (N site host converts Y rank))
    (A site host converts Y rank) (rendered site host converts Y rank)
    (P.models.id (F site host converts Y).old)
    (line (shape site) (F site host converts Y) rank) (line_fixes (shape site) (F site host converts Y) rank)
    (backwards site host converts Y rank) ((S site host converts).id (N site host converts Y rank))
    (geomBackwards site host converts Y rank) (Arrow.id (A site host converts Y rank))
    (readBackwards site host converts Y rank)
    (@id_reads (S site host converts) (G site) (view site host converts) (N site host converts Y rank)
      (A site host converts Y rank) (rendered site host converts Y rank))
    (P.models.id_then _) rfl (line_lower (shape site) (F site host converts Y) rank)
    (line_upper (shape site) (F site host converts Y) rank)

/-- The constant native cotensor arrow and the origin evaluation are inverse
    after localization at the original inherited marks. -/
def constantInverse : Inverse (E := L site host converts) ((maps site host converts).map (cap site host converts Y rank)) where
  inv := (maps site host converts).map (eval site host converts Y rank)
  forward_inv := ((maps site host converts).map_comp _ _).symm.trans
    ((congrArg (maps site host converts).map (@constant_evaluate K P scope site host (@converts) Y rank (origin rank))).trans
      ((maps site host converts).map_id Y))
  inv_forward := ((maps site host converts).map_comp _ _).symm.trans
    ((contraction site host converts Y rank).trans ((maps site host converts).map_id (N site host converts Y rank)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusCotensorInversion
