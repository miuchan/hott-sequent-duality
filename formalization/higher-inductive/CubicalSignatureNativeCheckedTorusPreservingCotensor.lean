import CubicalSignatureNativeCheckedTorusSelectedCotensorAction
import CubicalSignatureNativeCheckedTorusPreservingCategory

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingCotensor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusSelectedCotensor (selected selected_reads)
open SignatureNativeCheckedTorusSelectedCotensorAction (recordedFunctor recorded_reads recorded_marked recorded_preserves)
open SignatureNativeCheckedTorusPreservingCategory (preserving marked)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model constant_kan)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u v w x y

noncomputable section

private theorem cast_keeps {C : SortCategory.{x,y}} (keeps : ∀ {A B}, C.Hom A B → Prop)
    {A B X Y : C.Obj} (source : A = X) (target : B = Y) {arrow : C.Hom A B} (witness : keeps arrow) :
    keeps (MarkedComma.castArrow source target arrow) := by
  cases source
  cases target
  exact witness

private theorem natural_of_casts {S : SortCategory.{v,w}} {C : SortCategory.{x,y}}
    (present : Functor S C) (strict : StrictLift present) {X Y X' Y' : S.Obj}
    {A B : C.Obj} (x : present.obj X' = A) (y : present.obj Y' = B)
    (f : S.Hom X Y) (g : S.Hom X' Y') (first : S.Hom X X') (next : S.Hom Y Y')
    (geoFirst : C.Hom (present.obj X) A) (geoNext : C.Hom (present.obj Y) B) (geoMap : C.Hom A B)
    (readFirst : present.map first = MarkedComma.castArrow rfl x.symm geoFirst)
    (readNext : present.map next = MarkedComma.castArrow rfl y.symm geoNext)
    (readMap : present.map g = MarkedComma.castArrow x.symm y.symm geoMap)
    (natural : C.thenDo (present.map f) geoNext = C.thenDo geoFirst geoMap) :
    S.thenDo f next = S.thenDo first g := by
  subst A
  subst B
  have same : present.map (S.thenDo f next) = present.map (S.thenDo first g) := by
    rw [present.map_comp, present.map_comp, readFirst, readNext, readMap]
    exact natural
  exact (strict.recovers _).symm.trans ((congrArg strict.lift same).trans (strict.recovers _))

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (rank : Nat)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev S := preserving site host converts
private abbrev R := recorded site host converts
private abbrev attached := attachment site.input Globular.{u}
private abbrev geom := category (attached site)
private abbrev view := @global K P scope site host (@converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts)
private abbrev chart (X : (S site host converts).Obj) := @selected_reads K P scope site host (@converts) X rank
private abbrev constRaw (X : (S site host converts).Obj) :=
  SignatureNativeSmallAttachmentCotensor.constant (attached site) ((view site host converts).obj X) rank
private abbrev recordedPower := @recordedFunctor K P scope site host (@converts) rank

/-- The actual all-rank selected cotensor on the preserving-recorded objects. -/
abbrev power (X : (S site host converts).Obj) := @selected K P scope site host (@converts) X rank

private abbrev constGeometric (X : (S site host converts).Obj) :=
  MarkedComma.castArrow (A := geom site) rfl (chart site host converts rank X).symm (constRaw site host converts rank X)

private abbrev constRecorded (X : (S site host converts).Obj) :=
  (strict site host converts).lift (constGeometric site host converts rank X)

private abbrev const_reads (X : (S site host converts).Obj) :=
  (strict site host converts).reads (constGeometric site host converts rank X)

private def keeps {A B : Model (attached site)} (arrow : Arrow A B) : Prop :=
  arrow.display.value.Preserves A.family.kan B.family.kan

private theorem const_preserves (X : (S site host converts).Obj) :
    Preserves site host converts (constRecorded site host converts rank X) :=
  (congrArg (@keeps K P scope site _ _) (const_reads site host converts rank X)).mpr
    (@cast_keeps (geom site) (@keeps K P scope site) _ _ _ _ rfl (chart site host converts rank X).symm
      (constRaw site host converts rank X) (constant_kan (attached site) ((view site host converts).obj X) rank))

/-- The stationary original name preserves the chosen operations into its cotensor. -/
def constant (X : (S site host converts).Obj) : (S site host converts).Hom X (power site host converts rank X) :=
  ⟨constRecorded site host converts rank X, const_preserves site host converts rank X⟩

abbrev constant_reads (X : (S site host converts).Obj) := const_reads site host converts rank X

private abbrev mapArrow {X Y : (S site host converts).Obj} (arrow : (S site host converts).Hom X Y) :
    (S site host converts).Hom (power site host converts rank X) (power site host converts rank Y) :=
  ⟨(recordedPower site host converts rank).map arrow.val,
    @recorded_preserves K P scope site host (@converts) rank X Y arrow.val arrow.property⟩

/-- Cotensor acts on the chosen-Kan-preserving recorded category itself. -/
def cotensorFunctor : Functor (S site host converts) (S site host converts) where
  obj := power site host converts rank
  map := mapArrow site host converts rank
  map_id X := Subtype.ext ((recordedPower site host converts rank).map_id X)
  map_comp f g := Subtype.ext ((recordedPower site host converts rank).map_comp f.val g.val)

abbrev map_marked {X Y : (S site host converts).Obj} (arrow : (S site host converts).Hom X Y)
    (covered : marked site host converts arrow) :=
  @recorded_marked K P scope site host (@converts) rank X Y arrow.val covered

abbrev map_reads {X Y : (S site host converts).Obj} (arrow : (S site host converts).Hom X Y) :=
  @recorded_reads K P scope site host (@converts) rank X Y arrow.val

/-- The stationary name squares are strict on the original preserving arrows. -/
theorem constant_natural {X Y : (S site host converts).Obj} (arrow : (S site host converts).Hom X Y) :
    (S site host converts).thenDo arrow (constant site host converts rank Y) =
      (S site host converts).thenDo (constant site host converts rank X) ((cotensorFunctor site host converts rank).map arrow) :=
  Subtype.ext (@natural_of_casts (R site host converts) (geom site) (view site host converts) (strict site host converts)
    X Y (power site host converts rank X) (power site host converts rank Y) _ _
    (chart site host converts rank X) (chart site host converts rank Y) arrow.val
    (mapArrow site host converts rank arrow).val (constRecorded site host converts rank X)
    (constRecorded site host converts rank Y) (constRaw site host converts rank X) (constRaw site host converts rank Y)
    (SignatureNativeSmallAttachmentCotensor.mapArrow (attached site) rank ((view site host converts).map arrow.val))
    (const_reads site host converts rank X) (const_reads site host converts rank Y) (map_reads site host converts rank arrow)
    (SignatureNativeSmallAttachmentCotensor.constant_natural (attached site) rank ((view site host converts).map arrow.val)))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingCotensor
