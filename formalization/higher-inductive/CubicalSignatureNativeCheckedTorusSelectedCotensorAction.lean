import CubicalSignatureNativeCheckedTorusSelectedCotensor
import CubicalSignatureNativeCheckedTorusFifthRoofCriterion
import CubicalSignatureNativeSmallAttachmentCotensorAction
import CubicalSignatureNativeCheckedTorusRecordedPreserves

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorAction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth Marked recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal fifth_mark_agrees global mark_agrees)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads selected selected_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u v w x y

noncomputable section

section RetainedAction

variable {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (view : Functor S C) (strict : StrictLift view)
  (ambient : Functor C C) (objects : S.Obj → S.Obj)
  (reads : ∀ X, view.obj (objects X) = ambient.obj (view.obj X))

private def onArrow {X Y : S.Obj} (f : S.Hom X Y) : S.Hom (objects X) (objects Y) :=
  strict.lift (MarkedComma.castArrow (reads X).symm (reads Y).symm (ambient.map (view.map f)))

private theorem onArrow_reads {X Y : S.Obj} (f : S.Hom X Y) :
    view.map (onArrow view strict ambient objects reads f) =
      MarkedComma.castArrow (reads X).symm (reads Y).symm (ambient.map (view.map f)) :=
  strict.reads _

private theorem cast_id {X Y : C.Obj} (same : X = Y) :
    MarkedComma.castArrow (A := C) same same (C.id X) = C.id Y := by
  cases same
  rfl

private theorem cast_comp {X Y Z X' Y' Z' : C.Obj}
    (a : X = X') (b : Y = Y') (c : Z = Z') (f : C.Hom X Y) (g : C.Hom Y Z) :
    MarkedComma.castArrow (A := C) a c (C.thenDo f g) =
      C.thenDo (MarkedComma.castArrow a b f) (MarkedComma.castArrow b c g) := by
  cases a
  cases b
  cases c
  rfl

include strict in
private theorem reflect {X Y : S.Obj} {f g : S.Hom X Y} (same : view.map f = view.map g) : f = g :=
  (strict.recovers f).symm.trans ((congrArg strict.lift same).trans (strict.recovers g))

private def retained : Functor S S where
  obj := objects
  map := onArrow view strict ambient objects reads
  map_id X := by
    apply reflect view strict
    rw [onArrow_reads, view.map_id, ambient.map_id, view.map_id]
    exact cast_id (reads X).symm
  map_comp {X Y Z} f g := by
    apply reflect view strict
    rw [view.map_comp, onArrow_reads, view.map_comp, ambient.map_comp, onArrow_reads, onArrow_reads]
    exact cast_comp (reads X).symm (reads Y).symm (reads Z).symm (ambient.map (view.map f)) (ambient.map (view.map g))

private theorem onMap_reads {X Y : S.Obj} (f : S.Hom X Y) :
    view.map ((retained view strict ambient objects reads).map f) =
      MarkedComma.castArrow (reads X).symm (reads Y).symm (ambient.map (view.map f)) :=
  onArrow_reads view strict ambient objects reads f

private theorem cast_marked (marks : ∀ {A B}, C.Hom A B → Prop) {A B X Y : C.Obj}
    (source : A = X) (target : B = Y) {f : C.Hom A B} (marked : marks f) :
    marks (MarkedComma.castArrow source target f) := by
  cases source
  cases target
  exact marked

private theorem retained_marked (marks : ∀ {A B}, C.Hom A B → Prop) (weak : ∀ {A B}, S.Hom A B → Prop)
    (agrees : ∀ {A B} (f : S.Hom A B), marks (view.map f) ↔ weak f)
    (preserves : ∀ {A B} (f : C.Hom A B), marks f → marks (ambient.map f))
    {X Y : S.Obj} (f : S.Hom X Y) (marked : weak f) :
    weak ((retained view strict ambient objects reads).map f) := by
  apply (agrees _).mp
  rw [onMap_reads]
  exact cast_marked marks _ _ (preserves _ ((agrees f).mpr marked))

end RetainedAction

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (rank : Nat)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev shape := attachment site.input Globular.{u}
private abbrev S := fifth site host converts
private abbrev C := category (shape site)
private abbrev view := @fifthGlobal K P scope site host (@converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthRoofCriterion.selectedLift K P scope site host (@converts)
private abbrev geom := SignatureNativeSmallAttachmentCotensor.cotensorFunctor (shape site) rank

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

/-- The actual original five-declaration cotensor is a strict functor on
    all native arrows, including those with changing earlier models. -/
abbrev cotensorFunctor :=
  @retained (S site host converts) (C site) (view site host converts) (strict site host converts)
    (geom site rank) (@native K P scope site host (@converts) rank) (@native_reads K P scope site host (@converts) rank)

abbrev map_reads :=
  @onMap_reads (S site host converts) (C site) (view site host converts) (strict site host converts)
    (geom site rank) (@native K P scope site host (@converts) rank) (@native_reads K P scope site host (@converts) rank)

/-- The original inherited mark is preserved, with its matching lifts
    transported through the actual cotensor/reindex chart. -/
abbrev map_marked :=
  @retained_marked (S site host converts) (C site) (view site host converts) (strict site host converts)
    (geom site rank) (@native K P scope site host (@converts) rank) (@native_reads K P scope site host (@converts) rank)
    (@SignatureNativeSmallAttachmentModels.Marked K P site.input (shape site))
    (@Marked K P scope site host (@converts)) (@fifth_mark_agrees K P scope site host (@converts))
    (fun {_ _} arrow marked => SignatureNativeSmallAttachmentCotensor.mapArrow_marked (shape site) rank arrow marked)

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global

private abbrev Recorded := recorded site host converts
private abbrev recordedView := @global K P scope site host (@converts)
private abbrev recordedStrict := @SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts)
private abbrev chosen (rank : Nat) (X : (Recorded site host converts).Obj) :=
  @selected K P scope site host (@converts) X rank
private abbrev chosen_reads (rank : Nat) (X : (Recorded site host converts).Obj) :=
  @selected_reads K P scope site host (@converts) X rank

/-- The same cotensor viewed in the chart of full recorded names. -/
abbrev recordedFunctor :=
  @retained (Recorded site host converts) (C site) (recordedView site host converts) (recordedStrict site host converts)
    (geom site rank) (chosen site host converts rank) (chosen_reads site host converts rank)

abbrev recorded_reads :=
  @onMap_reads (Recorded site host converts) (C site) (recordedView site host converts) (recordedStrict site host converts)
    (geom site rank) (chosen site host converts rank) (chosen_reads site host converts rank)

abbrev recorded_marked :=
  @retained_marked (Recorded site host converts) (C site) (recordedView site host converts) (recordedStrict site host converts)
    (geom site rank) (chosen site host converts rank) (chosen_reads site host converts rank)
    (@SignatureNativeSmallAttachmentModels.Marked K P site.input (shape site))
    (@RecordedMarked K P scope site host (@converts)) (@mark_agrees K P scope site host (@converts))
    (fun {_ _} arrow marked => SignatureNativeSmallAttachmentCotensor.mapArrow_marked (shape site) rank arrow marked)

private def chosenKan {X Y : Model (shape site)} (arrow : Arrow X Y) : Prop :=
  arrow.display.value.Preserves X.family.kan Y.family.kan

/-- Preserve the actual chosen operations in the full recorded chart. -/
abbrev recorded_preserves :=
  @retained_marked (Recorded site host converts) (C site) (recordedView site host converts) (recordedStrict site host converts)
    (geom site rank) (chosen site host converts rank) (chosen_reads site host converts rank)
    (@chosenKan K P scope site) (@SignatureNativeCheckedTorusRecordedPreserves.Preserves K P scope site host (@converts))
    (fun {_ _} _ => Iff.rfl)
    (fun {_ _} arrow keeps => SignatureNativeSmallAttachmentCotensor.mapArrow_preserves (shape site) rank arrow keeps)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorAction
