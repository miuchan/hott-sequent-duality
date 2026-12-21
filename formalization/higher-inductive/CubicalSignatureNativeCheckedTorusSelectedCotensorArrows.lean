import CubicalSignatureNativeCheckedTorusSelectedCotensor
import CubicalSignatureNativeCheckedTorusFifthRoofCriterion
import CubicalSignatureNativeSmallAttachmentCotensorMaps

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorArrows

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentCotensor (model)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u v w x y

noncomputable section

section StrictTransport

variable {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (view : Functor S C) (strict : StrictLift view)

private def liftArrow {X Y : S.Obj} {A B : C.Obj} (source : A = view.obj X) (target : B = view.obj Y)
    (arrow : C.Hom A B) : S.Hom X Y :=
  strict.lift (MarkedComma.castArrow source target arrow)

private theorem arrow_reads {X Y : S.Obj} {A B : C.Obj} (source : A = view.obj X) (target : B = view.obj Y)
    (arrow : C.Hom A B) :
    view.map (liftArrow view strict source target arrow) = MarkedComma.castArrow source target arrow :=
  strict.reads _

include strict in
private theorem reflect {X Y : S.Obj} {first next : S.Hom X Y} (same : view.map first = view.map next) :
    first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift same).trans (strict.recovers next))

private theorem lift_id {X : S.Obj} {A : C.Obj} (source : A = view.obj X) :
    liftArrow view strict source source (C.id A) = S.id X := by
  subst A
  apply reflect view strict
  exact (arrow_reads view strict rfl rfl (C.id (view.obj X))).trans (view.map_id X).symm

private theorem lift_comp {X Y Z : S.Obj} {A B D : C.Obj}
    (source : A = view.obj X) (middle : B = view.obj Y) (target : D = view.obj Z)
    (first : C.Hom A B) (next : C.Hom B D) :
    S.thenDo (liftArrow view strict source middle first) (liftArrow view strict middle target next) =
      liftArrow view strict source target (C.thenDo first next) := by
  subst A
  subst B
  subst D
  apply reflect view strict
  simp only [view.map_comp, arrow_reads, MarkedComma.castArrow_refl]

end StrictTransport

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev attachmentShape := attachment site.input Globular.{u}
private abbrev S := fifth site host converts
private abbrev C := category (attachmentShape site)
private abbrev view := @fifthGlobal K P scope site host (@converts)
private abbrev strict := @SignatureNativeCheckedTorusFifthRoofCriterion.selectedLift K P scope site host (@converts)

variable (Y : (S site host converts).Obj)

private abbrev N (rank : Nat) := @native K P scope site host (@converts) rank Y
private abbrev fixed := (view site host converts).obj Y
private abbrev G (rank : Nat) := model (attachmentShape site) (fixed site host converts Y) rank
private abbrev renders (rank : Nat) := @native_reads K P scope site host (@converts) rank Y

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

private abbrev chooseMap {X Z : (S site host converts).Obj} {A B : (C site).Obj}
    (source : A = (view site host converts).obj X) (target : B = (view site host converts).obj Z) :=
  @liftArrow (S site host converts) (C site) (view site host converts) (strict site host converts) X Z A B source target

private abbrev renderedMap {X Z : (S site host converts).Obj} {A B : (C site).Obj}
    (source : A = (view site host converts).obj X) (target : B = (view site host converts).obj Z) :=
  @arrow_reads (S site host converts) (C site) (view site host converts) (strict site host converts) X Z A B source target

private abbrev castMap {rank degree : Nat} :=
  @chooseMap K P scope site host (@converts) (N site host converts Y rank) (N site host converts Y degree)
    (G site host converts Y rank) (G site host converts Y degree)
    (renders site host converts Y rank).symm (renders site host converts Y degree).symm

/-- Parameter substitutions act by original strict five-declaration arrows. -/
abbrev restrict {rank degree : Nat} (sub : CubeSub rank degree) :=
  castMap site host converts Y (@SignatureNativeSmallAttachmentCotensor.restrict K P site.input (attachmentShape site) (fixed site host converts Y) rank degree sub)

abbrev restrict_reads {rank degree : Nat} (sub : CubeSub rank degree) :=
  @renderedMap K P scope site host (@converts) (N site host converts Y rank) (N site host converts Y degree)
    (G site host converts Y rank) (G site host converts Y degree)
    (renders site host converts Y rank).symm (renders site host converts Y degree).symm
    (@SignatureNativeSmallAttachmentCotensor.restrict K P site.input (attachmentShape site) (fixed site host converts Y) rank degree sub)

/-- Evaluate any specified cube vertex in the original native category. -/
abbrev evaluate {rank : Nat} (vertex : CubeSub rank 0) :=
  @chooseMap K P scope site host (@converts) (N site host converts Y rank) Y
    (G site host converts Y rank) (fixed site host converts Y)
    (renders site host converts Y rank).symm rfl
    (@SignatureNativeSmallAttachmentCotensor.evaluate K P site.input (attachmentShape site) (fixed site host converts Y) rank vertex)

abbrev evaluate_reads {rank : Nat} (vertex : CubeSub rank 0) :=
  @renderedMap K P scope site host (@converts) (N site host converts Y rank) Y
    (G site host converts Y rank) (fixed site host converts Y)
    (renders site host converts Y rank).symm rfl
    (@SignatureNativeSmallAttachmentCotensor.evaluate K P site.input (attachmentShape site) (fixed site host converts Y) rank vertex)

/-- Take the whole native model constantly in each cotensor coordinate. -/
abbrev constant (rank : Nat) :=
  @chooseMap K P scope site host (@converts) Y (N site host converts Y rank)
    (fixed site host converts Y) (G site host converts Y rank)
    rfl (renders site host converts Y rank).symm
    (SignatureNativeSmallAttachmentCotensor.constant (attachmentShape site) (fixed site host converts Y) rank)

abbrev constant_reads (rank : Nat) :=
  @renderedMap K P scope site host (@converts) Y (N site host converts Y rank)
    (fixed site host converts Y) (G site host converts Y rank)
    rfl (renders site host converts Y rank).symm
    (SignatureNativeSmallAttachmentCotensor.constant (attachmentShape site) (fixed site host converts Y) rank)


private abbrev changeRank {rank degree : Nat} (sub : CubeSub rank degree) :=
  @SignatureNativeSmallAttachmentCotensor.restrict K P site.input (attachmentShape site) (fixed site host converts Y) rank degree sub

theorem restrict_id (rank : Nat) :
    restrict site host converts Y (CubeSub.identity : CubeSub rank rank) =
      (S site host converts).id (N site host converts Y rank) :=
  (congrArg (castMap site host converts Y) (@SignatureNativeSmallAttachmentCotensor.restrict_id K P site.input (attachmentShape site)
    (fixed site host converts Y) rank)).trans
      (@lift_id (S site host converts) (C site) (view site host converts) (strict site host converts)
        (N site host converts Y rank) (G site host converts Y rank) (renders site host converts Y rank).symm)

private abbrev successive {rank middle degree : Nat} :=
  @lift_comp (S site host converts) (C site) (view site host converts) (strict site host converts)
    (N site host converts Y rank) (N site host converts Y middle) (N site host converts Y degree)
    (G site host converts Y rank) (G site host converts Y middle) (G site host converts Y degree)
    (renders site host converts Y rank).symm (renders site host converts Y middle).symm
    (renders site host converts Y degree).symm

theorem restrict_comp {rank middle degree : Nat} (first : CubeSub rank middle) (next : CubeSub middle degree) :
    (S site host converts).thenDo (restrict site host converts Y first) (restrict site host converts Y next) =
      restrict site host converts Y (first.thenDo next) :=
  ((@successive K P scope site host (@converts) Y rank middle degree)
    (changeRank site host converts Y first) (changeRank site host converts Y next)).trans
    (congrArg (castMap site host converts Y) (@SignatureNativeSmallAttachmentCotensor.restrict_comp K P site.input (attachmentShape site)
      (fixed site host converts Y) rank middle degree first next))

theorem restrict_congruent {rank degree : Nat} {first next : CubeSub rank degree} (same : CubeEquivalent first next) :
    restrict site host converts Y first = restrict site host converts Y next :=
  congrArg (castMap site host converts Y) (@SignatureNativeSmallAttachmentCotensor.restrict_congruent K P site.input (attachmentShape site)
    (fixed site host converts Y) rank degree first next same)

theorem constant_evaluate {rank : Nat} (vertex : CubeSub rank 0) :
    (S site host converts).thenDo (constant site host converts Y rank) (evaluate site host converts Y vertex) =
      (S site host converts).id Y :=
  let source := fixed site host converts Y
  let back := (renders site host converts Y rank).symm
  let compare := @lift_comp (S site host converts) (C site) (view site host converts) (strict site host converts)
    Y (N site host converts Y rank) Y source (G site host converts Y rank) source rfl back rfl
  (compare (SignatureNativeSmallAttachmentCotensor.constant (attachmentShape site) source rank)
    (@SignatureNativeSmallAttachmentCotensor.evaluate K P site.input (attachmentShape site) source rank vertex)).trans
    ((congrArg (@chooseMap K P scope site host (@converts) Y Y source source rfl rfl)
      (@SignatureNativeSmallAttachmentCotensor.constant_evaluate K P site.input (attachmentShape site) source rank vertex)).trans
      (@lift_id (S site host converts) (C site) (view site host converts) (strict site host converts) Y source rfl))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedCotensorArrows
