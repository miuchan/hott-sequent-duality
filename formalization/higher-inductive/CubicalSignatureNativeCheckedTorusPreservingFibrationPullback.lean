import CubicalSignatureNativeCheckedTorusPreservingHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingFibrationPullback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves preserves_id preserves_comp)
open SignatureNativeCheckedTorusPreservingCategory (preserving)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeCheckedTorusSelectedName (selected selected_reads)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v w x y

noncomputable section

/-- Relabel the geometric source of the unchanged descended leg,
    transporting data as well as propositions. -/
private def leftData {S : SortCategory.{v,w}} {C : SortCategory.{x,y}}
    (present : Functor S C) (strict : StrictLift present)
    {X Y Z : S.Obj} (a : S.Hom X Z) (b : S.Hom Y Z)
    (cone : Pullback (present.map a) (present.map b)) {apex : S.Obj} (reads : cone.apex = present.obj apex)
    (data : ∀ {A B : C.Obj}, C.Hom A B → Type u) (holds : data cone.left) :
    data (present.map (SignatureNativePullbackDescent.pullback present strict a b cone reads).left) := by
  rw [SignatureNativePullbackDescent.left_reads]
  change data (MarkedComma.castArrow reads rfl cone.left)
  generalize (present.obj apex) = target at reads ⊢
  cases reads
  exact holds

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

private abbrev view := @global K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}

/-- A genuine fibration test for the displayed attachment, allowing
    noncontractible matching fibres. -/
structure Fibration {A B : (preserving site host converts).Obj}
    (f : (preserving site host converts).Hom A B) where
  earlier : P.Fibration ((view site host converts).map f.val).old
  matching : Kan Cofibrations.original (matchingMap ((view site host converts).map f.val).display)

variable {A B C : (preserving site host converts).Obj}
  (f : (preserving site host converts).Hom A C) (g : (preserving site host converts).Hom B C)
  (fib : Fibration site host converts g)

private abbrev first := (view site host converts).map f.val
private abbrev next := (view site host converts).map g.val
private abbrev old := P.pullback (first site host converts f).old (next site host converts g).old fib.earlier

/-- The geometric fibration pullback uses the literal pair of displays
    with componentwise chosen operations. -/
abbrev geometric := @SignatureNativeAttachmentComponentwisePullback.pullback K P site.input (attached site)
  ((view site host converts).obj A) ((view site host converts).obj B) ((view site host converts).obj C)
  (first site host converts f) (next site host converts g) (old site host converts f g fib).1.cone fib.matching
  f.property g.property

private abbrev leftKeeps := @SignatureNativeAttachmentComponentwisePullback.left_keeps K P site.input (attached site)
  ((view site host converts).obj A) ((view site host converts).obj B) ((view site host converts).obj C)
  (first site host converts f) (next site host converts g) (old site host converts f g fib).1.cone fib.matching
  f.property g.property

private abbrev rightKeeps := @SignatureNativeAttachmentComponentwisePullback.right_keeps K P site.input (attached site)
  ((view site host converts).obj A) ((view site host converts).obj B) ((view site host converts).obj C)
  (first site host converts f) (next site host converts g) (old site host converts f g fib).1.cone fib.matching
  f.property g.property

private theorem joint {d : Nat} {x y : (geometric site host converts f g fib).apex.total.At d}
    (base : (geometric site host converts f g fib).apex.project.apply x =
      (geometric site host converts f g fib).apex.project.apply y)
    (atLeft : (geometric site host converts f g fib).left.value.apply x =
      (geometric site host converts f g fib).left.value.apply y)
    (atRight : (geometric site host converts f g fib).right.value.apply x =
      (geometric site host converts f g fib).right.value.apply y) : x = y :=
  SignatureNativePrefixUniversePullbacks.ext_at (first site host converts f).display (next site host converts g).display
    (old site host converts f g fib).1.cone fib.matching base atLeft atRight

private abbrev checks := @SignatureNativeCheckedTorusSelectedPullbackReflection.checks K P scope site host (@converts)
  (geometric site host converts f g fib).apex A B (geometric site host converts f g fib).left
  (geometric site host converts f g fib).right (leftKeeps site host converts f g fib)
  (rightKeeps site host converts f g fib) (@joint K P scope site host (@converts) A B C f g fib)

private abbrev named := selected site host converts (geometric site host converts f g fib).apex
  (checks site host converts f g fib)

/-- The chosen pullback apex renders the actual componentwise geometric
    pullback with the same whole name. -/
abbrev apex_reads := selected_reads site host converts (geometric site host converts f g fib).apex
  (checks site host converts f g fib)

private abbrev out := @recordedLift K P scope site host (@converts)
private abbrev read := (apex_reads site host converts f g fib).symm

/-- In the unrestricted strict category the same cone accepts all of
    its strict cone maps. The original cospan is preserving. -/
def recordedPullback : Pullback f.val g.val := @SignatureNativePullbackDescent.pullback
  (recorded site host converts) (category (attached site)) (view site host converts) (out site host converts)
  A B C f.val g.val (geometric site host converts f g fib) (named site host converts f g fib)
  (read site host converts f g fib)

private def keepsDisplay {S T : Model (attached site)} (f : Arrow S T) : Prop :=
  f.display.value.Preserves S.family.kan T.family.kan

private abbrev keptLeft := @SignatureNativePullbackDescent.left_property
  (recorded site host converts) (category (attached site)) (view site host converts) (out site host converts)
  A B C f.val g.val (geometric site host converts f g fib) (named site host converts f g fib)
  (read site host converts f g fib) (@keepsDisplay K P scope site) (leftKeeps site host converts f g fib)

private abbrev keptRight := @SignatureNativePullbackDescent.right_property
  (recorded site host converts) (category (attached site)) (view site host converts) (out site host converts)
  A B C f.val g.val (geometric site host converts f g fib) (named site host converts f g fib)
  (read site host converts f g fib) (@keepsDisplay K P scope site) (rightKeeps site host converts f g fib)

private theorem keptLift {T : (preserving site host converts).Obj}
    (p : (recorded site host converts).Hom T A) (q : (recorded site host converts).Hom T B)
    (same : (recorded site host converts).thenDo p f.val = (recorded site host converts).thenDo q g.val)
    (firstKeeps : Preserves site host converts p) (nextKeeps : Preserves site host converts q) :
    Preserves site host converts ((recordedPullback site host converts f g fib).lift p q same) := by
  have mapped : ((view site host converts).map p).thenDo (first site host converts f) =
      ((view site host converts).map q).thenDo (next site host converts g) :=
    ((view site host converts).map_comp p f.val).symm.trans
      ((congrArg (view site host converts).map same).trans ((view site host converts).map_comp q g.val))
  apply @SignatureNativePullbackDescent.lift_property (recorded site host converts) (category (attached site))
    (view site host converts) (out site host converts) A B C f.val g.val (geometric site host converts f g fib)
    (named site host converts f g fib) (read site host converts f g fib) (@keepsDisplay K P scope site) T p q same
  exact @SignatureNativeAttachmentComponentwisePullback.lift_keeps K P site.input (attached site)
    ((view site host converts).obj A) ((view site host converts).obj B) ((view site host converts).obj C)
    (first site host converts f) (next site host converts g) (old site host converts f g fib).1.cone fib.matching
    f.property g.property ((view site host converts).obj T)
    ((view site host converts).map p) ((view site host converts).map q) mapped firstKeeps nextKeeps

/-- Pullback along any preserving displayed fibration exists in the
    chosen-Kan preserving category and forgets to the strict recorded cone. -/
def pullback : Pullback f g := @SignatureNativePullbackDescent.restrictPullback (recorded site host converts)
  (@Preserves K P scope site host (@converts)) (@preserves_id K P scope site host (@converts))
  (@preserves_comp K P scope site host (@converts)) A B C f g (recordedPullback site host converts f g fib)
  (keptLeft site host converts f g fib) (keptRight site host converts f g fib)
  (fun {T} p q same => @keptLift K P scope site host (@converts) A B C f g fib T p q same)

private def geometricFibration {E F : Model (attached site)} (a : Arrow E F) : Type (u+1) :=
  P.Fibration a.old × Kan Cofibrations.original (matchingMap a.display)

abbrev geometricMatching := @SignatureNativePrefixUniversePullbacks.leftKan
  _ _ _ _ site.input ((view site host converts).obj A).display ((view site host converts).obj B).display
  ((view site host converts).obj C).display (first site host converts f).display (next site host converts g).display
  (old site host converts f g fib).1.cone fib.matching

/-- The left leg retains the genuine base-changed earlier operation and
    the literal base-changed relative matching Kan operation. -/
private def atRecordedLeft : geometricFibration site ((view site host converts).map
    (recordedPullback site host converts f g fib).left) := @leftData (recorded site host converts) (category (attached site))
    (view site host converts) (out site host converts) A B C f.val g.val (geometric site host converts f g fib)
    (named site host converts f g fib) (read site host converts f g fib) (@geometricFibration K P scope site)
    ⟨(old site host converts f g fib).2, geometricMatching site host converts f g fib⟩

private theorem left_arrow : (pullback site host converts f g fib).left.val =
    (recordedPullback site host converts f g fib).left := rfl

/-- The derived operations are attached to the actual restricted left leg. -/
def leftFibration : Fibration site host converts (pullback site host converts f g fib).left := by
  refine ⟨?_, ?_⟩
  · rw [left_arrow]
    exact (atRecordedLeft site host converts f g fib).1
  · rw [left_arrow]
    exact (atRecordedLeft site host converts f g fib).2

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingFibrationPullback
