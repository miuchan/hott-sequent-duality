import CubicalSignatureNativeCheckedTorusSelectedCotensor
import CubicalSignatureNativeCheckedTorusFifthRoofCriterion
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusCotensorMapComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth)
open SignatureNativeCheckedTorusRecordedGlobal (fifthGlobal)
open SignatureNativeCheckedTorusSelectedCotensor (native native_reads)
open SignatureNativeCheckedTorusFifthRoofCriterion (selectedLift)
open SignatureNativeSmallAttachmentCotensor (model)
open SignatureNativeSmallAttachmentModels (category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection.MarkedComma (castArrow)

universe u v w x y

noncomputable section

section Transport

variable {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (F : Functor S C)
  {A B : S.Obj} {Y : C.Obj} (reads : F.obj B = Y)

private def display (f : S.Hom A B) : C.Hom (F.obj A) Y :=
  castArrow rfl reads (F.map f)

private def lift (strict : StrictLift F) (f : C.Hom (F.obj A) Y) : S.Hom A B :=
  strict.lift (castArrow rfl reads.symm f)

private theorem display_lift (strict : StrictLift F) (f : C.Hom (F.obj A) Y) :
    display F reads (lift F reads strict f) = f := by
  cases reads
  exact strict.reads f

private theorem lift_display (strict : StrictLift F) (f : S.Hom A B) :
    lift F reads strict (display F reads f) = f := by
  cases reads
  exact strict.recovers f

private theorem display_post {T : S.Obj} {Z : C.Obj} (nextReads : F.obj T = Z)
    (f : S.Hom A B) (next : S.Hom B T) (nextDisplay : C.Hom Y Z)
    (readsNext : F.map next = castArrow reads.symm nextReads.symm nextDisplay) :
    display F nextReads (S.thenDo f next) = C.thenDo (display F reads f) nextDisplay := by
  cases reads
  cases nextReads
  exact (F.map_comp f next).trans (congrArg (C.thenDo (F.map f)) readsNext)

end Transport

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev S := @fifth K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev C := category (shape site)
private abbrev F := @fifthGlobal K P scope site host converts

variable (A B : (S site host converts).Obj) (rank : Nat)

private abbrev selectedTarget := @native K P scope site host converts rank B

private abbrev geometricTarget := model (shape site) ((F site host converts).obj B) rank

/-- A strict native map into the selected rank cotensor. -/
abbrev NativeCube := (S site host converts).Hom A (selectedTarget site host converts B rank)

/-- The strict geometric maps into the whole parameterized target display. -/
abbrev GeometricCube := (C site).Hom ((F site host converts).obj A)
  (geometricTarget site host converts B rank)

private abbrev rendered := @native_reads K P scope site host converts rank B
private abbrev full := @selectedLift K P scope site host converts

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.fifthGlobal

/-- The exact same map read in the literal geometric cotensor. -/
abbrev read :=
  @display (S site host converts) (C site) (F site host converts) A
    (selectedTarget site host converts B rank) (geometricTarget site host converts B rank) (rendered site host converts B rank)

/-- Lift every geometric map cube to the original strict model category. -/
abbrev select :=
  @lift (S site host converts) (C site) (F site host converts) A
    (selectedTarget site host converts B rank) (geometricTarget site host converts B rank)
    (rendered site host converts B rank) (full site host converts)

abbrev read_select :=
  @display_lift (S site host converts) (C site) (F site host converts) A
    (selectedTarget site host converts B rank) (geometricTarget site host converts B rank)
    (rendered site host converts B rank) (full site host converts)

abbrev select_read :=
  @lift_display (S site host converts) (C site) (F site host converts) A
    (selectedTarget site host converts B rank) (geometricTarget site host converts B rank)
    (rendered site host converts B rank) (full site host converts)

/-- Reading strict map cubes commutes with a target operator that has an exact
    geometric readback, including the cubical substitutions and evaluations. -/
abbrev read_post (other : Nat) :=
  @display_post (S site host converts) (C site) (F site host converts) A
    (selectedTarget site host converts B rank) (geometricTarget site host converts B rank)
    (rendered site host converts B rank)
    (selectedTarget site host converts B other) (geometricTarget site host converts B other)
    (rendered site host converts B other)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusCotensorMapComparison
