import CubicalSignatureNativeCheckedTorusRoofRetag
import CubicalSignatureNativeCheckedTorusSelectedSeedDescent
import CubicalSignatureNativeCheckedTorusNamedLeg

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusOutgoingLeg

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns retain introduce_retain)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth recorded presentation RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global nameAt fifthGlobal fifth_mark_agrees)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_family recovered_display preserves_kan)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name recover_selected)
open SignatureNativeTorusHornPreservation (native_preserves_horns)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

private abbrev attached := attachment site.input Globular.{u}
private abbrev Old := (installed site host converts).models
private abbrev D := @diagram K P scope site host converts

private theorem chosen_horns {A B : (Old site host converts).Obj} (f : (Old site host converts).Hom A B)
    (preserves : (familyArrow site host converts f).value.Preserves
      (display site host converts A).family.kan (display site host converts B).family.kan) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base (X := A) (Y := B) f) ((D site host converts).family (X := A) (Y := B) f).value :=
  native_preserves_horns site host converts f preserves

private theorem arity_view {A B : (Old site host converts).Obj} (f : (Old site host converts).Hom A B)
    (covers : ∀ d, Function.Surjective (@(site.input.change (familyArrow site host converts f).old).apply d)) :
    ∀ d, Function.Surjective (@((D site host converts).base (X := A) (Y := B) f).apply d) :=
  covers

private abbrev named (X : RecordedModel (D site host converts)) : Model (attached site) :=
  (@global K P scope site host converts).obj X

private abbrev decode (Y : Model (attached site)) : (Old site host converts).Obj := recovered site host converts Y

variable {X : RecordedModel (D site host converts)} {Y : Model (attached site)}
  (f : Arrow (named site host converts X) Y)

/-- Lift an arrow from a selected model to its actual original
    four-declaration source and the recovered target. -/
abbrev lift : (Old site host converts).Hom X.old (decode site host converts Y) :=
  MarkedComma.castArrow (A := Old site host converts) (@recover_selected K P scope site host converts X) rfl
    (@checkedArrow K P scope site host converts (named site host converts X) Y f)

private theorem cast_family {A A' B : (Old site host converts).Obj} (same : A = A')
    (f : (Old site host converts).Hom A B) :
    HEq (familyArrow site host converts (MarkedComma.castArrow (A := Old site host converts) same rfl f))
      (familyArrow site host converts f) := by cases same; rfl

set_option maxHeartbeats 800000 in
theorem display_heq :
    HEq (familyArrow site host converts (lift site host converts f)) f.display := by
  let source := named site host converts X
  let move := @checkedArrow K P scope site host converts source Y f
  let aligns : (decode site host converts source) = X.old := @recover_selected K P scope site host converts X
  have before : HEq (familyArrow site host converts (lift site host converts f)) (familyArrow site host converts move) :=
    cast_family site host converts aligns move
  have after : HEq (familyArrow site host converts move) f.display :=
    @recovered_family K P scope site host converts source Y f
  exact before.trans after

private theorem preserved_kan {A A' B B' : SignatureNativePrefixUniverseModels.Model site.input}
    (source : A = A') (target : B = B')
    {f : SignatureNativePrefixUniverseModels.Arrow A B} {g : SignatureNativePrefixUniverseModels.Arrow A' B'}
    (same : HEq f g) (preserves : g.value.Preserves A'.family.kan B'.family.kan) :
    f.value.Preserves A.family.kan B.family.kan := by
  cases source
  cases target
  cases eq_of_heq same
  intro d box allowed
  exact preserves box allowed

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

theorem preserves_horns (preserves : f.display.value.Preserves (named site host converts X).family.kan Y.family.kan) :
    PreservesHorns ((D site host converts).object X.old) ((D site host converts).object (decode site host converts Y))
      ((D site host converts).base (lift site host converts f)) ((D site host converts).family (lift site host converts f)).value :=
  chosen_horns site host converts (lift site host converts f)
    (preserved_kan site rfl (recovered_display site host converts Y) (display_heq site host converts f) preserves)

private abbrev target : Model (attached site) :=
  nameAt site host converts (decode site host converts Y) (original site host converts Y).map

private theorem arrow_target_retag {A B C : Model (attached site)} (same : B = C) (g : Arrow A B) :
    HEq (MarkedComma.castArrow (A := category (attached site)) rfl same g : Arrow A C).display g.display := by
  cases same
  rfl

private def retag : Arrow (named site host converts X) (target site host converts (Y := Y)) :=
  MarkedComma.castArrow (A := category (attached site)) rfl (recover_name site host converts Y).symm f

private theorem same_display :
    familyArrow site host converts (lift site host converts f) = (retag site host converts f).display :=
  eq_of_heq ((display_heq site host converts f).trans (arrow_target_retag site (recover_name site host converts Y).symm f).symm)

theorem name_reads :
    X.geometry.map.value.thenMap ((D site host converts).family (lift site host converts f)).value =
      (tensor (Map.identityMap Globular.{u}) ((D site host converts).base (lift site host converts f))).thenMap
        (original site host converts Y).map.value := by
  apply (SignatureNativeCheckedTorusNamedLeg.reads site host converts (lift site host converts f)
    X.geometry.map (original site host converts Y).map).mp
  let before := (named site host converts X).name.value
  let after := (target site host converts (Y := Y)).name.value
  let nativeArrow := familyArrow site host converts (lift site host converts f)
  let raw := (retag site host converts f).display
  have same : nativeArrow = raw := same_display site host converts f
  change before.thenMap nativeArrow.value.value = ((attached site).map nativeArrow.old).value.thenMap after
  exact (congrArg (fun arrow => before.thenMap arrow.value.value) same).trans
    ((retag site host converts f).reads.trans
      (congrArg (fun arrow => ((attached site).map arrow.old).value.thenMap after) same).symm)

private theorem surjective_arity {A A' B B' : SignatureNativePrefixUniverseModels.Model site.input}
    (source : A = A') (target : B = B')
    {f : SignatureNativePrefixUniverseModels.Arrow A B} {g : SignatureNativePrefixUniverseModels.Arrow A' B'}
    (same : HEq f g) (covers : ∀ d, Function.Surjective (@(site.input.change g.old).apply d)) :
    ∀ d, Function.Surjective (@(site.input.change f.old).apply d) := by
  cases source
  cases target
  cases eq_of_heq same
  exact covers

theorem arity_epic (covers : ∀ d, Function.Surjective (@(site.input.change f.old).apply d)) :
    ∀ d, Function.Surjective (@((D site host converts).base (lift site host converts f)).apply d) :=
  arity_view site host converts (lift site host converts f)
    (surjective_arity site rfl (recovered_display site host converts Y) (display_heq site host converts f) covers)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusOutgoingLeg
