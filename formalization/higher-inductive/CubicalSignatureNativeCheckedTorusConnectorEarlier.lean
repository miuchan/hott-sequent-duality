import CubicalSignatureNativeCheckedTorusConnectorSetup
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorTriangles

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof fixed_left fixed_right)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion commonUpper)
open SignatureNativeSmallAttachmentConnectorCharts (firstLeg nextLeg)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativePrefixUniverseModels (Arrow.thenMap)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_family recover_selected)
open SignatureNativeCheckedTorusConnectorSetup (leftArrow rightArrow)
open SignatureNativeCheckedTorusChartRetag (prefix_arrow_eq)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u

noncomputable section

section Retag

private theorem compose_retag {C : PrincipalMatching.SortCategory}
    {W A A' Z Z' : C.Obj} (middle : A = A') (target : Z = Z')
    (first : C.Hom W A) (next : C.Hom A Z) :
    MarkedComma.castArrow (A := C) rfl target (C.thenDo first next) =
      C.thenDo (MarkedComma.castArrow (A := C) rfl middle first) (MarkedComma.castArrow (A := C) middle target next) := by
  cases middle
  cases target
  rfl

private theorem target_retag {C : PrincipalMatching.SortCategory} {W A B : C.Obj}
    (same : A = B) (f : C.Hom W A) :
    MarkedComma.castArrow (A := C) rfl same f = cast (congrArg (C.Hom W) same) f := by
  cases same
  rfl

private theorem retag_in_two {C : PrincipalMatching.SortCategory} {W W' A A' : C.Obj}
    (source : W = W') (target : A = A') (f : C.Hom W A) :
    MarkedComma.castArrow (A := C) source target f =
      MarkedComma.castArrow (A := C) source rfl (MarkedComma.castArrow (A := C) rfl target f) := by
  cases source
  cases target
  rfl

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev render := @global K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (shape site) := (render site host converts).obj X
private abbrev native := (@installed K P scope site host (@converts)).models

private def prefixDisplay (X : (native site host converts).Obj) : SignatureNativePrefixUniverseModels.Model site.input :=
  display site host converts X

private def prefixMap {W Z : (native site host converts).Obj} (f : (native site host converts).Hom W Z) :
    SignatureNativePrefixUniverseModels.Arrow (prefixDisplay site host converts W)
      (prefixDisplay site host converts Z) :=
  familyArrow site host converts f

private theorem prefix_reflect {W Z : (native site host converts).Obj} {first next : (native site host converts).Hom W Z}
    (same : prefixMap site host converts first = prefixMap site host converts next) : first = next :=
  prefix_arrow_eq site host converts same

private theorem selected_leg {A B : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) A B) :
    HEq (prefixMap site host converts f.old) ((render site host converts).map f).display :=
  HEq.rfl

private abbrev recoverFunctor := @forgetPrefix K P scope site host (@converts) Globular.{u} globularWedge

private def rawLeg {W : Model (shape site)} {A : RecordedModel (D site host converts)} (f : Arrow W (named site host converts A)) :
    (native site host converts).Hom (recovered site host converts W) A.old :=
  @nativeLeg K P scope site host (@converts) W A f

private theorem checked_reads {W A : Model (shape site)} (f : Arrow W A) :
    @checkedArrow K P scope site host (@converts) W A f = (recoverFunctor site host converts).map f :=
  rfl

private theorem rawLeg_checked {W : Model (shape site)} {A : RecordedModel (D site host converts)}
    (f : Arrow W (named site host converts A)) :
    rawLeg site host converts f =
      MarkedComma.castArrow (A := native site host converts) rfl (@recover_selected K P scope site host (@converts) A)
        (@checkedArrow K P scope site host (@converts) W (named site host converts A) f) :=
  (target_retag (@recover_selected K P scope site host (@converts) A)
    (@checkedArrow K P scope site host (@converts) W (named site host converts A) f)).symm

private theorem rawLeg_reads {W : Model (shape site)} {A : RecordedModel (D site host converts)}
    (f : Arrow W (named site host converts A)) :
    rawLeg site host converts f =
      MarkedComma.castArrow (A := native site host converts) rfl (@recover_selected K P scope site host (@converts) A)
        ((recoverFunctor site host converts).map f) :=
  (rawLeg_checked site host converts f).trans
    (congrArg (MarkedComma.castArrow (A := native site host converts) rfl (@recover_selected K P scope site host (@converts) A))
      (checked_reads site host converts f))

private theorem source_retag_reads {W W' A : (native site host converts).Obj} (same : W = W')
    (f : (native site host converts).Hom W A) :
    HEq (prefixMap site host converts (MarkedComma.castArrow (A := native site host converts) same rfl f))
      (prefixMap site host converts f) := by
  cases same
  rfl

private theorem rawLeg_display {W : Model (shape site)} {A : RecordedModel (D site host converts)} (f : Arrow W (named site host converts A)) :
    HEq (prefixMap site host converts (rawLeg site host converts f)) f.display :=
  @nativeLeg_family K P scope site host (@converts) W A f

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

section Earlier

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
attribute [local irreducible] prefixDisplay prefixMap rawLeg

variable {W : Model (shape site)} {A B Z : RecordedModel (D site host converts)}
  (first : Arrow W (named site host converts A)) (next : Arrow W (named site host converts B))
  (firstRecorded : RecordedArrow (D site host converts) A Z) (nextRecorded : RecordedArrow (D site host converts) B Z)
  (same : first.thenDo ((render site host converts).map firstRecorded) =
    next.thenDo ((render site host converts).map nextRecorded))

private theorem recovered_recorded_leg {U V : RecordedModel (D site host converts)}
    (arrow : RecordedArrow (D site host converts) U V) :
    MarkedComma.castArrow (A := native site host converts)
      (@recover_selected K P scope site host (@converts) U) (@recover_selected K P scope site host (@converts) V)
        ((recoverFunctor site host converts).map ((render site host converts).map arrow)) = arrow.old := by
  let geometric := (render site host converts).map arrow
  let sameU := @recover_selected K P scope site host (@converts) U
  let sameV := @recover_selected K P scope site host (@converts) V
  let recover := recoverFunctor site host converts
  let apart := (retag_in_two sameU sameV (recover.map geometric)).trans
    (congrArg (MarkedComma.castArrow (A := native site host converts) sameU rfl) (rawLeg_reads site host converts geometric).symm)
  apply prefix_reflect site host converts
  exact eq_of_heq ((heq_of_eq (congrArg (prefixMap site host converts) apart)).trans
    ((source_retag_reads site host converts sameU (rawLeg site host converts geometric)).trans
      ((rawLeg_display site host converts geometric).trans (selected_leg site host converts arrow).symm)))

private theorem native_comp {U V : RecordedModel (D site host converts)}
    (before : Arrow W (named site host converts U)) (after : RecordedArrow (D site host converts) U V) :
    rawLeg site host converts (before.thenDo ((render site host converts).map after)) =
      (native site host converts).thenDo (rawLeg site host converts before) after.old := by
  let geometric := (render site host converts).map after
  let sameU := @recover_selected K P scope site host (@converts) U
  let sameV := @recover_selected K P scope site host (@converts) V
  let recover := recoverFunctor site host converts
  exact (rawLeg_reads site host converts (before.thenDo geometric)).trans
    ((congrArg (MarkedComma.castArrow (A := native site host converts) rfl sameV) (recover.map_comp before geometric)).trans
      ((compose_retag sameU sameV (recover.map before) (recover.map geometric)).trans
        ((congrArg (fun a => (native site host converts).thenDo a
            (MarkedComma.castArrow (A := native site host converts) sameU sameV (recover.map geometric)))
          (rawLeg_reads site host converts before).symm).trans
            (congrArg ((native site host converts).thenDo (rawLeg site host converts before))
              (recovered_recorded_leg site host converts after)))))

include same in
/-- Reflect a composite triangle through the strict functor for the
    original prefix, including the exact selected chart at each target. -/
theorem earlier_comp :
    (native site host converts).thenDo (rawLeg site host converts first) firstRecorded.old =
      (native site host converts).thenDo (rawLeg site host converts next) nextRecorded.old :=
  (native_comp site host converts first firstRecorded).symm.trans
    ((congrArg (rawLeg site host converts (A := Z)) same).trans (native_comp site host converts next nextRecorded))

end Earlier


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusConnectorTriangles
