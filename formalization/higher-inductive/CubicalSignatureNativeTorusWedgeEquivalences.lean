import CubicalSignatureNativeTorusCommonInitialModel
import CubicalSignatureNativeRawTorusInitiality
import CubicalSignatureNativeSmallAttachmentNamedFree

namespace NatCubical.Glue.Sections.SignatureNativeTorusWedgeEquivalences

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentProducts (attachment restrict)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeRawTorusProduct (Wedge Torus wedge boundaryInclusion)
open SignatureNativeTorusHornAttachment (namedWedge)
open SignatureNativeTorusCommonAttachments (faceMap attachSmall)
open SignatureNativeTorusRecordedModels (Globular raw raw_wedge collapseFinish rotateStart)
open SignatureNativeTorusCommonInitialModel (Common original geometric globular fromCollapse fromRotate
  originalLifts globularLifts commonSmall)
open SignatureNativePrefixCellAttachment (seed glue)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)
open RoofLocalization (Inverse)

universe u

noncomputable section

private abbrev filledGlobular := seed boundaryInclusion (faceMap SignatureNativeTorusCommonAttachments.globular.{u})
private abbrev filledAdjacent := seed boundaryInclusion (faceMap SignatureNativeTorusCommonAttachments.adjacent.{u})

def globularWedge : Map Wedge.{u} Globular.{u} := namedWedge.thenMap filledGlobular

def commonWedge : Map Wedge.{u} Common.{u} := namedWedge.thenMap
  (filledAdjacent.thenMap (rotateStart.thenMap fromRotate))

theorem original_wedge : wedge.thenMap original.{u} = commonWedge := by
  calc
    _ = (wedge.thenMap raw).thenMap geometric := rfl
    _ = (namedWedge.thenMap (seed boundaryInclusion
        (faceMap SignatureNativeTorusCommonAttachments.geometric))).thenMap geometric :=
      congrArg (fun m => m.thenMap geometric) raw_wedge
    _ = (namedWedge.thenMap filledAdjacent).thenMap (collapseFinish.thenMap fromCollapse) := rfl
    _ = _ := congrArg (namedWedge.thenMap filledAdjacent).thenMap (glue rotateStart collapseFinish)

theorem globular_wedge : globularWedge.thenMap globular.{u} = commonWedge := rfl

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (chosen : Model (attachment arity Wedge.{u}))

abbrev under {Cell : Context.{u}} (observes : Map Wedge.{u} Cell) :=
  MarkedComma.localized (restrict arity observes) chosen (Marked (attachment arity Cell))

private theorem compObservation {Cell Next : Context.{u}} (observes : Map Wedge.{u} Cell) (change : Map Cell Next) :
    (restrict arity change).comp (restrict arity observes) = restrict arity (observes.thenMap change) := rfl

/-- Both localizations retain the entire arrow from the same chosen
    wedge model, including its original named point and loops. -/
def originalEquivalence : LocalizedEquivalence.Data (under arity chosen wedge) (under arity chosen commonWedge) := by
  have observed := (compObservation arity wedge original).trans (congrArg (restrict arity) original_wedge)
  have localized := congrArg (fun view => MarkedComma.localized view chosen (Marked (attachment arity Common))) observed
  change LocalizedEquivalence.Data (under arity chosen wedge)
    (MarkedComma.localized (restrict arity commonWedge) chosen (Marked (attachment arity Common)))
  rw [← localized]
  exact SignatureNativeSmallAttachmentNamedEquivalence.equivalence arity original base commonSmall
    (fun X => originalLifts (arity.space X)) (restrict arity wedge) chosen

def globularEquivalence : LocalizedEquivalence.Data (under arity chosen globularWedge) (under arity chosen commonWedge) := by
  have observed := (compObservation arity globularWedge globular).trans (congrArg (restrict arity) globular_wedge)
  have localized := congrArg (fun view => MarkedComma.localized view chosen (Marked (attachment arity Common))) observed
  change LocalizedEquivalence.Data (under arity chosen globularWedge)
    (MarkedComma.localized (restrict arity commonWedge) chosen (Marked (attachment arity Common)))
  rw [← localized]
  exact SignatureNativeSmallAttachmentNamedEquivalence.equivalence arity globular base commonSmall
    (fun X => globularLifts (arity.space X)) (restrict arity globularWedge) chosen

def equivalence : LocalizedEquivalence.Data (under arity chosen wedge) (under arity chosen globularWedge) :=
  (originalEquivalence arity base chosen).through (globularEquivalence arity base chosen)

private abbrev rawSmall := SignatureNativeRawTorusInitiality.torusSmall.{u}
private abbrev globularSmall := attachSmall SignatureNativeTorusCommonAttachments.globular.{u}

abbrev originalFree := SignatureNativeSmallAttachmentNamedFree.free arity wedge base rawSmall chosen
abbrev globularFree := SignatureNativeSmallAttachmentNamedFree.free arity globularWedge base globularSmall chosen

def originalInitial : Initial (D := under arity chosen wedge) (originalFree arity base chosen) :=
  SignatureNativeSmallAttachmentNamedFree.initial arity wedge base rawSmall chosen

def globularInitial : Initial (D := under arity chosen globularWedge) (globularFree arity base chosen) :=
  SignatureNativeSmallAttachmentNamedFree.initial arity globularWedge base globularSmall chosen

private abbrev imageInitial := (equivalence arity base chosen).initialForward (originalInitial arity base chosen)

/-- Compare the two completed pushouts under the exact named wedge. -/
def compareFree : (under arity chosen globularWedge).Hom
    ((equivalence arity base chosen).forward.obj (originalFree arity base chosen)) (globularFree arity base chosen) :=
  (imageInitial arity base chosen).arrow (globularFree arity base chosen)

def compareFreeInverse : Inverse (compareFree arity base chosen) :=
  let first := imageInitial arity base chosen
  let next := globularInitial arity base chosen
  ⟨next.arrow _, (first.unique _ _).trans (first.unique _ _).symm, (next.unique _ _).trans (next.unique _ _).symm⟩

end
end NatCubical.Glue.Sections.SignatureNativeTorusWedgeEquivalences
