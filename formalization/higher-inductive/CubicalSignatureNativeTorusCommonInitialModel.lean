import CubicalSignatureNativeTorusRecordedModels
import CubicalSignatureNativeTorusAttachmentLifting
import CubicalSignatureNativeSmallAttachmentInitialTransport

namespace NatCubical.Glue.Sections.SignatureNativeTorusCommonInitialModel

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusRecordedModels (Geometric Adjacent Globular Collapse Rotate raw raw_wedge raw_square
  collapseStart collapseFinish rotateStart rotateFinish)
open SignatureNativeTorusCommonAttachments (collapse rotate geometric globular faceMap geometric_reads sweepSmall attachSmall)
open SignatureNativeTorusHornAttachment (FilledWedge Names namedWedge hornInclusion boundary filler filler_guard)
open SignatureNativeRawTorusProduct (Torus boundaryInclusion boundaryToWedge wedge square)
open SignatureNativeTorusAttachmentLifting (endpointLifts hornLifts)
open SignatureNativePrefixCellAttachment (pushout seed cell glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeKanLeftLifting (Lifts productPushout productPushoutCell flipTensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictSeeded)
open SignatureNativeSmallAttachmentRelativeInitiality (Localized free localizedInitial)
open SignatureNativeSmallAttachmentInitialTransport (restrictSeededInitial)
open SignatureNativeRelativeKanSmallness (Small pushout_small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)

universe u

noncomputable section

/-! Both sweeps are glued over the literal adjacent witness, so the
free model is selected once for both final observations. -/

abbrev Common := pushout rotateStart.{u} collapseFinish.{u}

abbrev fromCollapse : Map Collapse.{u} Common.{u} := seed rotateStart collapseFinish
abbrev fromRotate : Map Rotate.{u} Common.{u} := cell rotateStart collapseFinish

def geometric : Map Geometric.{u} Common.{u} := collapseStart.thenMap fromCollapse
def globular : Map Globular.{u} Common.{u} := rotateFinish.thenMap fromRotate

theorem commonSmall : Small.{u} Common.{u} :=
  pushout_small rotateStart collapseFinish (sweepSmall collapse) (sweepSmall rotate)

theorem geometricLifts (Q : Context.{u}) : Lifts (tensor (Map.identityMap Q) geometric.{u}) :=
  flipTensor geometric Q (SignatureNativeKanLeftLifting.comp (endpointLifts collapse false Q)
    (productPushout rotateStart collapseFinish Q (endpointLifts rotate false Q)))

theorem globularLifts (Q : Context.{u}) : Lifts (tensor (Map.identityMap Q) globular.{u}) :=
  flipTensor globular Q (SignatureNativeKanLeftLifting.comp (endpointLifts rotate true Q)
    (productPushoutCell rotateStart collapseFinish Q (endpointLifts collapse true Q)))

section ForgetHorns

private abbrev geometricBoundary := faceMap SignatureNativeTorusCommonAttachments.geometric.{u}
private abbrev withQ (Q : Context.{u}) {X Y : Context.{u}} (map : Map X Y) := tensor map (Map.identityMap Q)

/-- Recording both composition horns does not change extension against
    original Kan maps, with the whole original torus left fixed. -/
theorem rawLifts (Q : Context.{u}) : Lifts (withQ Q raw.{u}) := by
  intro U V over kan start goal agrees
  let originalWedge := (withQ Q wedge).thenMap start
  let originalSquare := (withQ Q square).thenMap start
  let goalWedge := (withQ Q (seed boundaryInclusion geometricBoundary)).thenMap goal
  have readWedge : originalWedge.thenMap over = (withQ Q namedWedge).thenMap goalWedge :=
    (congrArg (withQ Q wedge).thenMap agrees).trans (congrArg (fun map => (withQ Q map).thenMap goal) raw_wedge)
  have readSquare : originalSquare.thenMap over = (withQ Q (cell boundaryInclusion geometricBoundary)).thenMap goal :=
    (congrArg (withQ Q square).thenMap agrees).trans (congrArg (fun map => (withQ Q map).thenMap goal) raw_square)
  have hornChoice (order : Bool) : ∃ selected : Map (Product SignatureNativeRawTorusProduct.ClockSquare Q) U,
      (withQ Q hornInclusion).thenMap selected = (withQ Q (boundary order)).thenMap originalWedge ∧
        selected.thenMap over = (withQ Q (filler order)).thenMap goalWedge := by
    have hornFits : ((withQ Q (boundary order)).thenMap originalWedge).thenMap over =
        (withQ Q hornInclusion).thenMap ((withQ Q (filler order)).thenMap goalWedge) :=
      (congrArg (withQ Q (boundary order)).thenMap readWedge).trans
        (congrArg (fun map => (withQ Q map).thenMap goalWedge) (filler_guard order).symm)
    exact hornLifts Q over kan _ _ hornFits
  let pack : Names Q U := ⟨originalWedge, fun order => Classical.choose (hornChoice order),
    fun order => (Classical.choose_spec (hornChoice order)).1.symm⟩
  let recorded := pack.name
  have readRecorded : recorded.thenMap over = goalWedge := by
    apply Names.map_ext
    · exact readWedge
    · intro side
      cases side
      · exact (Classical.choose_spec (hornChoice false)).2
      · exact (Classical.choose_spec (hornChoice true)).2
  have squareFits : (withQ Q geometricBoundary).thenMap recorded = (withQ Q boundaryInclusion).thenMap originalSquare :=
    (congrArg (fun map => (withQ Q map).thenMap recorded) geometric_reads).trans
      (congrArg (fun map => (withQ Q map).thenMap start) (glue boundaryInclusion boundaryToWedge))
  let selected := descendProduct boundaryInclusion geometricBoundary Q recorded originalSquare squareFits
  have oldRead : (withQ Q (seed boundaryInclusion geometricBoundary)).thenMap selected = recorded := descendProduct_seed _ _ _ _ _ _
  have newRead : (withQ Q (cell boundaryInclusion geometricBoundary)).thenMap selected = originalSquare := descendProduct_cell _ _ _ _ _ _
  refine ⟨selected, ?_, ?_⟩
  · apply product_ext boundaryInclusion boundaryToWedge Q
    · exact (congrArg (fun map => (withQ Q map).thenMap selected) raw_wedge).trans
        (congrArg (withQ Q namedWedge).thenMap oldRead)
    · exact (congrArg (fun map => (withQ Q map).thenMap selected) raw_square).trans newRead
  · exact product_ext boundaryInclusion geometricBoundary Q
      ((congrArg (fun map => map.thenMap over) oldRead).trans readRecorded)
      ((congrArg (fun map => map.thenMap over) newRead).trans readSquare)

def original : Map Torus.{u} Common.{u} := raw.thenMap geometric

theorem originalLifts (Q : Context.{u}) : Lifts (tensor (Map.identityMap Q) original.{u}) :=
  SignatureNativeKanLeftLifting.comp (flipTensor raw Q (rawLifts Q)) (geometricLifts Q)

end ForgetHorns

section Models

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (earlier : P.models.Obj)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X))

abbrev model := free (attachment arity Common.{u}) earlier smallBase
  (SignatureNativeSmallAttachmentProducts.small arity Common (smallBase earlier) commonSmall)

def commonInitial : Initial (D := Localized (attachment arity Common.{u}) earlier) (model arity earlier smallBase) :=
  localizedInitial (attachment arity Common.{u}) earlier smallBase
    (SignatureNativeSmallAttachmentProducts.small arity Common (smallBase earlier) commonSmall)

/-- The same selected free display is initial at the geometric end of
    the common two-sweep presentation in the marked relative models. -/
def geometricInitial : Initial (D := Localized (attachment arity Geometric.{u}) earlier)
    ((restrictSeeded arity geometric earlier).obj (model arity earlier smallBase)) :=
  restrictSeededInitial arity geometric smallBase commonSmall (fun X => geometricLifts (arity.space X)) earlier
    (commonInitial arity earlier smallBase)

/-- The very same selected free display is initial at the globular end,
    which names the whole composition fillers and the relation square. -/
def globularInitial : Initial (D := Localized (attachment arity Globular.{u}) earlier)
    ((restrictSeeded arity globular earlier).obj (model arity earlier smallBase)) :=
  restrictSeededInitial arity globular smallBase commonSmall (fun X => globularLifts (arity.space X)) earlier
    (commonInitial arity earlier smallBase)

/-- Forgetting the auxiliary horns leaves a relative initial model of
    the literal raw torus, on the very same completed display. -/
def originalInitial : Initial (D := Localized (attachment arity Torus.{u}) earlier)
    ((restrictSeeded arity original earlier).obj (model arity earlier smallBase)) :=
  restrictSeededInitial arity original smallBase commonSmall (fun X => originalLifts (arity.space X)) earlier
    (commonInitial arity earlier smallBase)

end Models
end
end NatCubical.Glue.Sections.SignatureNativeTorusCommonInitialModel
