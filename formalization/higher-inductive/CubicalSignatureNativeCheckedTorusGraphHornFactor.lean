import CubicalSignatureNativeCheckedTorusGraphOutgoingCast
import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusGraphIntoChart
import CubicalSignatureNativeCheckedTorusGraphIncomingCharts
import CubicalSignatureNativeCheckedTorusGraphOutgoingWedge
import CubicalSignatureNativeCheckedTorusGraphOriginalFills
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphHornFactor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_horns nativeLeg_family)
open SignatureNativeCheckedTorusGraphGeometry
  (physical anchorRecorded anchorOld anchorGeometry anchor_exact targetOld factorGeometry geometricInto)
open SignatureNativeTorusHornPreservation (native_preserves_wedge)
open SignatureNativeCheckedTorusGraphAnchorName (rawAnchor)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeAttachmentAnchoredFactor (anchorLeft anchor_preserves initialName initial_reads)
open SignatureNativeCheckedTorusGraphCharts (chart base_surjective base_injective)
open SignatureNativeTorusAnchoredSelection (into_selected)
open SignatureNativeTorusHornReads (selected_iff)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open SignatureNativeCheckedTorusHornReplacement (atQ)

universe u v
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

abbrev frame :=
  @SignatureNativeCheckedTorusGraphOutgoingCast.frame K P scope site host converts
    (anchorRecorded site host converts f smallX smallY) (anchorGeometry site host converts f smallX smallY)
    (factorGeometry site host converts f smallX smallY)
    (anchor_exact site host converts f smallX smallY) (geometricInto site host converts f smallX smallY)

private abbrev earlier :=
  SignatureNativeCheckedTorusGraphNameCharts.earlier site host converts (frame site host converts f smallX smallY)

private abbrev geo := physical site host converts f
abbrev sourceBoundary := (D site host converts).object (anchorOld site host converts f smallX smallY)
private abbrev sChart := (D site host converts).object X.old
abbrev targetBoundary := (D site host converts).object (targetOld site host converts f smallX smallY)

private abbrev unselectedLeft :=
  anchorLeft (geo site host converts f) smallX smallY (initialName (geo site host converts f) smallX smallY)
    (initial_reads (geo site host converts f) smallX smallY)

private abbrev atLeft := nativeLeg site host converts (unselectedLeft site host converts f smallX smallY)
private abbrev lMove := (D site host converts).family (atLeft site host converts f smallX smallY)
private abbrev iMove :=
  @SignatureNativeCheckedTorusGraphIntoChart.lexical K P scope site host converts X Y f smallX smallY

private abbrev anchor_display :=
  @SignatureNativeCheckedTorusGraphIntoChart.anchor_display K P scope site host converts X Y f smallX smallY

private abbrev factor_display :=
  @SignatureNativeCheckedTorusGraphIntoChart.factor_display K P scope site host converts X Y f smallX smallY

private abbrev aPhysical :=
  @SignatureNativeCheckedTorusGraphIntoChart.sourceChart K P scope site host converts X Y f smallX smallY
private abbrev sPhysical := SignatureNativeCheckedTorusGraphOriginalFills.chart site host converts X
private abbrev rPhysical :=
  @SignatureNativeCheckedTorusGraphIntoChart.targetChart K P scope site host converts X Y f smallX smallY

private abbrev left_wedge :=
  @native_preserves_wedge K P scope site host converts (anchorOld site host converts f smallX smallY) X.old
    (atLeft site host converts f smallX smallY)

private abbrev aBase :=
  @SignatureNativeCheckedTorusGraphIntoChart.sourceBase K P scope site host converts X Y f smallX smallY
private abbrev rBase :=
  @SignatureNativeCheckedTorusGraphIntoChart.targetBase K P scope site host converts X Y f smallX smallY
private abbrev iBase :=
  @SignatureNativeCheckedTorusGraphIntoChart.lexicalBase K P scope site host converts X Y f smallX smallY
private abbrev lBase := (D site host converts).base (atLeft site host converts f smallX smallY)

private abbrev sourceModel : Model (attachment site.input Globular.{u}) := (view site host converts).obj X
private abbrev targetModel : Model (attachment site.input Globular.{u}) := (view site host converts).obj Y
private abbrev left_indices :=
  @SignatureNativeCheckedTorusGraphIncomingCharts.indices K P scope site host converts X Y f smallX smallY

private abbrev into_indices :=
  @SignatureNativeCheckedTorusGraphIntoChart.indices K P scope site host converts X Y f smallX smallY

private abbrev left_commutes :=
  @SignatureNativeCheckedTorusGraphIncomingCharts.commutes K P scope site host converts X Y f smallX smallY

private abbrev into_commutes :=
  @SignatureNativeCheckedTorusGraphIntoChart.commutes K P scope site host converts X Y f smallX smallY

private abbrev main_request :=
  let a := sourceBoundary site host converts f smallX smallY
  let s := sChart site host converts (X := X)
  let r := targetBoundary site host converts f smallX smallY
  let first := sourceModel site host converts (X := X)
  let next := targetModel site host converts (Y := Y)
  let map := (geo site host converts f).display.value
  @into_selected a.host s.host r.host a.scope s.scope r.scope a.reader s.reader r.reader
    first.total next.total (site.input.space first.old) (site.input.space next.old)
    first.project next.project (site.input.change (geo site host converts f).old)
    map first.family.kan next.family.kan smallX smallY
    (lBase site host converts f smallX smallY) (iBase site host converts f smallX smallY)
    (lMove site host converts f smallX smallY) (iMove site host converts f smallX smallY)
    (aBase site host converts f smallX smallY) (Map.identityMap _) (rBase site host converts f smallX smallY)
    (aPhysical site host converts f smallX smallY) (sPhysical site host converts (X := X))
    (rPhysical site host converts f smallX smallY)

private abbrev first_indices :=
  (main_request site host converts f smallX smallY) (left_indices site host converts f smallX smallY)

private abbrev all_indices :=
  (first_indices site host converts f smallX smallY) (into_indices site host converts f smallX smallY)

private abbrev all_squares :=
  (all_indices site host converts f smallX smallY)
    (left_commutes site host converts f smallX smallY) (into_commutes site host converts f smallX smallY)

private abbrev before_right_wedge :=
  (all_squares site host converts f smallX smallY)
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts _ (anchor_display site host converts f smallX smallY))
    (SignatureNativeCheckedTorusGraphCharts.preserves site host converts _ (factor_display site host converts f smallX smallY))
    (SignatureNativeCheckedTorusGraphCharts.injective site host converts _ (factor_display site host converts f smallX smallY))
    (left_wedge site host converts f smallX smallY)

private abbrev whole_wedge :=
  (before_right_wedge site host converts f smallX smallY)
    (@SignatureNativeCheckedTorusGraphOutgoingWedge.into_wedge K P scope site host converts X Y f smallX smallY)

/-- The outgoing map from the selected anchor preserves both complete
    native J computations on the actual graph completion. -/
abbrev preserves_horns :=
  (whole_wedge site host converts f smallX smallY)
    (fun order {_} point => SignatureNativeCheckedTorusGraphOriginalFills.known site host converts f order point)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphHornFactor
