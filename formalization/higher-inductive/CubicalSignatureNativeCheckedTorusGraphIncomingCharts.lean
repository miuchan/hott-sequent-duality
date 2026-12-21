import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusGraphArrowPackets

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIncomingCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry (physical anchorGeometry anchorOld anchor_exact)
open SignatureNativeAttachmentAnchoredFactor (anchorLeft initialName initial_reads)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)



universe u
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

private abbrev geo := physical site host converts f

private abbrev unselectedLeft :=
  anchorLeft (geo site host converts f) smallX smallY (initialName (geo site host converts f) smallX smallY)
    (initial_reads (geo site host converts f) smallX smallY)

private theorem anchor_display :
    display site host converts (anchorOld site host converts f smallX smallY) =
      (anchorGeometry site host converts f smallX smallY).display :=
  (congrArg (fun chosen => chosen.display) (anchor_exact site host converts f smallX smallY)).symm

private abbrev aBase := SignatureNativeCheckedTorusGraphCharts.base site host converts
  (anchorOld site host converts f smallX smallY) (anchor_display site host converts f smallX smallY)

private abbrev sourceModel : Model (attachment site.input Globular.{u}) := (view site host converts).obj X

private abbrev rawAnchor :=
  SignatureNativeCheckedTorusGraphAnchorName.rawAnchor site (geo site host converts f) smallX smallY

private abbrev leftPacket :=
  @SignatureNativeCheckedTorusGraphArrowPackets.incoming K P scope site host converts X
    (rawAnchor site host converts f smallX smallY) (unselectedLeft site host converts f smallX smallY)

/-- The actual native exterior indices of the incoming graph leg. -/
abbrev indices :=
  ((congrArg (aBase site host converts f smallX smallY).thenMap
    (site.input.change_id (sourceModel site host converts (X := X)).old)).symm).trans
    (SignatureNativeCheckedTorusGraphChartPackets.indices site host converts (leftPacket site host converts f smallX smallY))

/-- The literal total-space chart square of the incoming graph leg. -/
abbrev commutes :=
  SignatureNativeCheckedTorusGraphChartPackets.commutes site host converts (leftPacket site host converts f smallX smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIncomingCharts
