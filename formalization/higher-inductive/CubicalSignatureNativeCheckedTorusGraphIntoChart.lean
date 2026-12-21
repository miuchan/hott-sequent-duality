import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusGraphArrowPackets
import CubicalSignatureNativeCheckedTorusGraphCharts

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIntoChart

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry
  (anchorRecorded anchorOld anchorGeometry anchor_exact targetOld factorGeometry geometricInto)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusGraphCharts (base chart)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

abbrev packet :=
  @SignatureNativeCheckedTorusGraphArrowPackets.outgoing K P scope site host converts
    (anchorRecorded site host converts f smallX smallY)
    (anchorGeometry site host converts f smallX smallY) (factorGeometry site host converts f smallX smallY)
    (anchor_exact site host converts f smallX smallY) (geometricInto site host converts f smallX smallY)

abbrev anchor_display :
    display site host converts (anchorOld site host converts f smallX smallY) =
      (anchorGeometry site host converts f smallX smallY).display :=
  (congrArg Model.display (anchor_exact site host converts f smallX smallY)).symm

abbrev factor_display :
    display site host converts (targetOld site host converts f smallX smallY) =
      (factorGeometry site host converts f smallX smallY).display :=
  recovered_display site host converts (factorGeometry site host converts f smallX smallY)

abbrev sourceBase := base site host converts (anchorOld site host converts f smallX smallY)
  (anchor_display site host converts f smallX smallY)
abbrev targetBase := base site host converts (targetOld site host converts f smallX smallY)
  (factor_display site host converts f smallX smallY)
abbrev sourceChart := chart site host converts (anchorOld site host converts f smallX smallY)
  (anchor_display site host converts f smallX smallY)
abbrev targetChart := chart site host converts (targetOld site host converts f smallX smallY)
  (factor_display site host converts f smallX smallY)

abbrev lexical := (D site host converts).family (packet site host converts f smallX smallY).earlier
abbrev lexicalBase := (D site host converts).base (packet site host converts f smallX smallY).earlier

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed

private abbrev givenIndices :=
  SignatureNativeCheckedTorusGraphChartPackets.indices site host converts (packet site host converts f smallX smallY)
private abbrev givenCommutes :=
  SignatureNativeCheckedTorusGraphChartPackets.commutes site host converts (packet site host converts f smallX smallY)

private abbrev indexTarget : Prop :=
    (sourceBase site host converts f smallX smallY).thenMap (site.input.change (geometricInto site host converts f smallX smallY).old) =
      (lexicalBase site host converts f smallX smallY).thenMap (targetBase site host converts f smallX smallY)

private abbrev commuteTarget : Prop :=
    (sourceChart site host converts f smallX smallY).value.thenMap (geometricInto site host converts f smallX smallY).value =
      (lexical site host converts f smallX smallY).value.thenMap (targetChart site host converts f smallX smallY).value

private theorem indexType : (type_of% (givenIndices site host converts f smallX smallY)) =
    indexTarget site host converts f smallX smallY := rfl

private theorem commuteType : (type_of% (givenCommutes site host converts f smallX smallY)) =
    commuteTarget site host converts f smallX smallY := rfl

private theorem raw_indices : indexTarget site host converts f smallX smallY :=
  no_implicit_lambda% (@Eq.mp (type_of% (givenIndices site host converts f smallX smallY))
    (indexTarget site host converts f smallX smallY) (indexType site host converts f smallX smallY)
    (givenIndices site host converts f smallX smallY))

/-- The exterior variables are unchanged in the geometric outgoing
    arrow, including both chosen-family reinterpretations. -/
theorem indices :
    sourceBase site host converts f smallX smallY =
      (lexicalBase site host converts f smallX smallY).thenMap (targetBase site host converts f smallX smallY) :=
  ((congrArg (sourceBase site host converts f smallX smallY).thenMap
    (site.input.change_id ((view site host converts).obj X).old)).symm).trans
    (raw_indices site host converts f smallX smallY)

/-- On the two exact native family charts, the actual earlier arrow
    reads the same complete map as the original geometric endpoint. -/
theorem commutes : commuteTarget site host converts f smallX smallY :=
  no_implicit_lambda% (@Eq.mp (type_of% (givenCommutes site host converts f smallX smallY))
    (commuteTarget site host converts f smallX smallY) (commuteType site host converts f smallX smallY)
    (givenCommutes site host converts f smallX smallY))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphIntoChart
