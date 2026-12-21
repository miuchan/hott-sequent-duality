import CubicalSignatureNativeCheckedTorusGraphOutgoingCast
import CubicalSignatureNativeCheckedTorusGraphGeometry
import CubicalSignatureNativeCheckedTorusGraphIntoChart

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOutgoingWedge

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphGeometry
  (anchorRecorded anchorOld anchorGeometry anchor_exact targetOld factorGeometry geometricInto)
open SignatureNativeTorusCheckedHornNames (wedgeMap)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRelativeKanSmallness (Small)

universe u
noncomputable section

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
set_option maxHeartbeats 90000

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)
  (smallX : Small.{u} ((view site host converts).obj X).total)
  (smallY : Small.{u} ((view site host converts).obj Y).total)

private abbrev frame :=
  @SignatureNativeCheckedTorusGraphOutgoingCast.frame K P scope site host converts
    (anchorRecorded site host converts f smallX smallY) (anchorGeometry site host converts f smallX smallY)
    (factorGeometry site host converts f smallX smallY)
    (anchor_exact site host converts f smallX smallY) (geometricInto site host converts f smallX smallY)

/-- The graph leg preserves the checked wedge of the selected anchor
    before any assertion about the new chosen whole horns. -/
private abbrev framedWedge :=
  @SignatureNativeCheckedTorusGraphNameCharts.original_wedge K P scope site host (@converts)
    (frame site host converts f smallX smallY)

private abbrev inputOld := anchorOld site host converts f smallX smallY
private abbrev outputOld := targetOld site host converts f smallX smallY
private abbrev intoAt :=
  @SignatureNativeCheckedTorusGraphIntoChart.lexical K P scope site host converts X Y f smallX smallY
private abbrev baseAt :=
  @SignatureNativeCheckedTorusGraphIntoChart.lexicalBase K P scope site host converts X Y f smallX smallY

/-- Read the outgoing wedge in the literal two native checked scopes. -/
abbrev expected : Prop :=
    (wedgeMap ((D site host converts).object (inputOld site host converts f smallX smallY)).reader).thenMap
        (intoAt site host converts f smallX smallY).value =
      (tensor (Map.identityMap Wedge.{u}) (baseAt site host converts f smallX smallY)).thenMap
          (wedgeMap ((D site host converts).object (outputOld site host converts f smallX smallY)).reader)

set_option maxHeartbeats 650000 in
private theorem atExpected :
    (type_of% (framedWedge site host converts f smallX smallY)) = expected site host converts f smallX smallY := rfl

theorem into_wedge : expected site host converts f smallX smallY :=
  no_implicit_lambda% (@Eq.mp (type_of% (framedWedge site host converts f smallX smallY))
    (expected site host converts f smallX smallY)
    (atExpected site host converts f smallX smallY) (framedWedge site host converts f smallX smallY))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOutgoingWedge
