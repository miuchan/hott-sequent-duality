import CubicalSignatureNativeSameCarrierNamedConnector
import CubicalSignatureNativeCheckedTorusConnectorLift

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSameCarrierConnector

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSameCarrierNamedConnector
  (Endpoint model toFirst toNext first_preserves next_preserves first_marked sourceIso source_index read_first read_next)
open SignatureNativeSameCarrierConnector (step)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusHornReplacement (Original)
open SignatureNativeCheckedTorusConnectorReselection (Chart)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads nativeLeg_horns nativeLeg_marked)
open SignatureNativeCheckedTorusChartRetag (connectorChart)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativePrefixRelativeMapSpaces (tensor snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u x y

noncomputable section

section Package

variable {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {old : C.Obj}
  {A B : RecordedModel D} (first : C.Hom old A.old) (next : C.Hom old B.old)
  (marks : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
  {E M : Context.{u}} (matching : Map E M) (chart : Chart D first next (step matching))
  (before : Original (D.object old))
  (leftName : before.map.value.thenMap (D.family first).value =
    (tensor (Map.identityMap Globular.{u}) (D.base first)).thenMap A.geometry.map.value)
  (rightName : before.map.value.thenMap (D.family next).value =
    (tensor (Map.identityMap Globular.{u}) (D.base next)).thenMap B.geometry.map.value)
  (leftHorns : PreservesHorns (D.object old) (D.object A.old) (D.base first) (D.family first).value)
  (rightHorns : PreservesHorns (D.object old) (D.object B.old) (D.base next) (D.family next).value)
  (relative : Kan Cofibrations.original matching) (mark : marks first)

private def package : ReselectedConnector D marks first next :=
  ⟨SignatureNativeCheckedTorusConnectorReselection.selected D first next (step matching) chart before
      leftName rightName leftHorns rightHorns relative,
    rfl,
    SignatureNativeCheckedTorusConnectorReselection.toFirst D first next (step matching) chart before
      leftName rightName leftHorns rightHorns relative,
    SignatureNativeCheckedTorusConnectorReselection.toNext D first next (step matching) chart before
      leftName rightName leftHorns rightHorns relative,
    HEq.rfl, HEq.rfl, mark⟩

end Package

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev named (X : RecordedModel (D site host converts)) : Model (attachment site.input Globular.{u}) :=
  (@global K P scope site host (@converts)).obj X
private abbrev native := (@installed K P scope site host (@converts)).models

private theorem read_horns {A B : (native site host converts).Obj} (leg : (native site host converts).Hom A B)
    (preserves : PreservesHorns (checked site host converts A) (checked site host converts B)
      ((D site host converts).base (X := A) (Y := B) leg) ((D site host converts).family leg).value) :
    PreservesHorns ((D site host converts).object A) ((D site host converts).object B)
      ((D site host converts).base (X := A) (Y := B) leg) ((D site host converts).family leg).value :=
  preserves

variable {A B : RecordedModel (D site host converts)} (old : P.models.Obj)
  {E M : Context.{u}} (matching : Map E M) (index : Map M (site.input.space old))
  {before after : FamilyMap (snd Globular.{u} (site.input.space old)) (matching.thenMap index) (Map.identityMap _)}
  (first : Endpoint site.input Globular.{u} old matching index (named site host converts A) before)
  (next : Endpoint site.input Globular.{u} old matching index (named site host converts B) after)
  (physicalSmall : Small.{u} E)
  (origin other : Kan Cofibrations.original (matching.thenMap index)) (common : Kan Cofibrations.original index)
  (originPres : (DependentSum.projectsFirst index matching).Preserves origin common)
  (otherPres : (DependentSum.projectsFirst index matching).Preserves other common)
  (relative : Kan Cofibrations.original matching)
  (track : RelativeMapHomotopy (before.value.thenMap matching) matching)
  (starts : (track.atEnd false).value = before.value) (finishes : (track.atEnd true).value = after.value)

private abbrev geometric := model site.input Globular.{u} old matching index physicalSmall
  origin other common originPres otherPres relative track starts
private abbrev checkedOld := recovered site host converts
  (geometric site old matching index physicalSmall origin other common originPres otherPres relative track starts)

abbrev firstArrow := toFirst site.input Globular.{u} old matching index first physicalSmall
  origin other common originPres otherPres relative track starts

abbrev nextArrow := toNext site.input Globular.{u} old matching index next physicalSmall
  origin other common originPres otherPres relative track starts finishes

private abbrev lhs := firstArrow site host converts old matching index first physicalSmall
  origin other common originPres otherPres relative track starts
private abbrev rhs := nextArrow site host converts old matching index next physicalSmall
  origin other common originPres otherPres relative track starts finishes

abbrev firstNative : (native site host converts).Hom
    (checkedOld site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts) A.old :=
  @nativeLeg K P scope site host (@converts) _ A (lhs site host converts old matching index first physicalSmall
    origin other common originPres otherPres relative track starts)

abbrev nextNative : (native site host converts).Hom
    (checkedOld site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts) B.old :=
  @nativeLeg K P scope site host (@converts) _ B (rhs site host converts old matching index next physicalSmall
    origin other common originPres otherPres relative track starts finishes)

private abbrev sourceName := original site host converts
  (geometric site old matching index physicalSmall origin other common originPres otherPres relative track starts)

private def chart :=
  @connectorChart K P scope site host (@converts)
    (geometric site old matching index physicalSmall origin other common originPres otherPres relative track starts) A B
    (lhs site host converts old matching index first physicalSmall origin other common originPres otherPres relative track starts)
    (rhs site host converts old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes)
    E E M M matching matching (Map.identityMap M) (step matching)
    (sourceIso site.input Globular.{u} old matching index physicalSmall origin other common originPres otherPres relative track starts)
    first.chart next.chart
    index
    (source_index site.input Globular.{u} old matching index physicalSmall origin other common originPres otherPres relative track starts)
    (read_first site.input Globular.{u} old matching index first physicalSmall origin other common originPres otherPres relative track starts)
    (read_next site.input Globular.{u} old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

private theorem first_read :
    (sourceName site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts).map.value.thenMap
      ((D site host converts).family (firstNative site host converts old matching index first physicalSmall
        origin other common originPres otherPres relative track starts)).value =
    (tensor (Map.identityMap Globular.{u}) ((D site host converts).base (firstNative site host converts old matching index first physicalSmall
      origin other common originPres otherPres relative track starts))).thenMap A.geometry.map.value :=
  @nativeLeg_reads K P scope site host (@converts) _ A (lhs site host converts old matching index first physicalSmall
    origin other common originPres otherPres relative track starts)

private theorem next_read :
    (sourceName site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts).map.value.thenMap
      ((D site host converts).family (nextNative site host converts old matching index next physicalSmall
        origin other common originPres otherPres relative track starts finishes)).value =
    (tensor (Map.identityMap Globular.{u}) ((D site host converts).base (nextNative site host converts old matching index next physicalSmall
      origin other common originPres otherPres relative track starts finishes))).thenMap B.geometry.map.value :=
  @nativeLeg_reads K P scope site host (@converts) _ B (rhs site host converts old matching index next physicalSmall
    origin other common originPres otherPres relative track starts finishes)

variable (firstKeeps : first.family.Preserves origin (named site host converts A).family.kan)
  (nextKeeps : next.family.Preserves other (named site host converts B).family.kan)

include firstKeeps in
private theorem first_horns :
    PreservesHorns ((D site host converts).object (checkedOld site host converts old matching index physicalSmall
      origin other common originPres otherPres relative track starts)) ((D site host converts).object A.old)
      ((D site host converts).base (firstNative site host converts old matching index first physicalSmall
        origin other common originPres otherPres relative track starts))
      ((D site host converts).family (firstNative site host converts old matching index first physicalSmall
        origin other common originPres otherPres relative track starts)).value :=
  read_horns site host converts _
    (@nativeLeg_horns K P scope site host (@converts) _ A (lhs site host converts old matching index first physicalSmall
      origin other common originPres otherPres relative track starts)
      (first_preserves site.input Globular.{u} old matching index first physicalSmall origin other common
        originPres otherPres relative track starts firstKeeps))

include nextKeeps in
private theorem next_horns :
    PreservesHorns ((D site host converts).object (checkedOld site host converts old matching index physicalSmall
      origin other common originPres otherPres relative track starts)) ((D site host converts).object B.old)
      ((D site host converts).base (nextNative site host converts old matching index next physicalSmall
        origin other common originPres otherPres relative track starts finishes))
      ((D site host converts).family (nextNative site host converts old matching index next physicalSmall
        origin other common originPres otherPres relative track starts finishes)).value :=
  read_horns site host converts _
    (@nativeLeg_horns K P scope site host (@converts) _ B (rhs site host converts old matching index next physicalSmall
      origin other common originPres otherPres relative track starts finishes)
      (next_preserves site.input Globular.{u} old matching index next physicalSmall origin other common
        originPres otherPres relative track starts finishes nextKeeps))

variable (mark : P.Marked first.earlier) (lift : first.family.Lift)

include mark lift in
private theorem native_mark :
    (installed site host converts).Marked (firstNative site host converts old matching index first physicalSmall
      origin other common originPres otherPres relative track starts) :=
  @nativeLeg_marked K P scope site host (@converts) _ A (lhs site host converts old matching index first physicalSmall
    origin other common originPres otherPres relative track starts)
    (first_marked site.input Globular.{u} old matching index first physicalSmall origin other common
      originPres otherPres relative track starts mark lift)

/-- Two selected names on the same physical carrier can be compared
    by a reselected native connector with a marked first leg, even
    when the absolute operations on the two endpoint displays differ. -/
abbrev readConnector :=
  @package _ (D site host converts)
    (checkedOld site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts)
    A B
    (firstNative site host converts old matching index first physicalSmall origin other common originPres otherPres relative track starts)
    (nextNative site host converts old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes)
    (@SignatureNativeMixedPrefixes.Prefix.Marked K (installed site host converts)) E M matching
    (chart site host converts old matching index first next physicalSmall origin other common originPres otherPres relative track starts finishes)
    (sourceName site host converts old matching index physicalSmall origin other common originPres otherPres relative track starts)
    (first_read site host converts old matching index first physicalSmall origin other common originPres otherPres relative track starts)
    (next_read site host converts old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes)
    (first_horns site host converts old matching index first physicalSmall origin other common originPres otherPres relative track starts firstKeeps)
    (next_horns site host converts old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes nextKeeps)
    relative
    (native_mark site host converts old matching index first physicalSmall
      origin other common originPres otherPres relative track starts mark lift)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSameCarrierConnector
