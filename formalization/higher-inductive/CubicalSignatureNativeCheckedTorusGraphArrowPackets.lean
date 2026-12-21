import CubicalSignatureNativeCheckedTorusGraphChartPackets
import CubicalSignatureNativeCheckedTorusGraphOutgoingCast

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphArrowPackets

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusGraphChartPackets (Packet build)
open SignatureNativeCheckedTorusGraphNameCharts (earlier)
open SignatureNativeCheckedTorusGraphOutgoingCast (frame display_reads)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_family)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev geometry (X : RecordedModel (D site host converts)) : Model (shape site) :=
  (@global K P scope site host converts).obj X

variable (X : RecordedModel (D site host converts)) {Y Z : Model (shape site)}

/-- Read an incoming named arrow in its actual native charts, retaining
    the earlier arrow and the entire physical map in one packet. -/
def incoming (f : @Arrow K P site.input (shape site) Z (geometry site host converts X)) :
    Packet site host converts :=
  @build K P scope site host converts (recovered site host converts Z) X.old
    Z.display (geometry site host converts X).display
    (recovered_display site host converts Z) rfl
    (@nativeLeg K P scope site host converts Z X f) f.display
    (@nativeLeg_family K P scope site host converts Z X f)

variable (same : Y = geometry site host converts X) (f : @Arrow K P site.input (shape site) Y Z)

include same in
private theorem source_read :
    SignatureNativeCheckedTorusLoops.display site host converts X.old = Y.display :=
  (congrArg (fun (n : Model (shape site)) => n.display) same).symm

/-- Read an outgoing named arrow across its literal selected source
    equality. The physical source remains the original display. -/
def outgoing : Packet site host converts :=
  @build K P scope site host converts X.old (recovered site host converts Z)
    Y.display Z.display (source_read site host converts X same) (recovered_display site host converts Z)
    (earlier site host converts (frame site host converts X same f)) f.display
    (display_reads site host converts X same f)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphArrowPackets
