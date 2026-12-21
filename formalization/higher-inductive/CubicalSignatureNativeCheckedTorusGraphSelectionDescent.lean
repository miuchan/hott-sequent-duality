import CubicalSignatureNativeCheckedTorusGraphNameCharts
import CubicalSignatureNativeCheckedTorusSelectedSeedDescent
import CubicalSignatureNativeCheckedTorusSelectedName

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSelectionDescent

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusGraphNameCharts (Frame seed targetName lexicalInto base)
open SignatureNativeCheckedTorusSelectedSeedDescent (selected_seed)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusOutgoingLeg (name_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)

universe u
noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev D := @diagram K P scope site host converts
variable (frame : Frame site host converts)

private abbrev source := (D site host converts).object frame.chosen.old
private abbrev target := (D site host converts).object (recovered site host converts frame.original)
private abbrev exterior := base site host converts frame
private abbrev values := (lexicalInto site host converts frame).value

variable
  (keeps : PreservesHorns (source site host converts frame) (target site host converts frame)
    (exterior site host converts frame) (values site host converts frame))
  (covers : ∀ d, Function.Surjective (@(exterior site host converts frame).apply d))

private theorem name_probes {d : Nat} (p : (Product Globular.{u} (source site host converts frame).scope.total).At d) :
    (values site host converts frame).apply ((seed site host converts frame).map.value.apply p) =
      (targetName site host converts frame).map.value.apply (p.1, (exterior site host converts frame).apply p.2) :=
  congrArg (fun name => name.apply p) (@name_reads K P scope site host converts frame.chosen frame.original frame.outgoing)

include keeps covers in
theorem reads :
    (atQ (target site host converts frame) seedIn).thenMap (targetName site host converts frame).map.value =
      horns (target site host converts frame) :=
  @selected_seed (source site host converts frame) (target site host converts frame)
    (seed site host converts frame) (targetName site host converts frame) (exterior site host converts frame)
    (values site host converts frame) (Map.equal_of_apply_eq (name_probes site host converts frame)) keeps covers

include keeps covers in
/-- A named outgoing arrow that covers all original arity cubes and
    preserves the two actual native J requests makes its whole target
    attachment a checker-selected name. -/
theorem checks : ChecksJ site host converts frame.original :=
  (selected_iff site host converts frame.original).mp (reads site host converts frame keeps covers)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphSelectionDescent
