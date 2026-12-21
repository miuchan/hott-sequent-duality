import CubicalSignatureNativePreservingPathChart
import CubicalSignatureNativeCheckedTorusSelectedPath

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingPath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusOutgoingLeg (name_reads preserves_horns arity_epic)
open SignatureNativeCheckedTorusSelectedSeedDescent (selected_seed)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePreservingPathFactorization (graph graph_keeps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private abbrev applied := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)
private abbrev named (R : RecordedModel (D site host converts)) : Model (applied site) :=
  (@global K P scope site host (@converts)).obj R

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

variable {X Y : RecordedModel (D site host converts)}
  (f : Arrow (named site host converts X) (named site host converts Y))
  (keeps : f.display.value.Preserves (named site host converts X).family.kan (named site host converts Y).family.kan)

abbrev geometric := SignatureNativePreservingPathFactorization.model (applied site) f keeps
private abbrev stationaryGraph := graph (applied site) f keeps
private abbrev recoveredOld := recovered site host converts (geometric site host converts f keeps)
private abbrev recoveredName := original site host converts (geometric site host converts f keeps)

private theorem checked_seed :
    (SignatureNativeCheckedTorusHornReplacement.atQ ((D site host converts).object (recoveredOld site host converts f keeps))
      SignatureNativeCheckedTorusRecordedGuard.seedIn).thenMap (recoveredName site host converts f keeps).map.value =
      SignatureNativeCheckedTorusRecordedGuard.horns ((D site host converts).object (recoveredOld site host converts f keeps)) :=
  selected_seed X.geometry (recoveredName site host converts f keeps) _ _
    (@name_reads K P scope site host (@converts) X (geometric site host converts f keeps) (stationaryGraph site host converts f keeps))
    (@preserves_horns K P scope site host (@converts) X (geometric site host converts f keeps) (stationaryGraph site host converts f keeps)
      (graph_keeps (applied site) f keeps))
    (@arity_epic K P scope site host (@converts) X (geometric site host converts f keeps) (stationaryGraph site host converts f keeps)
      (fun _d parameter => ⟨parameter,
        congrArg (fun map => map.apply parameter) (site.input.change_id (named site host converts X).old)⟩))

/-- The preserving constant graph makes the alternate pointwise
    normalization an actual checked fifth model. -/
def selected : RecordedModel (D site host converts) :=
  ⟨recoveredOld site host converts f keeps, ⟨(recoveredName site host converts f keeps).map, checked_seed site host converts f keeps⟩⟩

theorem selected_reads :
    named site host converts (selected site host converts f keeps) = geometric site host converts f keeps :=
  recover_name site host converts (geometric site host converts f keeps)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingPath
