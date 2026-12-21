import CubicalSignatureNativeCheckedTorusSelectedName
import CubicalSignatureNativeTorusRoofLexicalExterior

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricSelectedChecks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original recover_name recover_selected)
open SignatureNativeCheckedTorusRecordedGlobal (nameAt nameAt_injective)
open SignatureNativeTorusRoofLexicalProfile (geometric)
open SignatureNativePrefixRelativeMapSpaces (snd)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev old := (installed site host converts).models

section Read

variable {first next : (old site host converts).Obj} (same : first = next)

private abbrev names (label : (old site host converts).Obj) :=
  FamilyMap (snd Globular.{u} ((D site host converts).object label).scope.total)
    ((D site host converts).object label).projection (Map.identityMap _)

include same in
private theorem seed_of_name
    {firstName : names site host converts first} {nextName : names site host converts next}
    (agrees : nameAt site host converts first firstName = nameAt site host converts next nextName)
    (selected : (atQ ((D site host converts).object next) seedIn).thenMap nextName.value =
      horns ((D site host converts).object next)) :
    (atQ ((D site host converts).object first) seedIn).thenMap firstName.value =
      horns ((D site host converts).object first) := by
  cases same
  exact (congrArg
    (fun term : names site host converts first =>
      (atQ ((D site host converts).object first) seedIn).thenMap term.value)
    (nameAt_injective site host converts first agrees)).trans selected

end Read

/-- An original recorded label supplies the recovered geometric
    boundary checks for its entire name. -/
theorem checks (label : RecordedModel (D site host converts)) :
    ChecksJ site host converts (geometric site host converts label) :=
  (selected_iff site host converts (geometric site host converts label)).mp
    (seed_of_name site host converts (recover_selected site host converts label)
      (recover_name site host converts (geometric site host converts label)) label.geometry.selected_seed)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGeometricSelectedChecks
