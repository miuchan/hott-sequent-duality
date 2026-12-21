import CubicalSignatureNativeCheckedTorusAnchorNameReadback
import CubicalSignatureNativeTorusHornClockInvariant

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedName

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (original recover_name)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (Names)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev shape := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

/-- The obstruction to lifting the whole name survives the literal
    parameter swap and the change to the native geometric display. -/
theorem global_name_not_uniform (X : RecordedModel (D site host converts))
    (point : ((D site host converts).object X.old).scope.total.At 0) :
    ¬ LiftsUniform ((view site host converts).obj X).name.value := by
  intro lifting
  have mono := SignatureNativeUniformNameMonic.injective lifting 2
  apply SignatureNativeTorusHornClockInvariant.recorded_name_not_injective _ X.geometry point
  intro first next same
  have swapEqual : first.swap = next.swap := mono (by
    change (readSame _).apply (X.geometry.map.value.apply first) =
      (readSame _).apply (X.geometry.map.value.apply next)
    exact congrArg (readSame _).apply same)
  exact congrArg Prod.swap swapEqual

variable (W : Model (shape site))

private abbrev localOld := recovered site host converts W
private abbrev localObject := (D site host converts).object (localOld site host converts W)
private abbrev localName := original site host converts W

private abbrev originalName := (atQ (localObject site host converts W) seedIn).thenMap
  (localName site host converts W).map.value

/-- The only remaining selection checks on a geometric model are the
    two whole J squares. The recovered lexical chart already retains
    the point and the two named loops. -/
abbrev ChecksJ : Prop :=
  ∀ order,
    (Names.read (originalName site host converts W)).onFiller order =
      (Names.read (horns (localObject site host converts W))).onFiller order

theorem selected_iff :
    originalName site host converts W = horns (localObject site host converts W) ↔
      ChecksJ site host converts W := by
  constructor
  · intro checks order
    exact congrArg (fun value => (Names.read value).onFiller order) checks
  · intro checks
    exact Names.map_ext (localName site host converts W).wedge checks

variable (checks : ChecksJ site host converts W)

def selected : RecordedModel (D site host converts) :=
  ⟨localOld site host converts W, ⟨(localName site host converts W).map,
    (selected_iff site host converts W).mpr checks⟩⟩

theorem selected_reads :
    (view site host converts).obj (selected site host converts W checks) =
      W :=
  recover_name site host converts (W)

end

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedName
