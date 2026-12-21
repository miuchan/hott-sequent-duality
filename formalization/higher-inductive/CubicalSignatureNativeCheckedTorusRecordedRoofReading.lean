import CubicalSignatureNativeCheckedTorusPhysicalFullAssembly
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureNativeCheckedTorusConnectorGeometricTriangles
import CubicalSignatureLocalizedRoofAnchors
import CubicalSignatureNativeSmallAttachmentStationaryRoofReading

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofReading

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global mark_agrees)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader GeometricRoof witnessAt recordedReplacement recorded_upper)
open SignatureNativeCheckedTorusConnectorTriangles (UpperReads RecordedRoof)
open SignatureNativeSmallAttachmentStationaryRoofReading (chosenRoof chosen_image originalImage chosen_fraction chosen_preserves)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (category Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private abbrev D := @diagram K P scope site host (@converts)
private abbrev shape := attachment site.input Globular.{u}
private abbrev family := @recorded K P scope site host (@converts)
private abbrev named := @global K P scope site host (@converts)

abbrev strict := @SignatureNativeCheckedTorusFifthFull.recordedLift K P scope site host (@converts)

private theorem roof_fields {C : SortCategory.{v,w}} {mark : ∀ {A B}, C.Hom A B → Prop}
    {X Y : C.Obj} {first next : Cocycle mark X Y} (same : first = next) :
    first.apex = next.apex ∧ HEq first.left next.left ∧ HEq first.right next.right := by
  cases same
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private abbrev originalShow {X Y : RecordedModel (D site host converts)}
    (roof : @RecordedRoof K P scope site host (@converts) X Y) :=
  @originalImage K P site.input (shape site) (family site host converts)
    (@global K P scope site host (@converts)) (@RecordedMarked K P scope site host (@converts))
    (@mark_agrees K P scope site host (@converts)) X Y roof

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeSmallAttachmentStationaryRoofReading.originalImage

private theorem fieldsOfEquality {X Y : RecordedModel (D site host converts)}
    {geometry : @GeometricRoof K P scope site host (@converts) X Y}
    {roof : @RecordedRoof K P scope site host (@converts) X Y}
    (same : geometry = originalShow site host converts roof) :
    @UpperReads K P scope site host (@converts) X Y geometry roof := by
  have fields := roof_fields same
  exact ⟨fields.1, fields.2.1, fields.2.2⟩

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  (read : @PhysicalReader K P scope site host (@converts))
  {X Y : RecordedModel (D site host converts)} (R : @GeometricRoof K P scope site host (@converts) X Y)

abbrev replace := @recordedReplacement K P scope site host (@converts) small (@read)
abbrev motion : ReifiedMotion site.input Globular.{u} R :=
  (@witnessAt K P scope site host (@converts) small (@read) X Y R).motion
abbrev exact_upper := @recorded_upper K P scope site host (@converts) small (@read) X Y R

/-- Lift the chosen upper geometry, including its original left mark,
    to the actual recorded source. -/
def chosen :=
  @chosenRoof K P site.input (shape site) (family site host converts)
    (@global K P scope site host (@converts)) (@RecordedMarked K P scope site host (@converts))
    (@mark_agrees K P scope site host (@converts)) (strict site host converts)
    X Y R (@replace K P scope site host (@converts) small (@read) X Y R)

private abbrev imageAt :=
  @chosen_image K P site.input (shape site) (family site host converts)
    (@global K P scope site host (@converts)) (@RecordedMarked K P scope site host (@converts))
    (@mark_agrees K P scope site host (@converts)) (strict site host converts)
    X Y R (@replace K P scope site host (@converts) small (@read) X Y R)

/-- The upper roof is read with the same apex and the same two legs. -/
abbrev chosen_upper :=
  @fieldsOfEquality K P scope site host (@converts) X Y
    (@motion K P scope site host (@converts) small (@read) X Y R).upper
    (@chosen K P scope site host (@converts) small (@read) X Y R)
    ((@exact_upper K P scope site host (@converts) small (@read) X Y R).trans
      (@imageAt K P scope site host (@converts) small (@read) X Y R).symm)

/-- Its original ambient fraction is computed through the same stationary motion. -/
abbrev chosen_represents :=
  @chosen_fraction K P site.input (shape site) (family site host converts)
    (@global K P scope site host (@converts)) (@RecordedMarked K P scope site host (@converts))
    (@mark_agrees K P scope site host (@converts)) (strict site host converts)
    X Y R (@replace K P scope site host (@converts) small (@read) X Y R)

/-- Both strict readback legs keep the original chosen Kan operations. -/
abbrev chosen_keeps :=
  @chosen_preserves K P site.input (family site host converts)
    (@RecordedMarked K P scope site host (@converts)) Globular.{u} (@global K P scope site host (@converts))
    X Y R (@mark_agrees K P scope site host (@converts)) (strict site host converts)
    (@replace K P scope site host (@converts) small (@read) X Y R)
    (@motion K P scope site host (@converts) small (@read) X Y R)
    (@exact_upper K P scope site host (@converts) small (@read) X Y R)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedRoofReading
