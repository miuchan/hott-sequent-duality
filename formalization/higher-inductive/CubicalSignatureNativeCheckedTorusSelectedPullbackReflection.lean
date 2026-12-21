import CubicalSignatureNativeCheckedTorusSelectedSeedReflection
import CubicalSignatureNativeCheckedTorusGraphCharts
import CubicalSignatureNativeCheckedTorusSelectedName
import CubicalSignatureNativeCheckedTorusRoofRetag

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedPullbackReflection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusGraphCharts (chart commutes injective)
open SignatureNativeCheckedTorusShapeKanBridge (recovered_display)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_family nativeLeg_reads nativeLeg_horns)
open SignatureNativeCheckedTorusSelectedSeedReflection
  (seed_projection selected_seed_of_projected_horns selected_seed_of_injective_projection)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected_iff)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

private abbrev D := @diagram K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}
private abbrev geom (A : RecordedModel (D site host converts)) : Model (shape site) :=
  (@global K P scope site host converts).obj A

variable {W : Model (shape site)}

private abbrev source := (D site host converts).object (recovered site host converts W)
private abbrev sourceChart := chart site host converts (recovered site host converts W)
  (recovered_display site host converts W)
private abbrev targetChart (A : RecordedModel (D site host converts)) :=
  @chart K P scope site host converts A.old (geom site host converts A).display rfl

variable {A B : RecordedModel (D site host converts)}
  (left : Arrow W (geom site host converts A)) (right : Arrow W (geom site host converts B))

private abbrev earlier {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T)) :=
  @nativeLeg K P scope site host converts W T leg

private abbrev base {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T)) :=
  (D site host converts).base (earlier site host converts leg)

private abbrev move {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T)) :=
  ((D site host converts).family (earlier site host converts leg)).value

private theorem square {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T)) :
    (sourceChart site host converts (W := W)).value.thenMap leg.value =
      (move site host converts leg).thenMap (targetChart site host converts T).value :=
  @commutes K P scope site host converts (recovered site host converts W) W.display
    (recovered_display site host converts W) T.old (geom site host converts T).display rfl
    (earlier site host converts leg) leg.display (@nativeLeg_family K P scope site host converts W T leg)

private theorem physical_eq {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T))
    {d : Nat} {p q : (source site host converts (W := W)).E.At d}
    (same : (move site host converts leg).apply p = (move site host converts leg).apply q) :
    leg.value.apply ((sourceChart site host converts (W := W)).value.apply p) =
      leg.value.apply ((sourceChart site host converts (W := W)).value.apply q) :=
  (congrArg (fun map => map.apply p) (square site host converts leg)).trans
    ((congrArg (targetChart site host converts T).value.apply same).trans
      (congrArg (fun map => map.apply q) (square site host converts leg)).symm)

private theorem separates_lexically
    (separates : ∀ {d} {p q : W.total.At d}, W.project.apply p = W.project.apply q →
      left.value.apply p = left.value.apply q → right.value.apply p = right.value.apply q → p = q)
    {d : Nat} {p q : (source site host converts (W := W)).E.At d}
    (over : (source site host converts (W := W)).projection.apply p =
      (source site host converts (W := W)).projection.apply q)
    (onLeft : (move site host converts left).apply p = (move site host converts left).apply q)
    (onRight : (move site host converts right).apply p = (move site host converts right).apply q) : p = q := by
  let read := sourceChart site host converts (W := W)
  apply injective site host converts (recovered site host converts W) (recovered_display site host converts W) d
  exact separates ((read.over p).trans ((congrArg _ over).trans (read.over q).symm))
    (physical_eq site host converts left onLeft) (physical_eq site host converts right onRight)

section Horns

attribute [local semireducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

private theorem leg_keeps {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T))
    (keeps : leg.display.value.Preserves W.family.kan (geom site host converts T).family.kan) :
    PreservesHorns (source site host converts (W := W)) ((D site host converts).object T.old)
      (base site host converts leg) (move site host converts leg) :=
  @nativeLeg_horns K P scope site host converts W T leg (@keeps)

end Horns

private abbrev projected_seed {T : RecordedModel (D site host converts)} (leg : Arrow W (geom site host converts T))
    (keeps : leg.display.value.Preserves W.family.kan (geom site host converts T).family.kan) :=
  @seed_projection (source site host converts (W := W)) ((D site host converts).object T.old)
    (original site host converts W) T.geometry (base site host converts leg) (move site host converts leg)
    (@nativeLeg_reads K P scope site host converts W T leg)
    (@leg_keeps K P scope site host converts W T leg (@keeps))

variable
  (leftKeeps : left.display.value.Preserves W.family.kan (geom site host converts A).family.kan)
  (rightKeeps : right.display.value.Preserves W.family.kan (geom site host converts B).family.kan)
  (separates : ∀ {d} {p q : W.total.At d}, W.project.apply p = W.project.apply q →
    left.value.apply p = left.value.apply q → right.value.apply p = right.value.apply q → p = q)

private abbrev checked_seed :=
  @selected_seed_of_projected_horns (source site host converts (W := W))
    ((D site host converts).object A.old).E ((D site host converts).object B.old).E
    (original site host converts W)
    (move site host converts left) (move site host converts right)
    (@projected_seed K P scope site host converts W A left (@leftKeeps))
    (@projected_seed K P scope site host converts W B right (@rightKeeps))
    (separates_lexically site host converts left right (@separates))

/-- Fibrewise uniqueness of the physical display transfers to its actual
    lexical chart, so its name satisfies both original J checks. -/
theorem checks_of_injective_projection (physical : ∀ d, Function.Injective (@W.project.apply d)) :
    ChecksJ site host converts W := by
  apply (selected_iff site host converts W).mp
  apply selected_seed_of_injective_projection (original site host converts W)
  intro d p q same
  let read := sourceChart site host converts (W := W)
  exact injective site host converts (recovered site host converts W) (recovered_display site host converts W) d
    (physical d ((read.over p).trans ((congrArg _ same).trans (read.over q).symm)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global

/-- A geometric name with two selected outgoing legs passes the actual J checks
    when both legs preserve chosen Kan and distinguish points over the arity. -/
abbrev checks :=
  (selected_iff site host converts W).mp
    (@checked_seed K P scope site host converts W A B left right (@leftKeeps) (@rightKeeps) (@separates))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedPullbackReflection
