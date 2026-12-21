import CubicalSignatureNativePrefixSliceTestHomotopies
import CubicalSignatureNativePrefixSignedClockSystems
import CubicalSignatureNativePrefixTestEndpointCorner

namespace NatCubical.Glue.Sections.SignatureNativePrefixRawTestFibrancyObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePathInputRule (Clock)
open SignatureNativeClockEndpoints (readSign readSign_end endPosition_restrict)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeGuardedCellFilling (support pullFace)
open SignatureNativePrefixSliceTestHomotopies (overMap guardMap)
open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting (Mono)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

abbrev UnitSpace : Context.{u} := onePoint.{u+1}

def lower : Map UnitSpace.{u} Clock.{u} where
  apply _ := ⟨endPosition false⟩
  natural _ sub := congrArg ULift.up (endPosition_restrict false sub)

theorem lower_mono : Mono lower.{u} := by
  intro d first next _
  cases first
  cases next
  rfl

abbrev inside : overMap lower.{u} (Map.identityMap Clock.{u}) := ⟨lower, rfl⟩

private theorem signed_distinct {d : Nat} : endPosition (e := d) false ≠ endPosition true := by
  intro same
  have wrong : false = true := (readSign_end false).symm.trans
    ((congrArg readSign same).trans (readSign_end true))
  cases wrong

private abbrev oldGuard := (support (pullFace (single true) lower.{u})).context
private abbrev newGuard := (support (pullFace (single true) (Map.identityMap Clock.{u}))).context

abbrev guardChange : Map oldGuard.{u} newGuard.{u} := guardMap (single true) inside

theorem oldGuard_empty : ¬ Nonempty (oldGuard.{u}.At 0) := by
  rintro ⟨point⟩
  exact signed_distinct ((single_holds true (lower.apply point.val)).mp point.property)

theorem newGuard_nonempty : Nonempty (newGuard.{u}.At 0) :=
  ⟨⟨⟨endPosition true⟩, (single_holds.{u} true _).mpr rfl⟩⟩

def forgetClock : Map Clock.{u} UnitSpace.{u} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

abbrev tableChange : Map (Tables forgetClock lower) (Tables forgetClock (Map.identityMap Clock.{u})) :=
  mapTables forgetClock lower rfl

theorem oldTable_empty : ¬ Nonempty ((Tables forgetClock lower.{u}).At 0) := by
  rintro ⟨table⟩
  have upper := table.2.atArgument (CubeSub.identity : CubeSub 0 0) (⟨endPosition true⟩ : Clock.{u}.At 0) rfl
  exact signed_distinct (congrArg ULift.down upper)

theorem newTable_nonempty : Nonempty ((Tables forgetClock (Map.identityMap Clock.{u})).At 0) :=
  ⟨⟨PUnit.unit, {
    apply := fun _ slot _ => slot
    atArgument := fun _ _ _ => rfl
    natural := fun _ _ _ _ _ => rfl
    congruent := fun _ _ _ _ => rfl }⟩⟩

theorem lower_not_relative {test : Tests.{u}}
    (model : SignatureNativePrefixTestEndpointCorner.TestLifting test) (endpointWeak : test.weak lower.{u}) :
    ¬ test.relative lower.{u} := by
  intro relative
  obtain ⟨lift, _, reads⟩ := (model.relative_iff lower).mp relative lower lower_mono endpointWeak
    (Map.identityMap UnitSpace) (Map.identityMap Clock) rfl
  let upper : Clock.At 0 := ⟨endPosition true⟩
  exact signed_distinct (congrArg ULift.down (congrArg (fun map => map.apply upper) reads))

variable {test : Tests.{u}}
  (detect : ∀ {S T : Context.{u}} (f : Map S T), test.weak f → Nonempty (T.At 0) → Nonempty (S.At 0))

include detect in
/-- In the test model the lower vertex inclusion is weak, but neither
    the opposite fixed guard nor the full external table change can
    be weak without a relative fibrancy condition. -/
theorem raw_counterexample (endpointWeak : test.weak lower.{u}) :
    (Mono lower.{u} ∧ test.weak lower.{u}) ∧
    ¬ test.weak guardChange.{u} ∧ ¬ test.weak tableChange.{u} :=
  ⟨⟨lower_mono, endpointWeak⟩,
    fun weak => oldGuard_empty (detect guardChange weak newGuard_nonempty),
    fun weak => oldTable_empty (detect tableChange weak newTable_nonempty)⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixRawTestFibrancyObstruction
