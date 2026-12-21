import CubicalSignatureNativeIndexedCompiledAcyclic
import CubicalSignatureNativeCompiledBinaryTableExample
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeOneSidedCompiledTables

open SignatureIdentityCompiler (Context)
open SignatureNativeCompiledTableTower (entry binaryRule binaryTheory binaryFirstChart binaryInput binaryGuard)
open SignatureNativeCompiledBinaryTableExample (model vertex)
open SignatureNativeCompiledAttachmentTower (rawSeed rawCell rawInclusion)
open SignatureNativeIndexedCompiledRules (joined)
open SignatureNativeIndexedCompiledTower (chart complete originalInput)
open SignatureNativeIndexedCompiledAcyclic (namedSeed namedAttachment IsWeakIso units_weak units_mono)
open SignatureNativePrefixBinaryRawTable (Cartesian input_continuous guard_continuous preserves)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativeIndexedGuardedOperations (WeakCoproducts)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePathInputRule (Clock)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativeGuardedCellFilling (inclusion)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

abbrev Label := ULift.{1} Bool
abbrev lower := single.{0} false

abbrev rules (_ : Label) := binaryRule lower
abbrev theories (_ : Label) := binaryTheory lower
abbrev charts (_ : Label) := binaryFirstChart lower model

private abbrev seed := rawSeed (entry := entry) model
private abbrev pair := Product seed.total seed.total

private def swap (S T : Context.{0}) : Iso (Product S T) (Product T S) :=
  ⟨⟨fun point => (point.2, point.1), fun _ _ => rfl⟩,
    ⟨fun point => (point.2, point.1), fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- The input of the actual compiled rule retains both independently
    chosen slots. Weakness of its guard is exactly testable on the
    single written clock face after taking the fixed product. -/
theorem guard_weak {test : Tests.{0}} (cartesian : Cartesian test)
    (clockWeak : test.weak (inclusion lower)) : test.weak (rawInclusion (binaryRule lower) model).val := by
  let insertClock := tensor (Map.identityMap pair) (inclusion lower)
  have clockProductWeak : test.weak insertClock :=
    cartesian.charts insertClock _ (swap _ _) (swap _ _) rfl (cartesian.fixed _ pair clockWeak)
  exact cartesian.charts _ insertClock (binaryGuard lower model) (binaryInput lower model)
    (Map.equal_of_apply_eq fun _ => rfl) clockProductWeak

/-- An upper-clock cell carries two distinct values at an unguarded
    clock. The first attachment adds it to the original seeded carrier. -/
def upperInput : (rawCell (binaryRule lower) model).total.At 0 :=
  (binaryInput lower model).backward.apply ((vertex false, vertex true), ⟨endPosition true⟩)

theorem upper_not_in_seed (i : Label) (old : model.total.family.total.At 0) :
    (SignatureNativePrefixGuardedCellAttachment.oldLeg (joined rules) model).apply old ≠
      (SignatureNativePrefixGuardedCellAttachment.newLeg (joined rules) model).apply
        ((originalInput rules model i).val.apply upperInput) := by
  intro meets
  obtain ⟨point, intoCell, _⟩ :=
    (SignatureNativePrefixGuardedCellAttachment.old_meets_new (joined rules) model old _).mp meets
  obtain ⟨⟨j, input⟩, onGuard⟩ := point
  change (⟨j, input⟩ : (rawCell (joined rules) model).total.At 0) = ⟨i, upperInput⟩ at intoCell
  have label : j = i := congrArg Sigma.fst intoCell
  subst j
  have equal : input = upperInput := eq_of_heq (Sigma.mk.inj intoCell).2
  subst input
  have seen : (binaryInput lower model).forward.apply upperInput =
      ((vertex false, vertex true), ⟨endPosition true⟩) :=
    (binaryInput lower model).forward_backward _
  have face : lower.Holds ((binaryInput lower model).forward.apply upperInput).2 := onGuard
  have clockEq : ((binaryInput lower model).forward.apply upperInput).2 = (⟨endPosition true⟩ : Clock.{0}.At 0) :=
    congrArg (fun value : (Product pair Clock.{0}).At 0 => value.2) seen
  have faceAtUpper : lower.Holds (⟨endPosition true⟩ : Clock.{0}.At 0) :=
    Eq.mp (congrArg lower.Holds clockEq) face
  have same := (single_holds false _).mp faceAtUpper
  exact Bool.noConfusion ((readSign_end true).symm.trans ((congrArg readSign same).trans (readSign_end false)))

variable {O : OrdinalShape.{0}} {start : O.Index}
  (noLast : ∀ a, ∃ b, O.before a b) (least : ∀ a, O.atOrBefore start a)

def completed :=
  complete rules model theories charts start noLast (fun _ {_} system => input_continuous lower system)
    (fun _ {_} system => guard_continuous lower system)

/-- Both literal units for the two-label one-sided binary tower are
    monic weak maps under the test laws and the signed endpoint axiom. -/
theorem two_units {test : Tests.{0}} (laws : WeakLaws test.weak) (isoWeak : IsWeakIso test.weak)
    (coproducts : WeakCoproducts test.weak) (cartesian : Cartesian test)
    (clockWeak : test.weak (inclusion lower)) :
    let old := namedSeed rules model theories charts least (completed (start := start) noLast)
    let first := namedAttachment rules model theories charts least (completed (start := start) noLast)
    (Mono old.val ∧ test.weak old.val) ∧ (Mono first.val ∧ test.weak first.val) := by
  have mono := units_mono rules model theories charts least (completed (start := start) noLast)
  have weak := units_weak rules model theories charts least (completed (start := start) noLast) laws isoWeak coproducts
    (fun _ => preserves lower cartesian) (fun _ => guard_weak cartesian clockWeak)
  exact ⟨⟨mono.1, weak.1⟩, ⟨mono.2, weak.2⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeOneSidedCompiledTables
