import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativeRelativeKanCompletionBaseChange
import CubicalSignatureNativeKanLeftFrobenius

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanSmallBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit nativeSeedUnit_over nativeSeedUnit_mono nativeSeedUnit_weak)
open SignatureNativeRelativeKanBoxBaseChange (pullback pullbackMove)
open SignatureNativeRelativeKanCompletionBaseChange (iso_weak pullbackMove_weak)
open SignatureNativeRelativeKanBoxAlgebras (algebra fromKan)
open SignatureNativeRelativeKanCompletion (free seedUnit seedUnit_weak lift lift_seed)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A B : Context.{u}} (change : Map A B)

private def object (F : Fibrant.{u+1,u} B) : Object B := ⟨F.family.total, F.family.projection⟩

section Chart

variable (F : Fibrant.{u+1,u} B)

private abbrev liftAt := F.family.reindexLift change
private abbrev readOld := (F.family.reindexFamilyMap change).value

private def nameNative : Map (pullback change (object F)).total (F.reindex change).family.total :=
  liftMap (liftAt change F) (F.family.projection.pullbackProjection change)
    (F.family.projection.pullbackForget change) (fun point => point.property)

private def forgetNative : Map (F.reindex change).family.total (pullback change (object F)).total :=
  ⟨fun point => ⟨(point.1, (readOld change F).apply point), (F.family.reindexFamilyMap change).over point⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((readOld change F).natural point sub))⟩

private def reindexIso : Iso (pullback change (object F)).total (F.reindex change).family.total where
  forward := nameNative change F
  backward := forgetNative change F
  backward_forward point := Subtype.ext (Prod.ext ((liftAt change F).lift_parameter _ _ point.property)
    ((liftAt change F).lift_value _ _ point.property))
  forward_backward point := (liftAt change F).ext
    ((liftAt change F).lift_parameter _ _ ((F.family.reindexFamilyMap change).over point))
    ((liftAt change F).lift_value _ _ ((F.family.reindexFamilyMap change).over point))

end Chart

variable (seed : Object B) (smallBase : Small.{u} B) (smallSeed : Small.{u} seed.total)

private abbrev oldNative := nativeModel seed smallBase smallSeed

/-- A small-fibre replacement on the chart remains small-fibred after
    base change, even if the new base itself has large cube types. -/
def family : Fibrant.{u+1,u} A := (oldNative seed smallBase smallSeed).reindex change

private def oldUnit : Move seed (object (oldNative seed smallBase smallSeed)) :=
  ⟨nativeSeedUnit seed smallBase smallSeed, nativeSeedUnit_over seed smallBase smallSeed⟩

def unit : Move (pullback change seed) ⟨(family change seed smallBase smallSeed).family.total,
    (family change seed smallBase smallSeed).family.projection⟩ :=
  ⟨(pullbackMove change (oldUnit seed smallBase smallSeed)).val.thenMap (nameNative change (oldNative seed smallBase smallSeed)),
    Map.equal_of_apply_eq fun point => (liftAt change (oldNative seed smallBase smallSeed)).lift_parameter _ _
      (((pullbackMove change (oldUnit seed smallBase smallSeed)).val.apply point).property)⟩

theorem unit_mono : Mono (unit change seed smallBase smallSeed).val := by
  intro d first next same
  let chart := reindexIso change (oldNative seed smallBase smallSeed)
  let lift := (pullbackMove change (oldUnit seed smallBase smallSeed)).val
  have values : lift.apply first = lift.apply next := (chart.backward_forward (lift.apply first)).symm.trans
    ((congrArg chart.backward.apply same).trans (chart.backward_forward (lift.apply next)))
  exact Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) values)
    (nativeSeedUnit_mono seed smallBase smallSeed (congrArg (fun point => point.val.2) values)))

/-- After base change along an original chosen Kan map, the actual
    small unit has left lifting against every original chosen Kan map. -/
theorem unit_left_lifts (relative : Kan Cofibrations.original change) :
    SignatureNativeKanLeftLifting.Lifts (unit change seed smallBase smallSeed).val :=
  SignatureNativeKanLeftLifting.comp
    (SignatureNativeKanLeftFrobenius.changeSlice change (oldUnit seed smallBase smallSeed)
      (SignatureNativeKanLeftLifting.nativeCompletion seed smallBase smallSeed) relative)
    (SignatureNativeKanLeftFrobenius.of_iso (reindexIso change (oldNative seed smallBase smallSeed)))

variable {test : Tests.{u}} (clock : Laws test) (proper : RightProper test)
  (laws : WeakLaws (fun {_ _} map => test.weak map)) (relative : test.relative change)

include clock proper laws relative in
/-- Pulling back a small completion along a test fibration gives a
    monic weak unit into a native small family over the changed base. -/
theorem unit_weak : test.weak (unit change seed smallBase smallSeed).val :=
  proper.compose _ _ (pullbackMove_weak change (oldUnit seed smallBase smallSeed) clock proper relative
    (nativeSeedUnit_weak clock laws seed smallBase smallSeed))
    (iso_weak clock (reindexIso change (oldNative seed smallBase smallSeed)))

private abbrev chosenTarget := algebra
  (fromKan (X := object (family change seed smallBase smallSeed)) (family change seed smallBase smallSeed).kan)

def compare : Move (free (pullback change seed)).carrier (chosenTarget change seed smallBase smallSeed).carrier :=
  lift (pullback change seed) (target := chosenTarget change seed smallBase smallSeed) (unit change seed smallBase smallSeed)

theorem compare_seed : (seedUnit (pullback change seed)).val.thenMap (compare change seed smallBase smallSeed).val =
    (unit change seed smallBase smallSeed).val :=
  lift_seed (pullback change seed) (target := chosenTarget change seed smallBase smallSeed) (unit change seed smallBase smallSeed)

include clock proper laws relative in
/-- The reindexed small model represents the completed pulled-back source
    by a weak map retaining the original seed and chosen whole fillers. -/
theorem compare_weak : test.weak (compare change seed smallBase smallSeed).val :=
  laws.step.cancelLeft _ _ (seedUnit_weak clock laws (pullback change seed))
    ((compare_seed change seed smallBase smallSeed).symm ▸ unit_weak change seed smallBase smallSeed clock proper laws relative)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanSmallBaseChange
