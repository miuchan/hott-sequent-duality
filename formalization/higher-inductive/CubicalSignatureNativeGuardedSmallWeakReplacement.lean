import CubicalSignatureNativeSaturatedGuardedCells
import CubicalSignatureNativeVariableBaseAttachmentLifting
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeGuardedSmallWeakReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue seedOver index fits oldLeg newLeg guard_mono sourceRead)
open SignatureNativeSaturatedGuardedCells (raw)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativePrefixRecursiveCellAcyclic (IsPushout)
open SignatureNativeRelativeKanBoxAlgebras (algebra fromKan)
open SignatureNativeRelativeKanCompletion (free seedUnit seedUnit_weak lift lift_seed)
open SignatureNativeGuardedCellCorners (fixedRequest)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion) (X : C.Obj)
  {test : Tests.{u}} (lifting : TestLifting test)
  (weakGuard : test.weak (includeGuard rule X)) (fibrant : test.relative (seedOver (entry := entry) X))

include lifting weakGuard fibrant in
private theorem extension_exists : ∃ value : Map (rule.input.space X) (entry.family X).family.total,
    (includeGuard rule X).thenMap value = guardValue rule X ∧ value.thenMap (seedOver (entry := entry) X) = index rule X :=
  (lifting.relative_iff _).mp fibrant (includeGuard rule X) (guard_mono rule X) weakGuard
    (guardValue rule X) (index rule X) (fits rule X)

/-- For a weak original guard, interpret its constructor in the original
small result family over the same old model. The input may be inhabited. -/
def installed : Model rule where
  old := X
  value := Classical.choose (extension_exists rule X lifting weakGuard fibrant)
  over := (Classical.choose_spec (extension_exists rule X lifting weakGuard fibrant)).2
  onBoundary := (Classical.choose_spec (extension_exists rule X lifting weakGuard fibrant)).1

/-- The possible whole guarded sections of the original small family
are contractible under the ambient Cartesian lifting law. -/
def sectionContraction (cartesian : CartesianUnion test) :=
  SignatureNativeVariableBaseAttachmentLifting.contract (includeGuard rule X) (seedOver (entry := entry) X)
    lifting cartesian (guard_mono rule X) weakGuard fibrant
    (fixedRequest (rule.originalArity.face X) (seedOver (entry := entry) X) (index rule X) (guardValue rule X) (fits rule X))

private abbrev smallTarget : Object (D.space X) := ⟨(entry.family X).family.total, seedOver (entry := entry) X⟩

private abbrev chosenTarget := algebra (fromKan (X := smallTarget (entry := entry) X) (entry.family X).kan)

def rawToSmall : Move (raw rule X) (smallTarget (entry := entry) X) :=
  let checked := sourceRead rule (installed rule X lifting weakGuard fibrant)
  ⟨checked.value, Map.equal_of_apply_eq checked.over⟩

theorem rawToSmall_seed : (oldLeg rule X).thenMap (rawToSmall rule X lifting weakGuard fibrant).val = Map.identityMap _ := rfl

theorem rawToSmall_cell : (newLeg rule X).thenMap (rawToSmall rule X lifting weakGuard fibrant).val =
    (installed rule X lifting weakGuard fibrant).value := rfl

theorem rawToSmall_weak (clock : Laws test) (laws : WeakLaws (fun {_ _} map => test.weak map)) :
    test.weak (rawToSmall rule X lifting weakGuard fibrant).val := by
  have oldWeak : test.weak (oldLeg rule X) :=
    laws.step.pushout (IsPushout.literal (includeGuard rule X) (guardValue rule X)) (guard_mono rule X) weakGuard
  exact laws.step.cancelLeft _ _ oldWeak
    ((rawToSmall_seed rule X lifting weakGuard fibrant).symm ▸ clock.identity (entry.family X).family.total)

/-- Evaluate the ambient chosen-filler completion into an actual small
guarded model, preserving both original attachment legs. -/
def completedToSmall : Move (free (raw rule X)).carrier (smallTarget (entry := entry) X) :=
  lift (raw rule X) (target := chosenTarget (entry := entry) X) (rawToSmall rule X lifting weakGuard fibrant)

theorem completedToSmall_raw : (seedUnit (raw rule X)).val.thenMap (completedToSmall rule X lifting weakGuard fibrant).val =
    (rawToSmall rule X lifting weakGuard fibrant).val :=
  lift_seed (raw rule X) (target := chosenTarget (entry := entry) X) (rawToSmall rule X lifting weakGuard fibrant)

theorem completedToSmall_weak (clock : Laws test) (laws : WeakLaws (fun {_ _} map => test.weak map)) :
    test.weak (completedToSmall rule X lifting weakGuard fibrant).val :=
  laws.step.cancelLeft _ _ (seedUnit_weak clock laws (raw rule X))
    ((completedToSmall_raw rule X lifting weakGuard fibrant).symm ▸ rawToSmall_weak rule X lifting weakGuard fibrant clock laws)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedSmallWeakReplacement
