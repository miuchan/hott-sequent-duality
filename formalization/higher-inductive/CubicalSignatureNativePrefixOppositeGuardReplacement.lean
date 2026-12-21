import CubicalSignatureNativePrefixDerivedArityReplacement
import CubicalSignatureNativePrefixRawTestFibrancyObstruction

namespace NatCubical.Glue.Sections.SignatureNativePrefixOppositeGuardReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDerivedArityReplacement (Factor)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixRawTestFibrancyObstruction (UnitSpace lower lower_mono forgetClock)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (endPosition_restrict)
open SignatureNativeGuardedCellFilling (support pullFace)
open SignatureNativeArityMotionTables (Tables)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {test : Tests.{u}}

/-- The raw opposite-end counterexample already has a literal
    replacement in its fixed interval slice. The replacement projects
    by the identity, regardless of fibrancy of the interval itself. -/
def replacement (lifting : TestLifting test) (endpointWeak : test.weak lower.{u}) : Factor test lower.{u} where
  middle := Clock
  unit := lower
  project := Map.identityMap Clock
  reads := rfl
  mono := lower_mono
  weak := endpointWeak
  fibrant := (lifting.relative_iff _).mpr fun {_ _} _ _ _ _ target square => ⟨target, square.symm, rfl⟩

abbrev ReplacedGuard := (support (pullFace (single true) (Map.identityMap Clock.{u}))).context

private def chosenPoint : Map UnitSpace.{u} ReplacedGuard.{u} where
  apply _ := ⟨⟨endPosition true⟩, (single_holds.{u} true _).mpr rfl⟩
  natural _ sub := Subtype.ext (congrArg ULift.up (endPosition_restrict true sub))

/-- Evaluating the same written upper guard on the actual replacement
    gives the terminal presheaf with its original signed clock. -/
def guardIso : Iso ReplacedGuard.{u} UnitSpace.{u} where
  forward := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  backward := chosenPoint
  backward_forward point := Subtype.ext (congrArg ULift.up ((single_holds true point.val).mp point.property).symm)
  forward_backward point := by cases point; rfl

abbrev ReplacedTable := Tables forgetClock (Map.identityMap Clock.{u})

private def chosenTable : Map UnitSpace.{u} ReplacedTable.{u} where
  apply _ := ⟨PUnit.unit, {
    apply := fun _ slot _ => slot
    atArgument := fun _ _ _ => rfl
    natural := fun _ _ _ _ _ => rfl
    congruent := fun _ _ _ _ => rfl }⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun _ _ _ => rfl))

/-- The corresponding full table over the literal interval has one
    section: each generalized slot reads itself. -/
def tableIso : Iso ReplacedTable.{u} UnitSpace.{u} where
  forward := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  backward := chosenTable
  backward_forward point := by
    let same : PUnit.unit = point.1 := by cases point.1; rfl
    refine Sigma.ext same (DependentProduct.Section.dependent_ext same ?_)
    intro d sub slot _ named
    exact (point.2.atArgument sub slot named).symm
  forward_backward point := by cases point; rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixOppositeGuardReplacement
