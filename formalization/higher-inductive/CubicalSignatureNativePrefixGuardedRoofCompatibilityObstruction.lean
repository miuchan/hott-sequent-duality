import CubicalSignatureNativePrefixCartesianGuardedRoofs
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofCompatibilityObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints
  (Rule Model EarlierRoof GuardedRoof Apex forgetRoof jointMap chosenStrictRoof chosenStrictRoof_earlier compileBoundary)
open SignatureNativePrefixCartesianEndpoints (matchingUniform)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixResolutionDescent (Guard finite)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Identity

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (X : old.models.Obj)

/-- The strict guarded values over one chosen earlier model. -/
structure CellAt where
  value : Map (rule.input.space X) (entry.family X).family.total
  index : value.thenMap (entry.family X).family.projection = rule.result.map X
  boundary : (rule.includeGuard.map X).thenMap value = rule.boundary.map X

namespace CellAt

variable {rule X} (value : CellAt rule X)

def model : Model rule := ⟨X, value.value, value.index, value.boundary⟩

end CellAt

variable {rule X} (source target : CellAt rule X)

/-- The original roof is the same identity on both legs. -/
def identityRoof : EarlierRoof source.model target.model :=
  ⟨X, old.models.id X, old.models.id X, old.identityMarked X⟩

/-- A strict lift of the identity roof exists exactly on the diagonal of
    the actual guarded values. Cartesian and uniform single-leg maps do
    not alter this equality test. -/
theorem identity_lifts_iff :
    Nonempty {roof : GuardedRoof source.model target.model //
      forgetRoof source.model target.model roof = identityRoof source target} ↔ source.value = target.value := by
  constructor
  · rintro ⟨⟨roof, exactRoof⟩⟩
    let apex : Apex source.model target.model (identityRoof source target) := exactRoof ▸ Apex.fromStrict roof
    have left : apex.value = source.value :=
      (congrArg apex.value.thenMap (entry.map_id X)).symm.trans
        (apex.left.trans (congrArg (fun map => map.thenMap source.value) (rule.input.change_id X)))
    have right : apex.value = target.value :=
      (congrArg apex.value.thenMap (entry.map_id X)).symm.trans
        (apex.right.trans (congrArg (fun map => map.thenMap target.value) (rule.input.change_id X)))
    exact left.symm.trans right
  · intro same
    let apex : Apex source.model target.model (identityRoof source target) := {
      value := source.value
      index := source.index
      boundary := source.boundary
      left := (congrArg source.value.thenMap (entry.map_id X)).trans
        (congrArg (fun map => map.thenMap source.value) (rule.input.change_id X)).symm
      right := (congrArg source.value.thenMap (entry.map_id X)).trans
        (same.trans (congrArg (fun map => map.thenMap target.value) (rule.input.change_id X)).symm) }
    exact ⟨⟨apex.strictRoof, apex.strictRoof_earlier⟩⟩

end Identity

section Example

private abbrev Base : Context.{0} := onePoint.{1}
private abbrev old := Prefix.native Base
private abbrev shape := external old.paths Base
private def unit : Map Base PresheafNat.terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private abbrev family := PresheafNat.fibrantNat.reindex unit
private abbrev display : Endpoint shape := fixed family

private def movement : Motions display where
  value _ := constant family.family.total
  projects _ := Map.equal_of_apply_eq fun point => (family.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint _ false
  upper _ := constant_endpoint _ true
  graph _ := rfl

private def rule : Rule display movement :=
  compileBoundary (entry := display) (motion := movement) (Morphism.id shape) (Morphism.id shape)
    (finite ([] : List (Guard Base))) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

private abbrev X := old.terminal.obj

/-- Two actual point-constructor values in the fixed small Nat family. -/
def numeral (n : Nat) : CellAt rule X where
  value := ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩
  index := rfl
  boundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

abbrev impossibleRoof := identityRoof (numeral 0) (numeral 1)

theorem no_strict_lift :
    ¬ Nonempty {roof : GuardedRoof (numeral 0).model (numeral 1).model //
      forgetRoof (numeral 0).model (numeral 1).model roof = impossibleRoof} := by
  intro found
  have same := (identity_lifts_iff (numeral 0) (numeral 1)).mp found
  exact Nat.noConfusion (congrArg (fun (map : Map Base family.family.total) => (map.apply (d := 0) PUnit.unit).2) same)

/-- The obstruction remains when each separate matching map has the
    original uniform lift, because the two desired values differ. -/
def each_leg_uniform :
    UniformFillers (over := SignatureNativePrefixGuardedEndpoints.legMap (numeral 0).model impossibleRoof.left)
      Cofibrations.original ×
    UniformFillers (over := SignatureNativePrefixGuardedEndpoints.legMap (numeral 1).model impossibleRoof.right)
      Cofibrations.original :=
  ⟨matchingUniform display _ (FamilyMap.identityLift family.family.projection),
    matchingUniform display _ (FamilyMap.identityLift family.family.projection)⟩

theorem no_joint_uniform :
    ¬ Nonempty (UniformFillers (over := jointMap (numeral 0).model (numeral 1).model impossibleRoof)
      Cofibrations.original) := by
  rintro ⟨uniform⟩
  exact no_strict_lift ⟨⟨chosenStrictRoof (numeral 0).model (numeral 1).model impossibleRoof uniform,
    chosenStrictRoof_earlier (numeral 0).model (numeral 1).model impossibleRoof uniform⟩⟩

end Example

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofCompatibilityObstruction
