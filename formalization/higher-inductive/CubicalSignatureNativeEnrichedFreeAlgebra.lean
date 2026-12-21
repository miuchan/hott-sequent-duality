import CubicalSignatureNativeGuardedAlgebraCotensor
import CubicalSignatureNativePrefixOrdinalCellEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeEnrichedFreeAlgebra

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves first)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps forget post compose nameConstant Arrow compose_restrict)
open SignatureNativeRawCotensor (name read read_then read_name name_read read_injective)
open SignatureNativeGuardedAlgebraCotensor (algebra nameStrict readStrict name_readStrict read_nameStrict)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (seed : Object A)

/-- The ordinary free adjunction, with the original named unit. -/
structure FreePresentation (theory : Signature A) (seed : Object A) where
  free : Algebra theory
  unit : Move seed free.carrier
  extend : ∀ target : Algebra theory, Move seed target.carrier → Move free.carrier target.carrier
  preserves : ∀ target map, Preserves theory free target (extend target map)
  reads : ∀ target map, unit.val.thenMap (extend target map).val = map.val
  unique : ∀ target map candidate, Preserves theory free target candidate →
    unit.val.thenMap candidate.val = map.val → candidate = extend target map

variable {seed} (data : FreePresentation theory seed) (action : GuardedAction theory) (target : Algebra theory)

def restriction : Map (StrictMaps action.input data.free target) (Space seed.project target.carrier.project) :=
  (forget action.input data.free target).thenMap (pre data.unit)

private def mapsIntoPower {d : Nat} (cube : (Space seed.project target.carrier.project).At d) :=
  let atPower := algebra action target d
  let incoming := name d target.carrier cube
  (⟨data.extend atPower incoming, data.preserves atPower incoming⟩ :
    {map : Move data.free.carrier atPower.carrier // Preserves theory data.free atPower map})

/-- Extend an actual generalized seed cube using the same free object,
    evaluating in the cotensored target algebra. -/
def extendCube {d : Nat} (cube : (Space seed.project target.carrier.project).At d) :
    (StrictMaps action.input data.free target).At d :=
  readStrict action target d data.free (mapsIntoPower data action target cube)

theorem restrict_extend {d : Nat} (cube : (Space seed.project target.carrier.project).At d) :
    (restriction data action target).apply (extendCube data action target cube) = cube := by
  let map := (mapsIntoPower data action target cube).val
  have comp : data.unit.thenDo map = name d target.carrier cube := Subtype.ext (data.reads _ _)
  change (pre data.unit).apply (read d target.carrier map) = cube
  exact (read_then d target.carrier data.unit map).symm.trans
    ((congrArg (read d target.carrier) comp).trans (read_name d target.carrier cube))

theorem extend_restrict {d : Nat} (cube : (StrictMaps action.input data.free target).At d) :
    extendCube data action target ((restriction data action target).apply cube) = cube := by
  let named := nameStrict action target d data.free cube
  let old := (restriction data action target).apply cube
  have comp : data.unit.thenDo named.val = name d target.carrier old := by
    apply read_injective d target.carrier
    exact (read_then d target.carrier data.unit named.val).trans
      ((congrArg (pre data.unit).apply (read_name d target.carrier cube.val)).trans (read_name d target.carrier old).symm)
  have shares : (mapsIntoPower data action target old).val = named.val :=
    (data.unique (algebra action target d) (name d target.carrier old) named.val named.property
      (congrArg Subtype.val comp)).symm
  exact (congrArg (readStrict action target d data.free) (Subtype.ext shares)).trans (read_nameStrict action target d data.free cube)

theorem extend_natural {d e : Nat} (cube : (Space seed.project target.carrier.project).At d) (sub : CubeSub d e) :
    (StrictMaps action.input data.free target).restrict (extendCube data action target cube) sub =
      extendCube data action target ((Space seed.project target.carrier.project).restrict cube sub) := by
  let first := (StrictMaps action.input data.free target).restrict (extendCube data action target cube) sub
  have read : (restriction data action target).apply first = (Space seed.project target.carrier.project).restrict cube sub :=
    ((restriction data action target).natural (extendCube data action target cube) sub).symm.trans
      (congrArg (fun f => (Space seed.project target.carrier.project).restrict f sub) (restrict_extend data action target cube))
  exact (extend_restrict data action target first).symm.trans (congrArg (extendCube data action target) read)

/-- The same free adjunction in every cubical degree, including exact
    naturality of all generalized probe restrictions. -/
def iso : Iso (StrictMaps action.input data.free target) (Space seed.project target.carrier.project) where
  forward := restriction data action target
  backward := ⟨extendCube data action target, extend_natural data action target⟩
  backward_forward := extend_restrict data action target
  forward_backward := restrict_extend data action target

section Naturality

variable {next : Algebra theory} (change : Arrow target next)

/-- Postcompose an entire strict map cube by an ordinary strict arrow. -/
def changeTarget : Map (StrictMaps action.input data.free target) (StrictMaps action.input data.free next) where
  apply {d} cube := compose action.input cube (nameConstant action.input target next d change)
  natural cube sub := compose_restrict action.input cube (nameConstant action.input target next _ change) sub

theorem restriction_target : (changeTarget data action target change).thenMap (restriction data action next) =
    (restriction data action target).thenMap (post change.val) := rfl

variable {smaller : Object A} (other : FreePresentation theory smaller) (move : Move smaller seed)

def onFree : Arrow other.free data.free :=
  ⟨other.extend data.free (move.thenDo data.unit), other.preserves data.free (move.thenDo data.unit)⟩

def changeSeed : Map (StrictMaps action.input data.free target) (StrictMaps action.input other.free target) where
  apply {d} cube := compose action.input (nameConstant action.input other.free data.free d (onFree data other move)) cube
  natural cube sub := compose_restrict action.input (nameConstant action.input other.free data.free _ (onFree data other move)) cube sub

/-- The enriched comparison keeps the actual seed unit and commutes
    strictly with restriction along any earlier seed map. -/
theorem restriction_seed : (changeSeed data action target other move).thenMap (restriction other action target) =
    (restriction data action target).thenMap (pre move) := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e point
  exact congrArg (fun value => cube.val.val.apply (value, point.2))
    (congrArg (fun map => map.apply point.1) (other.reads data.free (move.thenDo data.unit)))

end Naturality

section Ordinal

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history (O := O) theory seed start).Complete)

/-- Use the original completed ordinal tower, without choosing a new
    free algebra or changing its original carrier unit. -/
def ordinal : FreePresentation theory seed where
  free := complete.algebra
  unit := unit least complete
  extend _ incoming := extend least incoming complete
  preserves _ incoming := extend_preserves least incoming complete
  reads _ incoming := extend_seed least incoming complete
  unique _ incoming candidate preserved agrees := extend_unique least incoming complete candidate preserved agrees

def ordinalIso : Iso (StrictMaps action.input complete.algebra target) (Space seed.project target.carrier.project) :=
  iso (ordinal least complete) action target

end Ordinal
end
end NatCubical.Glue.Sections.SignatureNativeEnrichedFreeAlgebra
