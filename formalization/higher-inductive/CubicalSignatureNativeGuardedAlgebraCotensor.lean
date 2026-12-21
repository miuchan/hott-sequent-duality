import CubicalSignatureNativeRawCotensor
import CubicalSignatureNativeGuardRelativeAlgebraMaps

namespace NatCubical.Glue.Sections.SignatureNativeGuardedAlgebraCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (post composeCube constantCube sourceOperation targetOperation StrictMaps)
open SignatureNativeRawCotensor (power evaluation name read read_name name_read read_injective)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (action : GuardedAction theory)
  (target : Algebra theory) (rank : Nat)

private abbrev powerOp := name rank target.carrier
  ((post target.operation).apply (action.input.apply.apply (evaluation rank target.carrier)))

private theorem read_pre {X Y : Object A} (lower : Move X Y) (upper : Move Y (power rank target.carrier)) :
    read rank target.carrier (lower.thenDo upper) = (pre lower).apply (read rank target.carrier upper) := rfl

private theorem powerOp_guard : ((theory.includeGuard (power rank target.carrier)).thenDo (powerOp action target rank)) =
    theory.boundary (power rank target.carrier) := by
  apply read_injective rank target.carrier
  rw [read_pre, read_name]
  let evaluate := evaluation rank target.carrier
  have crosses :
      (pre (theory.includeGuard (power rank target.carrier))).apply ((post target.operation).apply (action.input.apply.apply evaluate)) =
      (post target.operation).apply ((pre (theory.includeGuard (power rank target.carrier))).apply (action.input.apply.apply evaluate)) := rfl
  refine crosses.trans ((congrArg (post target.operation).apply (action.include_natural evaluate)).trans ?_)
  exact (Subtype.ext (congrArg (action.guard.apply.apply evaluate).val.thenMap target.agrees)).trans
    (action.boundary_natural evaluate)

/-- Cotensor a guarded algebra by the actual clock cube. Its operation
    is obtained by applying the arity to the entire universal evaluation. -/
def algebra : Algebra theory :=
  ⟨power rank target.carrier, powerOp action target rank, congrArg Subtype.val (powerOp_guard action target rank)⟩

theorem evaluation_strict : (sourceOperation (algebra action target rank) target).apply (evaluation rank target.carrier) =
    (targetOperation action.input (algebra action target rank) target).apply (evaluation rank target.carrier) :=
  read_name rank target.carrier _

theorem read_evaluate {X : Object A} (map : Move X (power rank target.carrier)) :
    (post target.operation).apply (action.input.apply.apply (read rank target.carrier map)) =
      read rank target.carrier ((theory.input.map map).thenDo (algebra action target rank).operation) := by
  change (post target.operation).apply
      (action.input.apply.apply (composeCube (constantCube rank map) (evaluation rank target.carrier))) = _
  rw [action.input.compose, action.input.constant]
  exact (congrArg (pre (theory.input.map map)).apply (read_name rank target.carrier _)).symm.trans
    (read_pre target rank (theory.input.map map) (powerOp action target rank)).symm

variable (source : Algebra theory)

theorem preserves_iff (map : Move source.carrier (power rank target.carrier)) :
    Preserves theory source (algebra action target rank) map ↔
      (sourceOperation source target).apply (read rank target.carrier map) =
        (targetOperation action.input source target).apply (read rank target.carrier map) := by
  change Preserves theory source (algebra action target rank) map ↔
    (sourceOperation source target).apply (read rank target.carrier map) =
      (post target.operation).apply (action.input.apply.apply (read rank target.carrier map))
  rw [read_evaluate action target rank map]
  change (source.operation.val.thenMap map.val =
      ((theory.input.map map).thenDo (algebra action target rank).operation).val) ↔ _
  have old : (sourceOperation source target).apply (read rank target.carrier map) =
      read rank target.carrier (source.operation.thenDo map) := rfl
  rw [old]
  exact ⟨fun same => congrArg (read rank target.carrier) (Subtype.ext same),
    fun same => congrArg Subtype.val (read_injective rank target.carrier same)⟩

/-- A whole strict algebra cube is the same as an ordinary strict map
    into the cotensored algebra. -/
def nameStrict (cube : (StrictMaps action.input source target).At rank) :
    {map : Move source.carrier (power rank target.carrier) // Preserves theory source (algebra action target rank) map} where
  val := name rank target.carrier cube.val
  property := (preserves_iff action target rank source _).mpr (by rw [read_name]; exact cube.property)

def readStrict (map : {map : Move source.carrier (power rank target.carrier) //
    Preserves theory source (algebra action target rank) map}) : (StrictMaps action.input source target).At rank :=
  ⟨read rank target.carrier map.val, (preserves_iff action target rank source map.val).mp map.property⟩

theorem read_nameStrict (cube : (StrictMaps action.input source target).At rank) :
    readStrict action target rank source (nameStrict action target rank source cube) = cube :=
  Subtype.ext (read_name rank target.carrier cube.val)

theorem name_readStrict (map : {map : Move source.carrier (power rank target.carrier) //
    Preserves theory source (algebra action target rank) map}) :
    nameStrict action target rank source (readStrict action target rank source map) = map :=
  Subtype.ext (name_read rank target.carrier map.val)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedAlgebraCotensor
