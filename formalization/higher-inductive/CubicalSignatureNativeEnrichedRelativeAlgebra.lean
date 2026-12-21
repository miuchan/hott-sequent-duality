import CubicalSignatureNativeGuardedAlgebraCotensor
import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativeEnrichedRelativeAlgebra

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Move Signature Stage StageMap Algebra Preserves)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps post)
open SignatureNativeRawCotensor (power name read read_name name_read read_then read_injective)
open SignatureNativeGuardedAlgebraCotensor (algebra nameStrict readStrict read_evaluate read_nameStrict name_readStrict)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (action : GuardedAction theory)
  (base : Stage theory) (target : Algebra theory)

/-- An entire target cube on a partial algebra, with the initial
    seed and the already installed operation both retained. -/
structure StageCube (d : Nat) where
  before : (Space base.before.project target.carrier.project).At d
  after : (Space base.after.project target.carrier.project).At d
  seed : (pre base.inclusion).apply after = before
  operations : (pre base.operation).apply after = (post target.operation).apply (action.input.apply.apply before)

namespace StageCube

variable {action base target} {d : Nat} (cube : StageCube action base target d)

theorem ext {first next : StageCube action base target d}
    (before : first.before = next.before) (after : first.after = next.after) : first = next := by
  cases first
  cases next
  cases before
  cases after
  rfl

def pull {e : Nat} (sub : CubeSub d e) : StageCube action base target e where
  before := (Space base.before.project target.carrier.project).restrict cube.before sub
  after := (Space base.after.project target.carrier.project).restrict cube.after sub
  seed := ((pre base.inclusion).natural cube.after sub).symm.trans
    (congrArg (fun map => (Space base.before.project target.carrier.project).restrict map sub) cube.seed)
  operations := ((pre base.operation).natural cube.after sub).symm.trans
    ((congrArg (fun map => (Space (theory.input.obj base.before).project target.carrier.project).restrict map sub) cube.operations).trans
      ((action.input.apply.thenMap (post target.operation)).natural cube.before sub))

end StageCube

def StageMaps : Context.{u} where
  At := StageCube action base target
  restrict data sub := data.pull sub
  identity data := StageCube.ext ((Space base.before.project target.carrier.project).identity data.before)
    ((Space base.after.project target.carrier.project).identity data.after)
  compose data first next := StageCube.ext ((Space base.before.project target.carrier.project).compose data.before first next)
    ((Space base.after.project target.carrier.project).compose data.after first next)
  congruent {_ _} data {_ _} same := StageCube.ext ((Space base.before.project target.carrier.project).congruent data.before same)
    ((Space base.after.project target.carrier.project).congruent data.after same)

private theorem seed_cotensor {d : Nat} (cube : StageCube action base target d) :
    base.inclusion.thenDo (name d target.carrier cube.after) = name d target.carrier cube.before := by
  apply read_injective d target.carrier
  rw [read_then, read_name, read_name]
  exact cube.seed

private theorem operation_cotensor {d : Nat} (cube : StageCube action base target d) :
    base.operation.thenDo (name d target.carrier cube.after) =
      (algebra action target d).evaluate (name d target.carrier cube.before) := by
  apply read_injective d target.carrier
  rw [read_then, read_name]
  exact cube.operations.trans ((congrArg (fun value => (post target.operation).apply (action.input.apply.apply value))
      (read_name d target.carrier cube.before)).symm.trans
    (read_evaluate action target d (name d target.carrier cube.before)))

def nameStage {d : Nat} (cube : StageCube action base target d) : StageMap theory base (algebra action target d) :=
  ⟨name d target.carrier cube.before, name d target.carrier cube.after,
    congrArg Subtype.val (seed_cotensor action base target cube), congrArg Subtype.val (operation_cotensor action base target cube)⟩

def readStage {d : Nat} (map : StageMap theory base (algebra action target d)) : StageCube action base target d where
  before := read d target.carrier map.before
  after := read d target.carrier map.after
  seed := (read_then d target.carrier base.inclusion map.after).symm.trans (congrArg (read d target.carrier) (Subtype.ext map.onSeed))
  operations := (read_then d target.carrier base.operation map.after).symm.trans
    ((congrArg (read d target.carrier) (Subtype.ext map.onOperations)).trans (read_evaluate action target d map.before).symm)

theorem read_nameStage {d : Nat} (cube : StageCube action base target d) :
    readStage action base target (nameStage action base target cube) = cube :=
  StageCube.ext (read_name d target.carrier cube.before) (read_name d target.carrier cube.after)

private theorem stageMap_ext {d : Nat} {first next : StageMap theory base (algebra action target d)}
    (before : first.before = next.before) (after : first.after = next.after) : first = next := by
  cases first
  cases next
  cases before
  cases after
  rfl

theorem name_readStage {d : Nat} (map : StageMap theory base (algebra action target d)) :
    nameStage action base target (readStage action base target map) = map :=
  stageMap_ext action base target (name_read d target.carrier map.before) (name_read d target.carrier map.after)

section Completion

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (FromStage.history (O := O) theory base start).Complete)

private abbrev original := FromStage.Relative.baseMap least complete

private def stageOfNamed {d : Nat} {map : Move complete.algebra.carrier (algebra action target d).carrier}
    (strict : Preserves theory complete.algebra (algebra action target d) map) : StageMap theory base (algebra action target d) where
  before := (original base least complete).before.thenDo map
  after := (original base least complete).after.thenDo map
  onSeed := congrArg (fun f => f.thenMap map.val) (original base least complete).onSeed
  onOperations := (congrArg (fun f => f.thenMap map.val) (original base least complete).onOperations).trans
    ((congrArg (theory.input.map (original base least complete).before).val.thenMap strict).trans
      (congrArg (fun f => f.thenMap (algebra action target d).operation.val)
        (theory.input.map_comp_val (original base least complete).before map)).symm)

private def restrictCube {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) : StageCube action base target d :=
  readStage action base target (stageOfNamed action base target least complete (nameStrict action target d complete.algebra cube).property)

private theorem restrict_before {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) :
    (restrictCube action base target least complete cube).before = (pre (original base least complete).before).apply cube.val :=
  (read_then d target.carrier _ _).trans (congrArg (pre (original base least complete).before).apply (read_name d target.carrier cube.val))

private theorem restrict_after {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) :
    (restrictCube action base target least complete cube).after = (pre (original base least complete).after).apply cube.val :=
  (read_then d target.carrier _ _).trans (congrArg (pre (original base least complete).after).apply (read_name d target.carrier cube.val))

def restriction : Map (StrictMaps action.input complete.algebra target) (StageMaps action base target) where
  apply := restrictCube action base target least complete
  natural cube sub := StageCube.ext
    ((congrArg (fun f => (Space base.before.project target.carrier.project).restrict f sub)
      (restrict_before action base target least complete cube)).trans
      (((pre (original base least complete).before).natural cube.val sub).trans
        (restrict_before action base target least complete ((StrictMaps action.input complete.algebra target).restrict cube sub)).symm))
    ((congrArg (fun f => (Space base.after.project target.carrier.project).restrict f sub)
      (restrict_after action base target least complete cube)).trans
      (((pre (original base least complete).after).natural cube.val sub).trans
        (restrict_after action base target least complete ((StrictMaps action.input complete.algebra target).restrict cube sub)).symm))

private def extendNamed {d : Nat} (cube : StageCube action base target d) :=
  let named := nameStage action base target cube
  (⟨FromStage.Relative.extend least complete named, FromStage.Relative.extend_preserves least complete named⟩ :
    {map : Move complete.algebra.carrier (algebra action target d).carrier // Preserves theory complete.algebra (algebra action target d) map})

def extendCube {d : Nat} (cube : StageCube action base target d) : (StrictMaps action.input complete.algebra target).At d :=
  readStrict action target d complete.algebra (extendNamed action base target least complete cube)

theorem restrict_extend {d : Nat} (cube : StageCube action base target d) :
    (restriction action base target least complete).apply (extendCube action base target least complete cube) = cube := by
  let ext := extendNamed action base target least complete cube
  let named := nameStage action base target cube
  have compared : nameStrict action target d complete.algebra (extendCube action base target least complete cube) = ext :=
    name_readStrict action target d complete.algebra ext
  have before : (original base least complete).before.thenDo ext.val = named.before :=
    Subtype.ext (FromStage.Relative.extend_before least complete named)
  have after : (original base least complete).after.thenDo ext.val = named.after :=
    Subtype.ext (FromStage.Relative.extend_after least complete named)
  apply StageCube.ext
  · change read d target.carrier ((original base least complete).before.thenDo
      (nameStrict action target d complete.algebra (extendCube action base target least complete cube)).val) = cube.before
    exact (congrArg (fun f => read d target.carrier ((original base least complete).before.thenDo f.val)) compared).trans
      ((congrArg (read d target.carrier) before).trans (read_name d target.carrier cube.before))
  · change read d target.carrier ((original base least complete).after.thenDo
      (nameStrict action target d complete.algebra (extendCube action base target least complete cube)).val) = cube.after
    exact (congrArg (fun f => read d target.carrier ((original base least complete).after.thenDo f.val)) compared).trans
      ((congrArg (read d target.carrier) after).trans (read_name d target.carrier cube.after))

theorem extend_restrict {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) :
    extendCube action base target least complete ((restriction action base target least complete).apply cube) = cube := by
  let named := nameStrict action target d complete.algebra cube
  have initial : nameStage action base target ((restriction action base target least complete).apply cube) =
      stageOfNamed action base target least complete named.property :=
    name_readStage action base target _
  let given := nameStage action base target ((restriction action base target least complete).apply cube)
  have onAfter : (original base least complete).after.val.thenMap named.val.val = given.after.val :=
    congrArg (fun map => map.after.val) initial.symm
  have same := (FromStage.Relative.extend_unique least complete given named.val named.property onAfter).symm
  exact (congrArg (readStrict action target d complete.algebra) (Subtype.ext same)).trans
    (read_nameStrict action target d complete.algebra cube)

/-- Restriction of whole strict algebra maps from the completed tower
    to the actual base stage is an isomorphism of mapping presheaves. -/
def iso : Iso (StrictMaps action.input complete.algebra target) (StageMaps action base target) where
  forward := restriction action base target least complete
  backward := ⟨extendCube action base target least complete, fun cube sub => by
    let first := (StrictMaps action.input complete.algebra target).restrict (extendCube action base target least complete cube) sub
    have same : (restriction action base target least complete).apply first = (StageMaps action base target).restrict cube sub :=
      ((restriction action base target least complete).natural _ sub).symm.trans
        (congrArg (fun data => (StageMaps action base target).restrict data sub) (restrict_extend action base target least complete cube))
    exact (extend_restrict action base target least complete first).symm.trans
      (congrArg (extendCube action base target least complete) same)⟩
  backward_forward := extend_restrict action base target least complete
  forward_backward := restrict_extend action base target least complete

end Completion
end
end NatCubical.Glue.Sections.SignatureNativeEnrichedRelativeAlgebra
