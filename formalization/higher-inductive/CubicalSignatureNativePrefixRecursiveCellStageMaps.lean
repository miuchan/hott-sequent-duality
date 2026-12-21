import CubicalSignatureNativePrefixRecursiveCellUniversality

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching (SortCategory)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A}

/-- Monic maps of partial-operation stages preserve both the carrier
    inclusion and the whole operation on the actually available inputs. -/
structure StageArrow (source target : Stage theory) where
  before : Move source.before target.before
  after : Move source.after target.after
  monoBefore : Mono before.val
  monoAfter : Mono after.val
  seedSquare : source.inclusion.val.thenMap after.val = before.val.thenMap target.inclusion.val
  operationSquare : source.operation.val.thenMap after.val =
    (theory.input.map before).val.thenMap target.operation.val

namespace StageArrow

variable {X Y Z : Stage theory}

theorem ext {first next : StageArrow X Y}
    (old : first.before.val = next.before.val) (new : first.after.val = next.after.val) : first = next := by
  cases first
  cases next
  cases Subtype.ext old
  cases Subtype.ext new
  rfl

private theorem mono_id (object : Object A) : Mono (Move.id object).val := fun _ _ _ same => same

private theorem mono_then {X Y Z : Object A} {a : Move X Y} {b : Move Y Z}
    (old : Mono a.val) (new : Mono b.val) : Mono (a.thenDo b).val :=
  fun d _ _ same => old d (new d same)

def id (object : Stage theory) : StageArrow object object where
  before := Move.id object.before
  after := Move.id object.after
  monoBefore := mono_id object.before
  monoAfter := mono_id object.after
  seedSquare := rfl
  operationSquare := (congrArg (fun move : Move (theory.input.obj object.before) (theory.input.obj object.before) =>
    move.val.thenMap object.operation.val) (theory.input.map_id object.before)).symm

def thenDo (first : StageArrow X Y) (next : StageArrow Y Z) : StageArrow X Z where
  before := first.before.thenDo next.before
  after := first.after.thenDo next.after
  monoBefore := mono_then first.monoBefore next.monoBefore
  monoAfter := mono_then first.monoAfter next.monoAfter
  seedSquare := (congrArg (fun map => map.thenMap next.after.val) first.seedSquare).trans
    (congrArg first.before.val.thenMap next.seedSquare)
  operationSquare := (congrArg (fun map => map.thenMap next.after.val) first.operationSquare).trans
    ((congrArg (theory.input.map first.before).val.thenMap next.operationSquare).trans
      (congrArg (fun map => map.thenMap Z.operation.val) (theory.input.map_comp_val first.before next.before)).symm)

def category (theory : Signature A) : SortCategory where
  Obj := Stage theory
  Hom := StageArrow
  id := id
  thenDo := thenDo
  id_then _ := ext rfl rfl
  then_id _ := ext rfl rfl
  assoc _ _ _ := ext rfl rfl

end StageArrow

namespace StageMap

variable {X Y : Stage theory} {target : Algebra theory}
  (later : StageMap theory Y target) (link : StageArrow X Y)

/-- Restrict an ordinary target map through an actual earlier
    partial-operation map. Both original observations are preserved. -/
def restrict : StageMap theory X target where
  before := link.before.thenDo later.before
  after := link.after.thenDo later.after
  onSeed := (congrArg (fun map => map.thenMap later.after.val) link.seedSquare).trans
    (congrArg link.before.val.thenMap later.onSeed)
  onOperations := (congrArg (fun map => map.thenMap later.after.val) link.operationSquare).trans
    ((congrArg (theory.input.map link.before).val.thenMap later.onOperations).trans
      (congrArg (fun map => map.thenMap target.operation.val)
        (theory.input.map_comp_val link.before later.before)).symm)

end StageMap
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower
