import CubicalSignatureNativePrefixRecursiveCellStep

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (pushout over seed cell glue)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

universe u

noncomputable section

/-- An actual presheaf in the slice over the fixed result base. -/
structure Object (A : Context.{u}) where
  total : Context.{u}
  project : Map total A

variable {A : Context.{u}}

abbrev Move (X Y : Object A) := SignatureNativePrefixRelativeMapSpaces.SliceMap X.project Y.project

namespace Move

def id (X : Object A) : Move X X := ⟨Map.identityMap _, rfl⟩

def thenDo {X Y Z : Object A} (first : Move X Y) (next : Move Y Z) : Move X Z :=
  ⟨first.val.thenMap next.val, (congrArg first.val.thenMap next.property).trans first.property⟩

end Move

/-- The evaluated endofunctors have their actual maps on raw slice
    objects, before any chosen fibrant composition is installed. -/
structure Endofunctor (A : Context.{u}) where
  obj : Object A → Object A
  map : ∀ {X Y}, Move X Y → Move (obj X) (obj Y)
  map_id : ∀ X, map (Move.id X) = Move.id (obj X)
  map_comp : ∀ {X Y Z} (f : Move X Y) (g : Move Y Z),
    map (f.thenDo g) = (map f).thenDo (map g)

structure Signature (A : Context.{u}) where
  input : Endofunctor A
  guard : Endofunctor A
  includeGuard : ∀ X, Move (guard.obj X) (input.obj X)
  boundary : ∀ X, Move (guard.obj X) X
  guard_natural : ∀ {X Y} (f : Move X Y),
    (guard.map f).val.thenMap (includeGuard Y).val = (includeGuard X).val.thenMap (input.map f).val
  boundary_natural : ∀ {X Y} (f : Move X Y),
    (guard.map f).val.thenMap (boundary Y).val = (boundary X).val.thenMap f.val
  guard_mono : ∀ X, Mono (includeGuard X).val
  input_mono : ∀ {X Y} (f : Move X Y), Mono f.val → Mono (input.map f).val
  overlap : ∀ {X Y} (f : Move X Y), Mono f.val →
    ExactOverlap (includeGuard Y).val (input.map f).val (guard.map f).val (includeGuard X).val

variable (theory : Signature A)

/-- A carrier and its next extension retain the original operation
    defined on every argument from the first carrier. -/
structure Stage where
  before : Object A
  after : Object A
  inclusion : Move before after
  preserves : Mono inclusion.val
  operation : Move (theory.input.obj before) after
  boundary_eq : (theory.includeGuard before).val.thenMap operation.val =
    (theory.boundary before).val.thenMap inclusion.val

private theorem first_fits (start : Object A) :
    (theory.boundary start).val.thenMap start.project =
      (theory.includeGuard start).val.thenMap (theory.input.obj start).project :=
  (theory.boundary start).property.trans (theory.includeGuard start).property.symm

/-- The first operation is the actual cell with its original guard
    attached to the given seed. -/
def first (start : Object A) : Stage theory where
  before := start
  after := ⟨pushout (theory.includeGuard start).val (theory.boundary start).val,
    over (theory.includeGuard start).val (theory.boundary start).val start.project
      (theory.input.obj start).project (first_fits theory start)⟩
  inclusion := ⟨seed (theory.includeGuard start).val (theory.boundary start).val, rfl⟩
  preserves := SignatureNativePrefixCellAttachment.seed_mono _ _ (theory.guard_mono start)
  operation := ⟨cell (theory.includeGuard start).val (theory.boundary start).val, rfl⟩
  boundary_eq := (glue (theory.includeGuard start).val (theory.boundary start).val).symm

namespace Stage

variable {theory} (stage : Stage theory)

private abbrev newFace := (theory.includeGuard stage.after).val
private abbrev oldInputs := (theory.input.map stage.inclusion).val
private abbrev onFace := (theory.guard.map stage.inclusion).val
private abbrev onOld := (theory.includeGuard stage.before).val
private abbrev sameOverlap := theory.guard_natural stage.inclusion
private abbrev boundary := (theory.boundary stage.after).val
private abbrev previous := stage.operation.val

private theorem agrees : (onFace stage).thenMap (boundary stage) = (onOld stage).thenMap (previous stage) :=
  (theory.boundary_natural stage.inclusion).trans stage.boundary_eq.symm

private abbrev attachedTo := SignatureNativePrefixRecursiveCellStep.inclusion
  (newFace stage) (oldInputs stage) (onFace stage) (onOld stage) (sameOverlap stage)

private abbrev assigned := SignatureNativePrefixRecursiveCellStep.assigned
  (onFace stage) (onOld stage) (boundary stage) (previous stage) (agrees stage)

private theorem slice_agrees : (assigned stage).thenMap stage.after.project =
    (attachedTo stage).thenMap (theory.input.obj stage.after).project :=
  SignatureNativePrefixCellAttachment.ext (onOld stage) (onFace stage)
    ((theory.boundary stage.after).property.trans (theory.includeGuard stage.after).property.symm)
    (stage.operation.property.trans (theory.input.map stage.inclusion).property.symm)

/-- This successor is the literal pushout of the union of the new guard
    and the already operated input domain, over the original fixed base. -/
def advance : Stage theory where
  before := stage.after
  after := ⟨pushout (attachedTo stage) (assigned stage),
    over (attachedTo stage) (assigned stage) stage.after.project (theory.input.obj stage.after).project (slice_agrees stage)⟩
  inclusion := ⟨seed (attachedTo stage) (assigned stage), rfl⟩
  preserves := SignatureNativePrefixRecursiveCellStep.original_mono (newFace stage) (oldInputs stage)
    (onFace stage) (onOld stage) (sameOverlap stage) (theory.guard_mono stage.after)
    (theory.input_mono stage.inclusion stage.preserves) (theory.overlap stage.inclusion stage.preserves)
    (boundary stage) (previous stage) (agrees stage)
  operation := ⟨cell (attachedTo stage) (assigned stage), rfl⟩
  boundary_eq := SignatureNativePrefixRecursiveCellStep.operation_boundary (newFace stage) (oldInputs stage)
    (onFace stage) (onOld stage) (sameOverlap stage) (boundary stage) (previous stage) (agrees stage)

theorem keeps_previous :
    (theory.input.map stage.inclusion).val.thenMap stage.advance.operation.val =
      stage.operation.val.thenMap stage.advance.inclusion.val :=
  SignatureNativePrefixRecursiveCellStep.operation_previous (newFace stage) (oldInputs stage)
    (onFace stage) (onOld stage) (sameOverlap stage) (boundary stage) (previous stage) (agrees stage)

end Stage

/-- The sequential raw construction is computed from the seed and
    recursively evaluated arity and guard at the actual current carrier. -/
def stages (start : Object A) : Nat → Stage theory
  | 0 => first theory start
  | n+1 => (stages start n).advance

abbrev carrierAt (start : Object A) (n : Nat) := (stages theory start n).before

abbrev step (start : Object A) (n : Nat) : Move (carrierAt theory start n) (carrierAt theory start (n+1)) :=
  (stages theory start n).inclusion

abbrev installed (start : Object A) (n : Nat) : Move (theory.input.obj (carrierAt theory start n)) (carrierAt theory start (n+1)) :=
  (stages theory start n).operation

theorem step_mono (start : Object A) (n : Nat) : Mono (step theory start n).val :=
  (stages theory start n).preserves

theorem installed_guard (start : Object A) (n : Nat) :
    (theory.includeGuard (carrierAt theory start n)).val.thenMap (installed theory start n).val =
      (theory.boundary (carrierAt theory start n)).val.thenMap (step theory start n).val :=
  (stages theory start n).boundary_eq

theorem installed_step (start : Object A) (n : Nat) :
    (theory.input.map (step theory start n)).val.thenMap (installed theory start (n+1)).val =
      (installed theory start n).val.thenMap (step theory start (n+1)).val :=
  (stages theory start n).keeps_previous

/-- In a raw algebra the complete operation extends the written
    boundary over the same fixed base. -/
structure Algebra where
  carrier : Object A
  operation : Move (theory.input.obj carrier) carrier
  agrees : (theory.includeGuard carrier).val.thenMap operation.val = (theory.boundary carrier).val

namespace Algebra

variable {theory} (target : Algebra theory)

abbrev evaluate {before : Object A} (incoming : Move before target.carrier) :=
  (theory.input.map incoming).thenDo target.operation

theorem evaluates_guard {before : Object A} (incoming : Move before target.carrier) :
    (theory.includeGuard before).val.thenMap (evaluate target incoming).val =
      (theory.boundary before).val.thenMap incoming.val :=
  (congrArg (fun map => map.thenMap target.operation.val) (theory.guard_natural incoming).symm).trans
    ((congrArg (theory.guard.map incoming).val.thenMap target.agrees).trans (theory.boundary_natural incoming))

end Algebra

/-- A map out of a successor carries the original seed and the
    generated value of every earlier argument. -/
structure StageMap (stage : Stage theory) (target : Algebra theory) where
  before : Move stage.before target.carrier
  after : Move stage.after target.carrier
  onSeed : stage.inclusion.val.thenMap after.val = before.val
  onOperations : stage.operation.val.thenMap after.val = (target.evaluate before).val

namespace StageMap

variable {theory} (target : Algebra theory)

def firstMap {start : Object A} (incoming : Move start target.carrier) : StageMap theory (first theory start) target where
  before := incoming
  after := ⟨SignatureNativePrefixCellAttachment.descend (theory.includeGuard start).val (theory.boundary start).val
    incoming.val (target.evaluate incoming).val (target.evaluates_guard incoming).symm,
    SignatureNativePrefixCellAttachment.ext (theory.includeGuard start).val (theory.boundary start).val
      incoming.property (target.evaluate incoming).property⟩
  onSeed := rfl
  onOperations := rfl

variable {target} {prior : Stage theory} (existing : StageMap theory prior target)

private theorem target_old :
    (Stage.previous prior).thenMap existing.after.val =
      (Stage.oldInputs prior).thenMap (target.evaluate existing.after).val := by
  have through : prior.inclusion.thenDo existing.after = existing.before := Subtype.ext existing.onSeed
  have maps := (theory.input.map_comp prior.inclusion existing.after).symm.trans
    (congrArg (fun move => theory.input.map move) through)
  exact existing.onOperations.trans (congrArg (fun move => move.val.thenMap target.operation.val) maps).symm

private abbrev nextValue :=
  SignatureNativePrefixRecursiveCellStep.extend (Stage.newFace prior) (Stage.oldInputs prior) (Stage.onFace prior)
    (Stage.onOld prior) (Stage.sameOverlap prior) (Stage.boundary prior) (Stage.previous prior) (Stage.agrees prior)
    existing.after.val (target.evaluate existing.after).val (target.evaluates_guard existing.after).symm (target_old existing)

/-- Existing seed maps extend by the target's actual operation at
    every new argument. Previously interpreted inputs already satisfy it. -/
def advance : StageMap theory prior.advance target where
  before := existing.after
  after := ⟨nextValue existing,
    SignatureNativePrefixCellAttachment.ext (Stage.attachedTo prior) (Stage.assigned prior)
      existing.after.property (target.evaluate existing.after).property⟩
  onSeed := rfl
  onOperations := rfl

end StageMap

variable {theory} {start : Object A} {target : Algebra theory} (incoming : Move start target.carrier)

def evaluatedStages : (n : Nat) → StageMap theory (stages theory start n) target
  | 0 => StageMap.firstMap target incoming
  | n+1 => (evaluatedStages n).advance

abbrev evaluateAt (n : Nat) : Move (carrierAt theory start n) target.carrier :=
  (evaluatedStages incoming n).before

theorem evaluate_step (n : Nat) :
    (step theory start n).val.thenMap (evaluateAt incoming (n+1)).val = (evaluateAt incoming n).val :=
  (evaluatedStages incoming n).onSeed

theorem evaluate_operation (n : Nat) :
    (installed theory start n).val.thenMap (evaluateAt incoming (n+1)).val =
      (target.evaluate (evaluateAt incoming n)).val :=
  (evaluatedStages incoming n).onOperations

/-- Both original legs jointly determine each generated successor map. -/
theorem stage_ext (n : Nat) {Z : Context.{u}}
    {first next : Map (carrierAt theory start (n+1)).total Z}
    (seed : (step theory start n).val.thenMap first = (step theory start n).val.thenMap next)
    (op : (installed theory start n).val.thenMap first = (installed theory start n).val.thenMap next) :
    first = next := by
  cases n with
  | zero => exact SignatureNativePrefixCellAttachment.ext (theory.includeGuard start).val (theory.boundary start).val seed op
  | succ n =>
    let prior := stages theory start n
    exact SignatureNativePrefixCellAttachment.ext (Stage.attachedTo prior) (Stage.assigned prior) seed op

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower
