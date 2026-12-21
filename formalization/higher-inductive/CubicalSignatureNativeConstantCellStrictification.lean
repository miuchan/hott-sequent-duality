import CubicalSignatureNativeGuardRelativeStrictification
import CubicalSignatureNativePrefixCodeLineEmptyArity

namespace NatCubical.Glue.Sections.SignatureNativeConstantCellStrictification

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra first)
open SignatureNativePrefixCodeLineEmptyArity (emptyContext)
open SignatureNativePrefixRawArityMonos (constantArity)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction constantCube sourceOperation)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction constantWitness)
open SignatureNativeGuardRelativeStrictification (RightControl)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixCellAttachment (Identify)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_fibration)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixSliceTestHomotopies (Laws)

universe u

noncomputable section

variable {A : Context.{u}} (cell seed : Object A)

private def emptyMap (T : Context.{u}) : Map emptyContext T :=
  ⟨fun point => point.elim, fun point _ => point.elim⟩

private def emptyObject (A : Context.{u}) : Object A := ⟨emptyContext, emptyMap A⟩

private def emptyMove (T : Object A) : Move (emptyObject A) T :=
  ⟨emptyMap T.total, Map.equal_of_apply_eq fun point => point.elim⟩

/-- A fixed cell arity, with no recursive input and its empty guard. -/
def signature : Signature A where
  input := constantArity cell
  guard := constantArity (emptyObject A)
  includeGuard _ := emptyMove cell
  boundary := emptyMove
  guard_natural _ := Map.equal_of_apply_eq fun point => point.elim
  boundary_natural _ := Map.equal_of_apply_eq fun point => point.elim
  guard_mono _ _ point _ _ := point.elim
  input_mono _ _ _ _ _ same := same
  overlap _ _ := fun {_} point _ _ => point.elim

private def fixedAction (X : Object A) : ArityAction (constantArity X) where
  apply := ⟨fun {d} _ => constantCube d (Move.id X), fun _ _ => Subtype.ext rfl⟩
  constant _ _ := rfl
  compose _ _ := rfl

def action : GuardedAction (signature cell) where
  input := fixedAction cell
  guard := fixedAction (emptyObject A)
  include_natural _ := Subtype.ext (Map.equal_of_apply_eq fun point => point.1.elim)
  boundary_natural _ := Subtype.ext (Map.equal_of_apply_eq fun point => point.1.elim)

/-- The actual first raw attachment already has its complete operation
    because the arity is independent of later carrier stages. -/
def attached : Algebra (signature cell) where
  carrier := (first (signature cell) seed).after
  operation := (first (signature cell) seed).operation
  agrees := Map.equal_of_apply_eq fun point => point.elim

theorem operation_mono : Mono (attached cell seed).operation.val := by
  intro d x y same
  let observe : (attached cell seed).carrier.total.At d → Option (cell.total.At d) :=
    Quot.lift (fun point => point.elim (fun _ => none) some)
      (fun _ _ relation => by cases relation with | guard point => exact point.elim)
  exact Option.some.inj (congrArg observe same)

variable (target : Algebra (signature cell))

def control : RightControl (action cell) (attached cell seed) target where
  space := onePoint.{u+1}
  capture := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  supply := ⟨fun {d} _ => constantCube d target.operation, fun _ _ => Subtype.ext rfl⟩
  reads := rfl

theorem controlled_fibration {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (fibrant : test.relative target.carrier.project) :
    test.relative (control cell seed target).controlledEvaluation := by
  let old := sourceOperation (attached cell seed) target
  have oldFib : test.relative old :=
    restriction_fibration cell.project (attached cell seed).carrier.project target.carrier.project
      (attached cell seed).operation.val (attached cell seed).operation.property lifting cartesian
      (operation_mono cell seed) fibrant
  let read := (control cell seed target).controlObject.project.pullbackProjection
    (SignatureNativeGuardRelativeStrictification.operationObject (attached cell seed) target).project
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak written goal agrees
  have before : written.thenMap old = border.thenMap (goal.thenMap read) :=
    congrArg (fun arrow => arrow.thenMap read) agrees
  obtain ⟨completed, onBorder, onGoal⟩ := (lifting.relative_iff _).mp oldFib
    border mono weak written (goal.thenMap read) before
  refine ⟨completed, onBorder, Map.equal_of_apply_eq fun point => ?_⟩
  apply Subtype.ext
  refine Prod.ext (congrArg (fun move => move.apply point) onGoal) ?_
  cases (goal.apply point).val.2
  rfl

/-- Test-fibrant targets make the coherent comparison of the actual
    nonrecursive cell attachment equivalent to its strict map space. -/
theorem constantWitness_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test)
    (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (fibrant : test.relative target.carrier.project) :
    test.weak (constantWitness (action cell) (attached cell seed) target) :=
  (control cell seed target).controlledWitness_weak laws proper
    (controlled_fibration cell seed target lifting cartesian fibrant)

end
end NatCubical.Glue.Sections.SignatureNativeConstantCellStrictification
