import CubicalSignatureNativeRecursiveAlgebraMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativeGuardRelativeAlgebraMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction CarrierMaps OperationMaps sourceOperation targetOperation
  StrictMaps pairedOperations post)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_test)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_fibration)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (endpoint constant constant_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap RelativeEnds)

universe u

noncomputable section

variable {A : Context.{u}} {X Y Z : Object A}

def pre (move : Move X Y) : Map (Space Y.project Z.project) (Space X.project Z.project) :=
  restrict X.project Z.project Y.project move.val move.property

/-- Both evaluated domains act on actual parameterized maps, and both
    original guard squares commute at the same entire parameter. -/
structure GuardedAction (theory : Signature A) where
  input : ArityAction theory.input
  guard : ArityAction theory.guard
  include_natural : ∀ {X Y : Object A} {d : Nat} (cube : (Space X.project Y.project).At d),
    (pre (theory.includeGuard X)).apply (input.apply.apply cube) =
      (post (theory.includeGuard Y)).apply (guard.apply.apply cube)
  boundary_natural : ∀ {X Y : Object A} {d : Nat} (cube : (Space X.project Y.project).At d),
    (post (theory.boundary Y)).apply (guard.apply.apply cube) =
      (pre (theory.boundary X)).apply cube

variable {theory : Signature A} (action : GuardedAction theory) (source target : Algebra theory)

abbrev GuardMaps := Space (theory.guard.obj source.carrier).project target.carrier.project

def guardRestriction : Map (OperationMaps source target) (GuardMaps source target) :=
  pre (theory.includeGuard source.carrier)

def boundaryEvaluation : Map (CarrierMaps source target) (GuardMaps source target) :=
  pre (theory.boundary source.carrier)

theorem source_guard {d : Nat} (cube : (CarrierMaps source target).At d) :
    (guardRestriction source target).apply ((sourceOperation source target).apply cube) =
      (boundaryEvaluation source target).apply cube :=
  Subtype.ext (congrArg (fun arrow => (SignatureNativePrefixRelativeMapSpaces.parameterInclusion arrow d).thenMap cube.val)
    source.agrees)

theorem target_guard {d : Nat} (cube : (CarrierMaps source target).At d) :
    (guardRestriction source target).apply ((targetOperation action.input source target).apply cube) =
      (boundaryEvaluation source target).apply cube :=
  (congrArg (post target.operation).apply (action.include_natural cube)).trans
    ((Subtype.ext (congrArg (action.guard.apply.apply cube).val.thenMap target.agrees)).trans
      (action.boundary_natural cube))

/-- The relative endpoint request uses the same written guard as both
    operations and the entire *constant* boundary evaluation between them. -/
def request : Map (CarrierMaps source target) (relativeEnds (guardRestriction source target)) where
  apply cube := ⟨(constant (GuardMaps source target)).apply ((boundaryEvaluation source target).apply cube),
    (pairedOperations action.input source target).apply cube, by
      intro side
      have endEq := congrArg (fun map => map.apply ((boundaryEvaluation source target).apply cube))
        (constant_endpoint (GuardMaps source target) side)
      cases side
      · exact (source_guard source target cube).trans endEq.symm
      · exact (target_guard action source target cube).trans endEq.symm⟩
  natural cube sub := RelativeEnds.ext _ (((constant (GuardMaps source target)).natural
    ((boundaryEvaluation source target).apply cube) sub).trans
      (congrArg (constant (GuardMaps source target)).apply ((boundaryEvaluation source target).natural cube sub)))
    ((pairedOperations action.input source target).natural cube sub)

abbrev CoherentMaps :=
  (relativeEndsMap (guardRestriction source target)).pullback (request action source target)

abbrev projection : Map (CoherentMaps action source target) (CarrierMaps source target) :=
  (relativeEndsMap (guardRestriction source target)).pullbackProjection (request action source target)

/-- The fixed guard equation is a cube equation in one higher rank,
    so holds on every exterior, homotopy and original guard probe. -/
theorem coherent_guard {d : Nat} (point : (CoherentMaps action source target).At d) :
    (guardRestriction source target).apply point.val.2 =
      (constant (GuardMaps source target)).apply ((boundaryEvaluation source target).apply point.val.1) :=
  congrArg RelativeEnds.named point.property

theorem coherent_end {d : Nat} (point : (CoherentMaps action source target).At d) (side : Bool) :
    (endpoint (OperationMaps source target) side).apply point.val.2 =
      (pairedOperations action.input source target).apply point.val.1 side :=
  congrArg (fun ends => ends.point side) point.property

def forgetGuard : Map (CoherentMaps action source target)
    (SignatureNativeRecursiveAlgebraMapSpaces.CoherentMaps action.input source target) where
  apply value := ⟨value.val, congrArg RelativeEnds.point value.property⟩
  natural _ _ := Subtype.ext rfl

/-- A strict equalizer cube gives its constant witness over the
    actual stationary original guard. -/
def constantWitness : Map (StrictMaps action.input source target) (CoherentMaps action source target) where
  apply point :=
    let witness := (SignatureNativeRecursiveAlgebraMapSpaces.constantWitness action.input source target).apply point
    ⟨witness.val, RelativeEnds.ext _
      (((guardRestriction source target).natural ((sourceOperation source target).apply point.val) CubeSub.weaken).symm.trans
        (congrArg (constant (GuardMaps source target)).apply (source_guard source target point.val)))
      witness.property⟩
  natural point sub := Subtype.ext (congrArg
    (fun (value : (SignatureNativeRecursiveAlgebraMapSpaces.CoherentMaps action.input source target).At _) => value.val)
    ((SignatureNativeRecursiveAlgebraMapSpaces.constantWitness action.input source target).natural point sub))

theorem constantWitness_forget :
    (constantWitness action source target).thenMap (forgetGuard action source target) =
      SignatureNativeRecursiveAlgebraMapSpaces.constantWitness action.input source target := rfl

section Test

variable {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (proper : RightProper test) (fibrant : test.relative target.carrier.project)

include lifting cartesian fibrant in
theorem guardRestriction_fibration : test.relative (guardRestriction source target) :=
  restriction_fibration (theory.guard.obj source.carrier).project (theory.input.obj source.carrier).project
    target.carrier.project (theory.includeGuard source.carrier).val (theory.includeGuard source.carrier).property
      lifting cartesian (theory.guard_mono source.carrier) fibrant

include lifting cartesian proper fibrant in
/-- The actual guarded comparison is the pullback of a relative
    joint-endpoint test fibration along its written guard request. -/
theorem projection_fibration : test.relative (projection action source target) :=
  proper.baseFib _ _ (relativeEnds_test lifting _ (guardRestriction_fibration source target lifting cartesian fibrant))

end Test

section PathInput

open SignatureNativeRecursiveAlgebraMapSpaces (pathInputAction parameterAction verticalAction)
open SignatureNativePrefixVerticalPathTower (ClockBoundary)
open SignatureNativeClockEndpoints (readSign)

/-- The literal recursive vertical path rule preserves the original
    signed faces at every exterior parameter. -/
def pathInputGuardedAction (A : Context.{u}) :
    GuardedAction (SignatureNativePrefixVerticalPathTower.signature A) where
  input := pathInputAction
  guard := parameterAction verticalAction ClockBoundary
  include_natural _ := rfl
  boundary_natural {_ _ d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    let side := readSign point.1.2.val.down
    exact (cube.val.natural (point.1.1.val.2, (representable d).restrict point.2 CubeSub.weaken)
      (CubeSub.close side)).trans
      (congrArg cube.val.apply (Prod.ext rfl (restrict_weaken_close (representable d) point.2 side)))

end PathInput

section BinaryTable

open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRelativeMapSpaces (Product parameterInclusion)
open SignatureNativePrefixBinaryRawTable (arityIso guardIso guardIso_change boundary_reads)
open SignatureNativeRecursiveAlgebraMapSpaces (binaryTableAction binaryCube_reads)

local notation "binaryTheory" => SignatureNativePrefixBinaryRawTable.theory

private abbrev terminal : Context.{u} := onePoint.{u+1}

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  {X Y Z : Object terminal.{u}}

private abbrev guardedObject (X : Object terminal.{u}) := (binaryTheory face).guard.obj X

private abbrev guardChart (X : Object terminal.{u}) := Product (Product X.total X.total) (faceContext face)

private def bothGuarded {d : Nat} (cube : (Space X.project Y.project).At d) :
    Map (Parameters (guardChart face X) d) (guardChart face Y) where
  apply point := ((cube.val.apply (point.1.1.1, point.2), cube.val.apply (point.1.1.2, point.2)), point.1.2)
  natural point sub := Prod.ext (Prod.ext (cube.val.natural (point.1.1.1, point.2) sub)
    (cube.val.natural (point.1.1.2, point.2) sub)) rfl

private def binaryGuardCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (guardedObject face X).project (guardedObject face Y).project).At d where
  val := ((parameterInclusion (guardIso face X).forward d).thenMap (bothGuarded face cube)).thenMap
    (guardIso face Y).backward
  property := Map.equal_of_apply_eq fun point => by
    cases (guardedObject face X).project.apply point.1
    cases (guardedObject face Y).project.apply
      ((guardIso face Y).backward.apply ((bothGuarded face cube).apply ((guardIso face X).forward.apply point.1, point.2)))
    rfl

private theorem binaryGuardCube_reads {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (guardedObject face X).total d).At e) :
    (guardIso face Y).forward.apply ((binaryGuardCube face cube).val.apply point) =
      (bothGuarded face cube).apply ((guardIso face X).forward.apply point.1, point.2) :=
  (guardIso face Y).forward_backward _

private def binaryGuardAction : ArityAction (binaryTheory face).guard where
  apply := ⟨binaryGuardCube face, fun _ _ => Subtype.ext rfl⟩
  constant d move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have along := congrArg (fun map => map.apply point.1) (guardIso_change face move)
    exact (congrArg (guardIso face _).backward.apply along.symm).trans
      ((guardIso face _).backward_forward _)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun checked => (guardIso face _).backward.apply
      ((bothGuarded face next).apply (checked, point.2))) (binaryGuardCube_reads face first point).symm

private theorem binary_include_compare (X : Object terminal.{u}) {d : Nat} (point : (guardedObject face X).total.At d) :
    (arityIso face X).forward.apply (((binaryTheory face).includeGuard X).val.apply point) =
      (((guardIso face X).forward.apply point).1, ((guardIso face X).forward.apply point).2.val) := rfl

/-- The two actual table values are mapped with the same clock, and
    the guard still selects the first original operand. -/
def binaryTableGuardedAction : GuardedAction (binaryTheory face) where
  input := binaryTableAction face
  guard := binaryGuardAction face
  include_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    let includeX := (binaryTheory face).includeGuard X
    let includeY := (binaryTheory face).includeGuard Y
    let input := (SignatureNativeRecursiveAlgebraMapSpaces.binaryCube face cube).val.apply (includeX.val.apply point.1, point.2)
    let output := (binaryGuardCube face cube).val.apply point
    have closer : (arityIso face Y).forward.apply input =
        (arityIso face Y).forward.apply (includeY.val.apply output) :=
      (binaryCube_reads face cube (includeX.val.apply point.1, point.2)).trans
        ((congrArg (fun item : (guardChart face Y).At e => (item.1, item.2.val))
          (binaryGuardCube_reads face cube point)).symm.trans (binary_include_compare face Y output).symm)
    exact ((arityIso face Y).backward_forward input).symm.trans
      ((congrArg (arityIso face Y).backward.apply closer).trans ((arityIso face Y).backward_forward (includeY.val.apply output)))
  boundary_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have step := congrArg (fun args : (guardChart face Y).At e => args.1.1) (binaryGuardCube_reads face cube point)
    exact (boundary_reads face Y _).trans (step.trans
      (congrArg (fun value => cube.val.apply (value, point.2)) (boundary_reads face X point.1).symm))

end BinaryTable
end
end NatCubical.Glue.Sections.SignatureNativeGuardRelativeAlgebraMaps
