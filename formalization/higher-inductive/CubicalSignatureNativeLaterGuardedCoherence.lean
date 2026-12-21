import CubicalSignatureNativeLaterGuardedCompletion
import CubicalSignatureNativeSmallKanForward
import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativeUniformFaceLifting

namespace NatCubical.Glue.Sections.SignatureNativeLaterGuardedCoherence

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves)
open SignatureNativePrefixRecursiveCellStep
  (Domain includeFace includeOld inclusion inclusion_mono assigned)
open SignatureNativePrefixRecursiveCellAcyclic (underAlgebra attaching_weak guardChange_mono)
open SignatureNativeLaterGuardedCompletion (Extension arity_unit_weak completed completionUnit)
open SignatureNativePrefixRelativeMapSpaces (Space Product restrict atZero fromZero_atZero)
open SignatureNativeRecursiveAlgebraMapSpaces (constantCube)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixLoopPairLifting (Mono LiftsMonos)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_lifts pullback_lifts)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (old : Algebra theory)
  {Y Z : Object A} (unit : Move old.carrier Y)

private abbrev onGuard := (theory.guard.map unit).val
private abbrev onOld := (theory.includeGuard old.carrier).val
private abbrev newGuard := (theory.includeGuard Y).val
private abbrev oldInputs := (theory.input.map unit).val

/-- The actual union of the new guard with the old inputs in the
    relative successor of the recursive tower. -/
abbrev unionMap : Map (Domain (onGuard old unit) (onOld old)) (theory.input.obj Y).total :=
  inclusion (newGuard (theory := theory) (Y := Y)) (oldInputs old unit)
    (onGuard old unit) (onOld old) (theory.guard_natural unit)

abbrev unionObject : Object A := ⟨_, (unionMap old unit).thenMap (theory.input.obj Y).project⟩

def unionMove : Move (unionObject old unit) (theory.input.obj Y) := ⟨unionMap old unit, rfl⟩

private def assignmentMap : Map (unionObject old unit).total Y.total :=
  assigned (onGuard old unit) (onOld old) (theory.boundary Y).val (old.operation.thenDo unit).val
    ((theory.boundary_natural unit).trans
      (congrArg (fun map => map.thenMap unit.val) old.agrees).symm)

/-- The old operation and the original guard agree on their literal
    overlap, so together they prescribe a single map of the union. -/
def assignment : Move (unionObject old unit) Y :=
  ⟨assignmentMap old unit,
    SignatureNativePrefixCellAttachment.ext (onOld old) (onGuard old unit)
      ((theory.boundary Y).property.trans (theory.includeGuard Y).property.symm)
      ((old.operation.thenDo unit).property.trans (theory.input.map unit).property.symm)⟩

theorem successor_old (monic : Mono unit.val) :
    (underAlgebra old unit monic).advance.inclusion.val =
      SignatureNativePrefixCellAttachment.seed (unionMap old unit) (assignment old unit).val := rfl

theorem union_mono (monic : Mono unit.val) : Mono (unionMap old unit) :=
  inclusion_mono _ _ _ _ _ (theory.guard_mono Y) (theory.input_mono unit monic) (theory.overlap unit monic)

theorem union_weak {test : Tests.{u}} (laws : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (monic : Mono unit.val) (input : test.weak (oldInputs old unit)) (guard : test.weak (onGuard old unit)) :
    test.weak (unionMap old unit) :=
  attaching_weak laws _ _ _ _ _ (guardChange_mono unit monic) guard input

variable (forward : Move Y Z)

abbrev restriction := restrict (unionObject old unit).project Z.project (theory.input.obj Y).project
  (unionMap old unit) (unionMove old unit).property

def request : Map onePoint.{u+1} (Space (unionObject old unit).project Z.project) where
  apply {rank} _ := constantCube rank ((assignment old unit).thenDo forward)
  natural _ _ := Subtype.ext rfl

/-- All relative operation cubes extending the same two original reads
    after a fixed forward map in the result slice. -/
abbrev Choices := (restriction old unit (Z := Z)).pullback (request old unit forward)

abbrev projection : Map (Choices old unit forward) onePoint.{u+1} :=
  (restriction old unit (Z := Z)).pullbackProjection (request old unit forward)

def name {rank : Nat} (cube : (Space (theory.input.obj Y).project Z.project).At rank)
    (reads : (restriction old unit).apply cube = constantCube rank ((assignment old unit).thenDo forward)) :
    (Choices old unit forward).At rank :=
  ⟨(PUnit.unit, cube), reads⟩

abbrev read {rank : Nat} (choice : (Choices old unit forward).At rank) :
    (Space (theory.input.obj Y).project Z.project).At rank := choice.val.2

theorem read_guard {rank d : Nat} (choice : (Choices old unit forward).At rank)
    (point : (theory.guard.obj Y).total.At d) (clock : (representable rank).At d) :
    (read old unit forward choice).val.apply ((theory.includeGuard Y).val.apply point, clock) =
      forward.val.apply ((theory.boundary Y).val.apply point) :=
  congrArg (fun cube => cube.val.apply ((includeFace (onGuard old unit) (onOld old)).apply point, clock)) choice.property

theorem read_old {rank d : Nat} (choice : (Choices old unit forward).At rank)
    (point : (theory.input.obj old.carrier).total.At d) (clock : (representable rank).At d) :
    (read old unit forward choice).val.apply ((theory.input.map unit).val.apply point, clock) =
      forward.val.apply (unit.val.apply (old.operation.val.apply point)) :=
  congrArg (fun cube => cube.val.apply ((includeOld (onGuard old unit) (onOld old)).apply point, clock)) choice.property

theorem choices_lift {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (monic : Mono (unionMap old unit)) (weak : test.weak (unionMap old unit))
    (fibrant : test.relative Z.project) :
    LiftsMonos (projection old unit forward) :=
  pullback_lifts _ _ (restriction_lifts _ _ _ _ _ lifting cartesian monic weak fibrant)

/-- The whole space of operation choices contracts, with the original
    guard and input reads fixed in every exterior and path dimension. -/
def choices_contract {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (monic : Mono (unionMap old unit)) (weak : test.weak (unionMap old unit))
    (fibrant : test.relative Z.project) :
    ContractedFibres (projection old unit forward) :=
  contractedOfLifts _ (choices_lift old unit forward lifting cartesian monic weak fibrant)


open SignatureNativePrefixCodeLineEmptyArity (emptyContext)
open SignatureNativePrefixTestEndpointCorner (relativeEnds_liftsMonos)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap RelativeEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

def choices_uniform (lifts : LiftsMonos (projection old unit forward)) :
    UniformFillers (over := projection old unit forward) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform _ (fun face side goal square =>
    lifts (SignatureNativeGuardedCellFilling.inclusion face) (fun _ _ _ same => Subtype.ext same) side goal square)

private def joinRequest : Map (Product (Choices old unit forward) (Choices old unit forward))
    (relativeEnds (projection old unit forward)) where
  apply point := ⟨PUnit.unit, fun side => if side then point.2 else point.1, fun _ => rfl⟩
  natural point sub := RelativeEnds.ext _ rfl (funext fun side => by cases side <;> rfl)

private theorem join_exists (lifts : LiftsMonos (projection old unit forward)) :
    ∃ path : Map (Product (Choices old unit forward) (Choices old unit forward)) (paths (Choices old unit forward)),
      path.thenMap (relativeEndsMap (projection old unit forward)) = joinRequest old unit forward := by
  let noPoints (S : Context.{u}) : Map emptyContext S :=
    ⟨fun point => point.elim, fun point _ => point.elim⟩
  obtain ⟨line, _, names⟩ := relativeEnds_liftsMonos _ lifts
    (noPoints _) (fun _ point => point.elim) (noPoints _) (joinRequest old unit forward)
    (Map.equal_of_apply_eq fun point => point.elim)
  exact ⟨line, names⟩

/-- One original endpoint-corner lift joins any two choices, naturally in
    every exterior cube and with both exact signed reads. -/
def join (lifts : LiftsMonos (projection old unit forward)) :
    Map (Product (Choices old unit forward) (Choices old unit forward)) (paths (Choices old unit forward)) :=
  Classical.choose (join_exists old unit forward lifts)

theorem join_end (lifts : LiftsMonos (projection old unit forward)) {rank : Nat}
    (first next : (Choices old unit forward).At rank) (side : Bool) :
    (Choices old unit forward).restrict ((join old unit forward lifts).apply (first, next)) (CubeSub.close side) =
      if side then next else first :=
  congrArg (fun map => (map.apply (first, next)).point side)
    (Classical.choose_spec (join_exists old unit forward lifts))

private def constantChoice (operation : Move (theory.input.obj Y) Z)
    (guard : (theory.includeGuard Y).val.thenMap operation.val = (theory.boundary Y).val.thenMap forward.val)
    (inputs : (theory.input.map unit).val.thenMap operation.val = (old.operation.thenDo unit).val.thenMap forward.val)
    (rank : Nat) : (Choices old unit forward).At rank :=
  name old unit forward (constantCube rank operation) (Subtype.ext
    (congrArg (SignatureAlgebraMapCubes.forget (unionObject old unit).total rank).thenMap
      (SignatureNativePrefixCellAttachment.ext (onOld old) (onGuard old unit) guard inputs :
        (unionMap old unit).thenMap operation.val = (assignment old unit).val.thenMap forward.val)))

theorem comparisons_lift (lifts : LiftsMonos (projection old unit forward)) :
    LiftsMonos (relativeEndsMap (projection old unit forward)) :=
  fun border mono specified goal same => relativeEnds_liftsMonos _ lifts border mono specified goal same

/-- The first endpoint for a forward comparison evaluates the source
    operation and then applies the whole forward map. -/
def sourceChoice (source : Extension old unit) (rank : Nat) : (Choices old unit forward).At rank :=
  constantChoice old unit forward (source.operation.thenDo forward)
    (congrArg (fun map => map.thenMap forward.val) source.agrees)
    (congrArg (fun map => map.thenMap forward.val) source.old_inputs) rank


def extensionAtZero (choice : (Choices old unit (Move.id Y)).At 0) : Extension old unit where
  operation := atZero (theory.input.obj Y).project Y.project (read old unit (Move.id Y) choice)
  agrees := Map.equal_of_apply_eq fun point =>
    read_guard old unit (Move.id Y) choice point (Quot.mk _ Fin.elim0)
  old_inputs := Map.equal_of_apply_eq fun point =>
    read_old old unit (Move.id Y) choice point (Quot.mk _ Fin.elim0)

theorem extensionAtZero_sourceChoice (extension : Extension old unit) :
    extensionAtZero old unit (sourceChoice old unit (Move.id Y) extension 0) = extension := by
  cases extension
  rfl

theorem sourceChoice_extensionAtZero (choice : (Choices old unit (Move.id Y)).At 0) :
    sourceChoice old unit (Move.id Y) (extensionAtZero old unit choice) 0 = choice :=
  Subtype.ext (Prod.ext (by cases choice.val.1; rfl) (fromZero_atZero _ _ _))

variable {next : Algebra theory} (nextUnit : Move next.carrier Z)
  (previous : Move old.carrier next.carrier)
  (strict : Preserves theory old next previous)
  (square : unit.thenDo forward = previous.thenDo nextUnit)

include previous strict square in
private theorem target_inputs (target : Extension next nextUnit) :
    (theory.input.map unit).val.thenMap ((theory.input.map forward).val.thenMap target.operation.val) =
      (old.operation.thenDo unit).val.thenMap forward.val := calc
  _ = (theory.input.map (unit.thenDo forward)).val.thenMap target.operation.val :=
    congrArg (fun map => map.thenMap target.operation.val) (theory.input.map_comp_val unit forward).symm
  _ = ((theory.input.map previous).val.thenMap (theory.input.map nextUnit).val).thenMap target.operation.val :=
    (congrArg (fun move => (theory.input.map move).val.thenMap target.operation.val) square).trans
      (congrArg (fun map => map.thenMap target.operation.val) (theory.input.map_comp_val previous nextUnit))
  _ = (theory.input.map previous).val.thenMap (next.operation.val.thenMap nextUnit.val) :=
    congrArg (theory.input.map previous).val.thenMap target.old_inputs
  _ = (old.operation.val.thenMap previous.val).thenMap nextUnit.val :=
    congrArg (fun map => map.thenMap nextUnit.val) strict.symm
  _ = _ := congrArg old.operation.val.thenMap (congrArg Subtype.val square).symm

/-- The other endpoint first transports the whole native input and
    then evaluates the target operation. The exact unit square accounts
    for all original inputs, even when the forward map is noninjective. -/
def targetChoice (target : Extension next nextUnit) (rank : Nat) : (Choices old unit forward).At rank :=
  constantChoice old unit forward ((theory.input.map forward).thenDo target.operation)
    ((congrArg (fun map => map.thenMap target.operation.val) (theory.guard_natural forward).symm).trans
      ((congrArg (theory.guard.map forward).val.thenMap target.agrees).trans (theory.boundary_natural forward)))
    (target_inputs old unit forward nextUnit previous strict square target) rank

/-- A whole signed comparison for extension choices along the given
    forward arrow. Every generalized probe retains both old reads. -/
def compare (lifts : LiftsMonos (projection old unit forward))
    (source : Extension old unit) (target : Extension next nextUnit) (rank : Nat) :
    (Choices old unit forward).At (rank+1) :=
  (join old unit forward lifts).apply
    (sourceChoice old unit forward source rank, targetChoice old unit forward nextUnit previous strict square target rank)

theorem compare_end (lifts : LiftsMonos (projection old unit forward))
    (source : Extension old unit) (target : Extension next nextUnit) (rank : Nat) (side : Bool) :
    (Choices old unit forward).restrict (compare old unit forward nextUnit previous strict square lifts source target rank)
        (CubeSub.close side) =
      if side then targetChoice old unit forward nextUnit previous strict square target rank
      else sourceChoice old unit forward source rank :=
  join_end old unit forward lifts _ _ side


theorem compare_restrict (lifts : LiftsMonos (projection old unit forward))
    (source : Extension old unit) (target : Extension next nextUnit) {rank smaller : Nat}
    (sub : CubeSub rank smaller) :
    (Choices old unit forward).restrict (compare old unit forward nextUnit previous strict square lifts source target rank)
        sub.lift =
      compare old unit forward nextUnit previous strict square lifts source target smaller :=
  ((join old unit forward lifts).natural _ sub).trans
    (congrArg (join old unit forward lifts).apply (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))

section Native

open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit_mono)
open SignatureNativeRelativeKanMappingUniform (nativeContracted)
open SignatureNativePrefixSliceTestHomotopies (Laws)

variable (base : Small.{u} A) (seed : Small.{u} old.carrier.total)

theorem completed_choices_lift {test : Tests.{u}} (homotopies : Laws test)
    (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (action : GuardedAction theory) (chosen : Kan Cofibrations.original old.carrier.project)
    (fibrant : test.relative Z.project)
    (move : Move (completed old base seed) Z) :
    LiftsMonos (projection old (completionUnit old base seed) move) := by
  let named := completionUnit old base seed
  have monic : Mono named.val := fun _ => nativeSeedUnit_mono old.carrier base seed
  let oldFibres := nativeContracted old.carrier old.carrier base seed chosen
  let nextFibres := nativeContracted old.carrier (completed old base seed) base seed
    (nativeModel old.carrier base seed).kan
  intro K L inclusion monicInclusion specified goal same
  exact choices_lift old named move lifting cartesian (union_mono old named monic)
    (union_weak old named attachments monic
      (arity_unit_weak homotopies action.input named oldFibres nextFibres)
      (arity_unit_weak homotopies action.guard named oldFibres nextFibres)) fibrant inclusion monicInclusion specified goal same

variable (nextSeed : Small.{u} next.carrier.total)

private def previousFamily : FamilyMap old.carrier.project next.carrier.project (Map.identityMap A) :=
  ⟨previous.val, fun point => congrArg (fun map => map.apply point) previous.property⟩

/-- The chosen Kan completion already supplies the actual forward
    arrow on small displays. It retains the old seed with literal equality. -/
def completedForward : Move (completed old base seed) (completed next base nextSeed) :=
  let move := SignatureNativeSmallKanForward.forward base seed base nextSeed (previousFamily old previous)
  ⟨move.value, Map.equal_of_apply_eq move.over⟩

theorem completedForward_seed :
    (completionUnit old base seed).thenDo (completedForward old previous base seed nextSeed) =
      previous.thenDo (completionUnit next base nextSeed) :=
  Subtype.ext (SignatureNativeSmallKanForward.forward_seed base seed base nextSeed (previousFamily old previous))

/-- Any strict arrow between the old algebras induces a coherent
    comparison on the actual chosen completions. The old inputs,
    original guard, and exterior restrictions are part of the result. -/
def compare_completed {test : Tests.{u}} (homotopies : Laws test)
    (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (action : GuardedAction theory) (chosen : Kan Cofibrations.original old.carrier.project)
    (fibrant : test.relative (completed next base nextSeed).project)
    (source : Extension old (completionUnit old base seed))
    (target : Extension next (completionUnit next base nextSeed)) (rank : Nat) :
    (Choices old (completionUnit old base seed) (completedForward old previous base seed nextSeed)).At (rank+1) :=
  let moved := completedForward old previous base seed nextSeed
  compare old (completionUnit old base seed) moved (completionUnit next base nextSeed) previous strict
    (completedForward_seed old previous base seed nextSeed)
    (completed_choices_lift old base seed homotopies attachments lifting cartesian action chosen fibrant moved)
    source target rank


variable {test : Tests.{u}} (homotopies : Laws test)
  (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (action : GuardedAction theory) (chosen : Kan Cofibrations.original old.carrier.project)
  (fibrant : test.relative (completed next base nextSeed).project)
  (source : Extension old (completionUnit old base seed))
  (target : Extension next (completionUnit next base nextSeed))

local notation "Result" => Choices old (completionUnit old base seed) (completedForward old previous base seed nextSeed)
local notation "selected" => compare_completed old previous strict base seed nextSeed
  homotopies attachments lifting cartesian action chosen fibrant source target

theorem compare_completed_end (rank : Nat) (side : Bool) :
    (Result).restrict (selected rank) (CubeSub.close side) =
      if side then targetChoice old (completionUnit old base seed) (completedForward old previous base seed nextSeed)
        (completionUnit next base nextSeed) previous strict (completedForward_seed old previous base seed nextSeed) target rank
      else sourceChoice old (completionUnit old base seed) (completedForward old previous base seed nextSeed) source rank :=
  compare_end _ _ _ _ _ _ _
    (completed_choices_lift old base seed homotopies attachments lifting cartesian action chosen fibrant
      (completedForward old previous base seed nextSeed)) source target rank side

theorem compare_completed_restrict {rank smaller : Nat} (sub : CubeSub rank smaller) :
    (Result).restrict (selected rank) sub.lift = selected smaller :=
  compare_restrict _ _ _ _ _ _ _
    (completed_choices_lift old base seed homotopies attachments lifting cartesian action chosen fibrant
      (completedForward old previous base seed nextSeed)) source target sub

end Native
end
end NatCubical.Glue.Sections.SignatureNativeLaterGuardedCoherence
