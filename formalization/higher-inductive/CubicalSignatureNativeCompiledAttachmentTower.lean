import CubicalSignatureNativePrefixGuardedCellAttachment
import CubicalSignatureNativeEnrichedRelativeAlgebra

namespace NatCubical.Glue.Sections.SignatureNativeCompiledAttachmentTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue seedOver index fits attached oldLeg newLeg)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Stage Algebra first)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps post)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeEnrichedRelativeAlgebra (StageCube StageMaps)
open BoundSides (CubeSub)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (X : C.Obj)

abbrev rawSeed : Object (D.space X) := ⟨(entry.family X).family.total, seedOver (entry := entry) X⟩

abbrev rawCell : Object (D.space X) := ⟨rule.input.space X, index rule X⟩

abbrev rawGuard : Object (D.space X) := ⟨rule.guard.space X, (includeGuard rule X).thenMap (index rule X)⟩

abbrev rawAttached : Object (D.space X) := ⟨attached rule X, SignatureNativePrefixGuardedCellAttachment.base rule X⟩

def rawInclusion : Move (rawGuard rule X) (rawCell rule X) := ⟨includeGuard rule X, rfl⟩

def rawBoundary : Move (rawGuard rule X) (rawSeed (entry := entry) X) := ⟨guardValue rule X, fits rule X⟩

def seedLeg : Move (rawSeed (entry := entry) X) (rawAttached rule X) := ⟨oldLeg rule X, rfl⟩

def cellLeg : Move (rawCell rule X) (rawAttached rule X) := ⟨newLeg rule X, rfl⟩

/-- A carried recursive rule must give the original arity and guard
    at the actual seed, identify the original boundary, and keep the
    independently declared result projection. -/
structure FirstStageChart (theory : Signature (D.space X)) where
  cells : Iso (rawCell rule X).total (theory.input.obj (rawSeed (entry := entry) X)).total
  guards : Iso (rawGuard rule X).total (theory.guard.obj (rawSeed (entry := entry) X)).total
  result : cells.forward.thenMap (theory.input.obj (rawSeed (entry := entry) X)).project = (rawCell rule X).project
  onGuard : (rawInclusion rule X).val.thenMap cells.forward =
    guards.forward.thenMap (theory.includeGuard (rawSeed (entry := entry) X)).val
  onBoundary : (rawBoundary rule X).val = guards.forward.thenMap (theory.boundary (rawSeed (entry := entry) X)).val

namespace FirstStageChart

variable {rule X} {theory : Signature (D.space X)} (chart : FirstStageChart rule X theory)

abbrev stage (_ : FirstStageChart rule X theory) : Stage theory := first theory (rawSeed (entry := entry) X)

def cellMove : Move (rawCell rule X) (theory.input.obj (rawSeed (entry := entry) X)) :=
  ⟨chart.cells.forward, chart.result⟩

def cellBack : Move (theory.input.obj (rawSeed (entry := entry) X)) (rawCell rule X) where
  val := chart.cells.backward
  property := Map.equal_of_apply_eq fun point =>
    ((congrArg (fun map => map.apply (chart.cells.backward.apply point)) chart.result).symm.trans
      (congrArg (theory.input.obj (rawSeed (entry := entry) X)).project.apply (chart.cells.forward_backward point)))

private theorem guardBack :
    (theory.includeGuard (rawSeed (entry := entry) X)).val.thenMap chart.cells.backward =
      chart.guards.backward.thenMap (rawInclusion rule X).val := by
  apply Map.equal_of_apply_eq
  intro d point
  have reads : chart.cells.forward.apply ((rawInclusion rule X).val.apply (chart.guards.backward.apply point)) =
      (theory.includeGuard (rawSeed (entry := entry) X)).val.apply point :=
    (congrArg (fun map => map.apply (chart.guards.backward.apply point)) chart.onGuard).trans
      (congrArg (theory.includeGuard (rawSeed (entry := entry) X)).val.apply (chart.guards.forward_backward point))
  exact (congrArg chart.cells.backward.apply reads).symm.trans
    (chart.cells.backward_forward ((rawInclusion rule X).val.apply (chart.guards.backward.apply point)))

private theorem boundaryBack :
    (theory.boundary (rawSeed (entry := entry) X)).val =
      chart.guards.backward.thenMap (rawBoundary rule X).val :=
  Map.equal_of_apply_eq fun point =>
    ((congrArg (fun map => map.apply (chart.guards.backward.apply point)) chart.onBoundary).trans
      (congrArg (theory.boundary (rawSeed (entry := entry) X)).val.apply (chart.guards.forward_backward point))).symm

private theorem forwardFits :
    (guardValue rule X).thenMap chart.stage.inclusion.val =
      (includeGuard rule X).thenMap (chart.cells.forward.thenMap chart.stage.operation.val) :=
  (congrArg (fun move => move.thenMap chart.stage.inclusion.val) chart.onBoundary).trans
    ((congrArg chart.guards.forward.thenMap chart.stage.boundary_eq.symm).trans
      (congrArg (fun move => move.thenMap chart.stage.operation.val) chart.onGuard).symm)

def enter : Move (rawAttached rule X) chart.stage.after where
  val := descend (includeGuard rule X) (guardValue rule X) chart.stage.inclusion.val
    (chart.cells.forward.thenMap chart.stage.operation.val) chart.forwardFits
  property := ext (includeGuard rule X) (guardValue rule X) chart.stage.inclusion.property
    ((congrArg chart.cells.forward.thenMap chart.stage.operation.property).trans chart.result)

private theorem backwardFits :
    (theory.boundary (rawSeed (entry := entry) X)).val.thenMap (oldLeg rule X) =
      (theory.includeGuard (rawSeed (entry := entry) X)).val.thenMap (chart.cells.backward.thenMap (newLeg rule X)) :=
  (congrArg (fun move => move.thenMap (oldLeg rule X)) chart.boundaryBack).trans
    ((congrArg chart.guards.backward.thenMap (SignatureNativePrefixCellAttachment.glue (includeGuard rule X) (guardValue rule X))).trans
      (congrArg (fun move => move.thenMap (newLeg rule X)) chart.guardBack).symm)

def leave : Move chart.stage.after (rawAttached rule X) where
  val := descend (theory.includeGuard (rawSeed (entry := entry) X)).val (theory.boundary (rawSeed (entry := entry) X)).val
    (oldLeg rule X) (chart.cells.backward.thenMap (newLeg rule X)) chart.backwardFits
  property := ext (theory.includeGuard (rawSeed (entry := entry) X)).val (theory.boundary (rawSeed (entry := entry) X)).val
    rfl chart.cellBack.property

theorem enter_seed : (seedLeg rule X).thenDo chart.enter = chart.stage.inclusion := rfl
theorem enter_cell : (cellLeg rule X).thenDo chart.enter = chart.cellMove.thenDo chart.stage.operation := rfl
theorem leave_seed : chart.stage.inclusion.thenDo chart.leave = seedLeg rule X := rfl
theorem leave_cell : chart.stage.operation.thenDo chart.leave = chart.cellBack.thenDo (cellLeg rule X) := rfl

theorem enter_leave : chart.enter.thenDo chart.leave = Move.id (rawAttached rule X) := by
  apply Subtype.ext
  refine ext (includeGuard rule X) (guardValue rule X)
    (first := chart.enter.val.thenMap chart.leave.val) (next := Map.identityMap _) rfl ?_
  exact Map.equal_of_apply_eq fun point => congrArg (newLeg rule X).apply (chart.cells.backward_forward point)

theorem leave_enter : chart.leave.thenDo chart.enter = Move.id chart.stage.after := by
  apply Subtype.ext
  refine ext (theory.includeGuard (rawSeed (entry := entry) X)).val (theory.boundary (rawSeed (entry := entry) X)).val
    (first := chart.leave.val.thenMap chart.enter.val) (next := Map.identityMap _) rfl ?_
  exact Map.equal_of_apply_eq fun point => congrArg chart.stage.operation.val.apply (chart.cells.forward_backward point)

theorem cellBack_cellMove :
    chart.cellBack.thenDo chart.cellMove = Move.id (theory.input.obj (rawSeed (entry := entry) X)) :=
  Subtype.ext (Map.equal_of_apply_eq chart.cells.forward_backward)

/-- The concrete compiled attachment is the first carried raw
    recursive stage, strictly over its result and both named legs. -/
def attachmentIso : Iso (rawAttached rule X).total chart.stage.after.total where
  forward := chart.enter.val
  backward := chart.leave.val
  backward_forward point := congrArg (fun move => move.val.apply point) chart.enter_leave
  forward_backward point := congrArg (fun move => move.val.apply point) chart.leave_enter

section Enriched

variable (action : GuardedAction theory) (target : Algebra theory)

abbrev SeedMaps := Space (rawSeed (entry := entry) X).project target.carrier.project
abbrev CellMaps := Space (rawCell rule X).project target.carrier.project
abbrev AttachmentMaps := Space (rawAttached rule X).project target.carrier.project

def cellEvaluation : Map (SeedMaps (entry := entry) (X := X) target) (CellMaps (rule := rule) (X := X) target) :=
  (action.input.apply.thenMap (post target.operation)).thenMap (pre chart.cellMove)

/-- The enriched extension request is stated entirely on the
    original seed and original attached cell of the compiled rule. -/
structure AttachmentCube (d : Nat) where
  before : (SeedMaps (entry := entry) (X := X) target).At d
  after : (AttachmentMaps (rule := rule) (X := X) target).At d
  seed : (pre (seedLeg rule X)).apply after = before
  cell : (pre (cellLeg rule X)).apply after = (cellEvaluation chart action target).apply before

namespace AttachmentCube

variable {chart action target} {d : Nat} (data : AttachmentCube chart action target d)

theorem ext {first next : AttachmentCube chart action target d}
    (before : first.before = next.before) (after : first.after = next.after) : first = next := by
  cases first
  cases next
  cases before
  cases after
  rfl

def restrict {e : Nat} (sub : CubeSub d e) : AttachmentCube chart action target e where
  before := (SeedMaps (entry := entry) (X := X) target).restrict data.before sub
  after := (AttachmentMaps (rule := rule) (X := X) target).restrict data.after sub
  seed := ((pre (seedLeg rule X)).natural data.after sub).symm.trans
    (congrArg (fun cube => (SeedMaps (entry := entry) (X := X) target).restrict cube sub) data.seed)
  cell := ((pre (cellLeg rule X)).natural data.after sub).symm.trans
    ((congrArg (fun cube => (CellMaps (rule := rule) (X := X) target).restrict cube sub) data.cell).trans
      ((cellEvaluation chart action target).natural data.before sub))

def read (data : StageCube action chart.stage target d) : AttachmentCube chart action target d where
  before := data.before
  after := (pre chart.enter).apply data.after
  seed := (congrArg (fun move => (pre move).apply data.after) chart.enter_seed).trans data.seed
  cell := (congrArg (fun move => (pre move).apply data.after) chart.enter_cell).trans
    (congrArg (pre chart.cellMove).apply data.operations)

def name : StageCube action chart.stage target d where
  before := data.before
  after := (pre chart.leave).apply data.after
  seed := (congrArg (fun move => (pre move).apply data.after) chart.leave_seed).trans data.seed
  operations := (congrArg (fun move => (pre move).apply data.after) chart.leave_cell).trans
    ((congrArg (pre chart.cellBack).apply data.cell).trans
      (congrArg (fun move => (pre move).apply ((post target.operation).apply (action.input.apply.apply data.before)))
        chart.cellBack_cellMove))

theorem name_read (cube : StageCube action chart.stage target d) : (read cube).name = cube :=
  StageCube.ext rfl (congrArg (fun move => (pre move).apply cube.after) chart.leave_enter)

theorem read_name : read data.name = data :=
  ext rfl (congrArg (fun move => (pre move).apply data.after) chart.enter_leave)

end AttachmentCube

def AttachmentCubes : Context.{u} where
  At := AttachmentCube chart action target
  restrict data sub := data.restrict sub
  identity data := AttachmentCube.ext ((SeedMaps (entry := entry) (X := X) target).identity data.before)
    ((AttachmentMaps (rule := rule) (X := X) target).identity data.after)
  compose data first next := AttachmentCube.ext ((SeedMaps (entry := entry) (X := X) target).compose data.before first next)
    ((AttachmentMaps (rule := rule) (X := X) target).compose data.after first next)
  congruent := by
    intro d e data first next same
    exact AttachmentCube.ext ((SeedMaps (entry := entry) (X := X) target).congruent data.before same)
      ((AttachmentMaps (rule := rule) (X := X) target).congruent data.after same)

def stageCubeIso : Iso (StageMaps action chart.stage target) (AttachmentCubes chart action target) where
  forward := ⟨AttachmentCube.read, fun data sub => AttachmentCube.ext rfl ((pre chart.enter).natural data.after sub)⟩
  backward := ⟨AttachmentCube.name, fun data sub => StageCube.ext rfl ((pre chart.leave).natural data.after sub)⟩
  backward_forward := AttachmentCube.name_read
  forward_backward := AttachmentCube.read_name

section Ordinal

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history (O := O) theory chart.stage start).Complete)

abbrev seedUnit : Move (rawSeed (entry := entry) X) complete.algebra.carrier :=
  (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.baseMap least complete).before

/-- The carried unit is a map from the original compiled attachment,
    with the original declared result projection. -/
def attachmentUnit : Move (rawAttached rule X) complete.algebra.carrier :=
  chart.enter.thenDo (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.baseMap least complete).after

theorem attachmentUnit_seed :
    (seedLeg rule X).thenDo (attachmentUnit chart least complete) = seedUnit chart least complete :=
  Subtype.ext (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.baseMap least complete).onSeed

theorem attachmentUnit_cell :
    (cellLeg rule X).thenDo (attachmentUnit chart least complete) =
      chart.cellMove.thenDo (complete.algebra.evaluate (seedUnit chart least complete)) :=
  Subtype.ext (congrArg chart.cellMove.val.thenMap
    (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.baseMap least complete).onOperations)

private abbrev completed := SignatureNativeEnrichedRelativeAlgebra.iso action chart.stage target least complete

/-- The full relative mapping property of the actual completed
    recursive tower, expressed on the original compiled seed and
    declared-index cell in all exterior cubical degrees. -/
def completionIso : Iso (StrictMaps action.input complete.algebra target) (AttachmentCubes chart action target) where
  forward := (completed chart action target least complete).forward.thenMap (stageCubeIso chart action target).forward
  backward := (stageCubeIso chart action target).backward.thenMap (completed chart action target least complete).backward
  backward_forward cube := (congrArg (completed chart action target least complete).backward.apply
    ((stageCubeIso chart action target).backward_forward _)).trans ((completed chart action target least complete).backward_forward cube)
  forward_backward data := (congrArg (stageCubeIso chart action target).forward.apply
    ((completed chart action target least complete).forward_backward _)).trans ((stageCubeIso chart action target).forward_backward data)

end Ordinal
end Enriched

end FirstStageChart
end
end NatCubical.Glue.Sections.SignatureNativeCompiledAttachmentTower
