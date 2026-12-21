import CubicalSignatureNativeCheckedVerticalBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeVerticalBaseChangeMapCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativePrefixRecursiveCellTower (Move Algebra)
open SignatureNativePrefixVerticalPathTower (withClocks signature)
open SignatureNativePathInputRule (Clock)
open SignatureNativeCompiledVerticalTower (rule firstChart)
open SignatureNativeCompiledAttachmentTower (rawCell seedLeg cellLeg)
open SignatureNativeVerticalAttachmentBaseChange
  (compiledSeed compiledAttachment compiledStage compiledIso compiledInput clockBack enter leave enter_seed enter_cell completion)
open SignatureNativeVerticalBaseChange (pull pullMove clockIso clockMove)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeGuardRelativeAlgebraMaps (pathInputGuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps post)
open SignatureNativeEnrichedRelativeAlgebra (StageCube StageMaps)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B N : Context.{u}} (X : Model B) (base : Map N X.index.family.total)

private def invertInput : Move ((withClocks Clock).obj (pull base (compiledSeed X))) (pull base (rawCell (rule B) X)) :=
  (clockMove base Clock (compiledSeed X)).thenDo (pullMove base (firstChart X).cellBack)

private theorem invert_input : (invertInput X base).thenDo (compiledInput X base) =
    Move.id ((withClocks Clock).obj (pull base (compiledSeed X))) := by
  change ((clockMove base Clock (compiledSeed X)).thenDo
    (pullMove base ((firstChart X).cellBack.thenDo (firstChart X).cellMove))).thenDo
    (clockBack base (compiledSeed X) Clock) = _
  exact (congrArg (fun move => ((clockMove base Clock (compiledSeed X)).thenDo (pullMove base move)).thenDo
    (clockBack base (compiledSeed X) Clock)) (firstChart X).cellBack_cellMove).trans
    (Subtype.ext (Map.equal_of_apply_eq (clockIso base Clock (compiledSeed X)).backward_forward))

private theorem enter_leave : (enter X base).thenDo (leave X base) = Move.id (pull base (compiledAttachment X)) :=
  Subtype.ext (Map.equal_of_apply_eq (compiledIso X base).backward_forward)

private theorem leave_enter : (leave X base).thenDo (enter X base) = Move.id (compiledStage X base).after :=
  Subtype.ext (Map.equal_of_apply_eq (compiledIso X base).forward_backward)

private theorem leave_seed : (compiledStage X base).inclusion.thenDo (leave X base) = pullMove base (seedLeg (rule B) X) := by
  have named := congrArg (fun move => move.thenDo (leave X base)) (enter_seed X base)
  exact named.symm.trans (congrArg ((pullMove base (seedLeg (rule B) X)).thenDo) (enter_leave X base))

private theorem leave_cell : (compiledStage X base).operation.thenDo (leave X base) =
    (invertInput X base).thenDo (pullMove base (cellLeg (rule B) X)) := by
  have named := congrArg (fun move => ((invertInput X base).thenDo move).thenDo (leave X base)) (enter_cell X base)
  have original := congrArg (fun move => ((invertInput X base).thenDo (pullMove base (cellLeg (rule B) X))).thenDo move)
    (enter_leave X base)
  have inverse := congrArg (fun move => (move.thenDo (compiledStage X base).operation).thenDo (leave X base))
    (invert_input X base)
  exact inverse.symm.trans (named.symm.trans original)

variable (target : Algebra (signature N))

abbrev action := pathInputGuardedAction N
abbrev SeedMaps := Space (pull base (compiledSeed X)).project target.carrier.project
abbrev AttachmentMaps := Space (pull base (compiledAttachment X)).project target.carrier.project
abbrev CellMaps := Space (pull base (rawCell (rule B) X)).project target.carrier.project

def cellEvaluation : Map (SeedMaps X base target) (CellMaps X base target) :=
  ((action (N := N)).input.apply.thenMap (post target.operation)).thenMap (pre (compiledInput X base))

/-- The relative extension cube reads the original pulled seed and
    attachment, and demands the actual operation on the pulled cell. -/
structure AttachmentCube (d : Nat) where
  before : (SeedMaps X base target).At d
  after : (AttachmentMaps X base target).At d
  seed : (pre (pullMove base (seedLeg (rule B) X))).apply after = before
  cell : (pre (pullMove base (cellLeg (rule B) X))).apply after = (cellEvaluation X base target).apply before

namespace AttachmentCube

variable {X base target} {d : Nat}

theorem ext {first next : AttachmentCube X base target d}
    (before : first.before = next.before) (after : first.after = next.after) : first = next := by
  cases first
  cases next
  cases before
  cases after
  rfl

def restrict (cube : AttachmentCube X base target d) {e : Nat} (sub : CubeSub d e) : AttachmentCube X base target e where
  before := (SeedMaps X base target).restrict cube.before sub
  after := (AttachmentMaps X base target).restrict cube.after sub
  seed := ((pre (pullMove base (seedLeg (rule B) X))).natural cube.after sub).symm.trans
    (congrArg (fun value => (SeedMaps X base target).restrict value sub) cube.seed)
  cell := ((pre (pullMove base (cellLeg (rule B) X))).natural cube.after sub).symm.trans
    ((congrArg (fun value => (CellMaps X base target).restrict value sub) cube.cell).trans
      ((cellEvaluation X base target).natural cube.before sub))

def read (cube : StageCube (pathInputGuardedAction N) (compiledStage X base) target d) :
    AttachmentCube X base target d where
  before := cube.before
  after := (pre (enter X base)).apply cube.after
  seed := (congrArg (fun move => (pre move).apply cube.after) (enter_seed X base)).trans cube.seed
  cell := (congrArg (fun move => (pre move).apply cube.after) (enter_cell X base)).trans
    (congrArg (pre (compiledInput X base)).apply cube.operations)

def name (cube : AttachmentCube X base target d) : StageCube (pathInputGuardedAction N) (compiledStage X base) target d where
  before := cube.before
  after := (pre (leave X base)).apply cube.after
  seed := (congrArg (fun move => (pre move).apply cube.after) (leave_seed X base)).trans cube.seed
  operations := (congrArg (fun move => (pre move).apply cube.after) (leave_cell X base)).trans
    ((congrArg (pre (invertInput X base)).apply cube.cell).trans
      (congrArg (fun move => (pre move).apply ((post target.operation).apply
        ((pathInputGuardedAction N).input.apply.apply cube.before))) (invert_input X base)))

theorem name_read (cube : StageCube (pathInputGuardedAction N) (compiledStage X base) target d) :
    (read cube).name = cube :=
  StageCube.ext rfl (congrArg (fun move => (pre move).apply cube.after) (leave_enter X base))

theorem read_name (cube : AttachmentCube X base target d) : read cube.name = cube :=
  ext rfl (congrArg (fun move => (pre move).apply cube.after) (enter_leave X base))

end AttachmentCube

def AttachmentCubes : Context.{u} where
  At := AttachmentCube X base target
  restrict cube sub := cube.restrict sub
  identity cube := AttachmentCube.ext ((SeedMaps X base target).identity cube.before)
    ((AttachmentMaps X base target).identity cube.after)
  compose cube first next := AttachmentCube.ext ((SeedMaps X base target).compose cube.before first next)
    ((AttachmentMaps X base target).compose cube.after first next)
  congruent := by
    intro d e cube first next same
    exact AttachmentCube.ext ((SeedMaps X base target).congruent cube.before same)
      ((AttachmentMaps X base target).congruent cube.after same)

def stageIso : Iso (StageMaps (pathInputGuardedAction N) (compiledStage X base) target) (AttachmentCubes X base target) where
  forward := ⟨AttachmentCube.read, fun cube sub => AttachmentCube.ext rfl ((pre (enter X base)).natural cube.after sub)⟩
  backward := ⟨AttachmentCube.name, fun cube sub => StageCube.ext rfl ((pre (leave X base)).natural cube.after sub)⟩
  backward_forward := AttachmentCube.name_read
  forward_backward := AttachmentCube.read_name

variable {O : OrdinalShape.{u}} {start : O.Index} (noLast : ∀ stage, ∃ later, O.before stage later)
    (least : ∀ stage, O.atOrBefore start stage)

private abbrev stageRestriction := SignatureNativeEnrichedRelativeAlgebra.iso (pathInputGuardedAction N)
  (compiledStage X base) target least (completion X base noLast)

/-- In every exterior degree, maps from the completed vertical algebra
    are exactly the relative extension cubes of the pulled compiled
    attachment, with both original leg equations. -/
def completionIso : Iso
    (StrictMaps (pathInputGuardedAction N).input (completion X base (start := start) noLast).algebra target)
    (AttachmentCubes X base target) where
  forward := (stageRestriction X base target noLast least).forward.thenMap (stageIso X base target).forward
  backward := (stageIso X base target).backward.thenMap (stageRestriction X base target noLast least).backward
  backward_forward cube :=
    (congrArg (stageRestriction X base target noLast least).backward.apply
      ((stageIso X base target).backward_forward _)).trans ((stageRestriction X base target noLast least).backward_forward cube)
  forward_backward data :=
    (congrArg (stageIso X base target).forward.apply
      ((stageRestriction X base target noLast least).forward_backward _)).trans ((stageIso X base target).forward_backward data)

end
end NatCubical.Glue.Sections.SignatureNativeVerticalBaseChangeMapCubes
