import CubicalSignatureNativeRecursiveLoopCell
import CubicalSignatureNativeDependentMappingPaths
import CubicalSignatureNativeGuardedMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveLoopMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRecursiveLoopCell (Cell rule Total Index arity guard guard_iff arityMap guardMap computedIndex boundary)
open SignatureNativeDependentMappingPaths
  (model left right graph totalTrajectory trajectory_lower trajectory_upper trajectory_projects trajectory_graph
    indexTrajectory)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u

noncomputable section

variable {B : Context.{u}} {X Y : SignatureNativeDependentSorts.Model B}
  (f : SignatureNativeDependentSorts.Arrow X Y)

/-- Move the recursive element and weaken the original interval coordinate along the new axis. -/
def arityTrajectory : Map (arity (model f)) (paths (arity Y)) where
  apply point := ((totalTrajectory f).apply point.1, (representable 1).restrict point.2 CubeSub.weaken)
  natural point sub := Prod.ext ((totalTrajectory f).natural point.1 sub)
    (restrict_weaken_lift (representable 1) point.2 sub)

theorem arityTrajectory_lower : (arityTrajectory f).thenMap (endpoint (arity Y) false) =
    (arityMap (left f)).thenMap (arityMap f) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (trajectory_lower f))
    (restrict_weaken_close (representable 1) point.2 false)

theorem arityTrajectory_upper : (arityTrajectory f).thenMap (endpoint (arity Y) true) = arityMap (right f) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (trajectory_upper f))
    (restrict_weaken_close (representable 1) point.2 true)

theorem arityTrajectory_index : (arityTrajectory f).thenMap (applyPaths (computedIndex Y)) =
    (computedIndex (model f)).thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.1) (trajectory_projects f)

private theorem onGuard {d : Nat} (point : (faceContext (guard (model f))).At d) :
    (guard Y).Holds ((arityTrajectory f).apply point.val) := by
  obtain ⟨side, named⟩ := (guard_iff point.val).mp point.property
  apply (guard_iff ((arityTrajectory f).apply point.val)).mpr
  refine ⟨side, (congrArg (fun time => (representable 1).restrict time CubeSub.weaken) named).trans ?_⟩
  cases side <;> rfl

/-- The arity trajectory restricts to the original union of signed faces as a whole path. -/
def guardTrajectory : Map (faceContext (guard (model f))) (paths (faceContext (guard Y))) where
  apply point := ⟨(arityTrajectory f).apply point.val, onGuard f point⟩
  natural point sub := Subtype.ext ((arityTrajectory f).natural point.val sub)

theorem guardTrajectory_inclusion : (guardTrajectory f).thenMap (applyPaths (inclusion (guard Y))) =
    (inclusion (guard (model f))).thenMap (arityTrajectory f) := rfl

theorem guardTrajectory_boundary : (guardTrajectory f).thenMap (applyPaths (boundary Y)) =
    (boundary (model f)).thenMap (totalTrajectory f) := rfl

theorem arityTrajectory_graph : (arityMap (graph f)).thenMap (arityTrajectory f) =
    (arityMap f).thenMap (constant (arity Y)) :=
  Map.equal_of_apply_eq fun point => Prod.ext (trajectory_graph f point.1) rfl

theorem guardTrajectory_graph : (guardMap (graph f)).thenMap (guardTrajectory f) =
    (guardMap f).thenMap (constant (faceContext (guard Y))) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (trajectory_graph f point.val.1) rfl)

/-- The actual loop rule evaluates on mapping paths without changing its original interval. -/
def evaluation : SignatureNativeGuardedMappingPaths.PathEvaluation (rule B) f where
  arityPath := arityTrajectory f
  arity_lower := arityTrajectory_lower f
  arity_upper := arityTrajectory_upper f
  arity_index := arityTrajectory_index f
  guardPath := guardTrajectory f
  guard_arity := guardTrajectory_inclusion f
  guard_read := guardTrajectory_boundary f
  arity_graph := arityTrajectory_graph f

section Factorization

open SignatureNativeGuardedCellModels (Arrow)

variable {B : Context.{u}} {source target : Cell B} (arrow : Arrow source target)

/-- Equip the actual two-sort mapping path with the recursive loop constructor. -/
def pathModel : Cell B := SignatureNativeGuardedMappingPaths.model arrow (evaluation arrow.old)

def pathLeft : Arrow (pathModel arrow) source :=
  SignatureNativeGuardedMappingPaths.left arrow (evaluation arrow.old)

def pathRight : Arrow (pathModel arrow) target :=
  SignatureNativeGuardedMappingPaths.right arrow (evaluation arrow.old)

def pathGraph : Arrow source (pathModel arrow) :=
  SignatureNativeGuardedMappingPaths.graph arrow (evaluation arrow.old)

theorem pathLeft_marked : SignatureNativeDependentSorts.Marked (pathLeft arrow).old :=
  SignatureNativeGuardedMappingPaths.left_marked arrow (evaluation arrow.old)

theorem pathGraph_left : (pathGraph arrow).thenMap (pathLeft arrow) = Arrow.id source :=
  SignatureNativeGuardedMappingPaths.graph_left arrow (evaluation arrow.old)

theorem pathGraph_right : (pathGraph arrow).thenMap (pathRight arrow) = arrow :=
  SignatureNativeGuardedMappingPaths.graph_right arrow (evaluation arrow.old)

/-- The whole chosen loop in the path model evaluates the original target loop
    along the element trajectory, with the original input clock held fixed. -/
theorem pathValue_trajectory {d : Nat} (point : (arity (pathModel arrow).old).At d) :
    (totalTrajectory arrow.old).apply ((pathModel arrow).value.apply point) =
      target.value.apply ((totalTrajectory arrow.old).apply point.1,
        (representable 1).restrict point.2 CubeSub.weaken) :=
  congrArg (fun map => map.apply point) (SignatureNativeGuardedMappingPaths.model_trajectory arrow (evaluation arrow.old))

end Factorization

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveLoopMappingPaths
