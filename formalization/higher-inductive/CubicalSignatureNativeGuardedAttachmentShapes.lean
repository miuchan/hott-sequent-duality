import CubicalSignatureNativeGuardedAttachmentCandidates

namespace NatCubical.Glue.Sections.SignatureNativeGuardedAttachmentShapes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue oldLeg newLeg fits)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativePrefixCellAttachment (descend glue)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

private abbrev named := attachment rule
private abbrev seedShape := total entry motion

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

private theorem agrees :
    (guardValue rule (P.paths f).apex).thenMap ((seedShape (entry := entry) (motion := motion)).motion f |>.thenMap
      (applyPaths (oldLeg rule Y))) =
    (includeGuard rule (P.paths f).apex).thenMap ((rule.input.motion f).thenMap (applyPaths (newLeg rule Y))) :=
  (congrArg (fun map => map.thenMap (applyPaths (oldLeg rule Y))) (rule.boundary.preserves f)).trans
    ((congrArg (rule.guard.motion f).thenMap (congrArg applyPaths (glue (includeGuard rule Y) (guardValue rule Y)))).trans
      (congrArg (fun map => map.thenMap (applyPaths (newLeg rule Y))) (rule.includeGuard.preserves f).symm))

/-- Move the literal quotient pushout by the entire original guard,
    old value and new constructor paths. -/
def trajectory : Map ((named rule).total (P.paths f).apex) (paths ((named rule).total Y)) :=
  descend (includeGuard rule (P.paths f).apex) (guardValue rule (P.paths f).apex)
    (motion.value f |>.thenMap (applyPaths (oldLeg rule Y)))
    ((rule.input.motion f).thenMap (applyPaths (newLeg rule Y))) (agrees rule f)

theorem trajectory_old :
    (oldLeg rule (P.paths f).apex).thenMap (trajectory rule f) =
      (motion.value f).thenMap (applyPaths (oldLeg rule Y)) := rfl

theorem trajectory_new :
    (newLeg rule (P.paths f).apex).thenMap (trajectory rule f) =
      (rule.input.motion f).thenMap (applyPaths (newLeg rule Y)) := rfl

private theorem atEnd {A E : Context.{u}} (map : Map A E) (side : Bool) :
    (applyPaths map).thenMap (endpoint E side) = (endpoint A side).thenMap map :=
  Map.equal_of_apply_eq fun point => map.natural point (CubeSub.close side)

private theorem constant_natural {A E : Context.{u}} (map : Map A E) :
    (constant A).thenMap (applyPaths map) = map.thenMap (constant E) :=
  Map.equal_of_apply_eq fun point => (map.natural point CubeSub.weaken).symm

theorem trajectory_lower :
    (trajectory rule f).thenMap (endpoint ((named rule).total Y) false) =
      ((named rule).map (P.paths f).left).value.thenMap ((named rule).map f).value := by
  apply SignatureNativePrefixCellAttachment.ext (includeGuard rule (P.paths f).apex) (guardValue rule (P.paths f).apex)
  · exact (congrArg (motion.value f).thenMap (atEnd (oldLeg rule Y) false)).trans
      (congrArg (fun move => move.thenMap (oldLeg rule Y)) (motion.lower f))
  · exact (congrArg (rule.input.motion f).thenMap (atEnd (newLeg rule Y) false)).trans
      (congrArg (fun move => move.thenMap (newLeg rule Y)) (rule.input.motion_lower f))

theorem trajectory_upper :
    (trajectory rule f).thenMap (endpoint ((named rule).total Y) true) =
      ((named rule).map (P.paths f).right).value := by
  apply SignatureNativePrefixCellAttachment.ext (includeGuard rule (P.paths f).apex) (guardValue rule (P.paths f).apex)
  · exact (congrArg (motion.value f).thenMap (atEnd (oldLeg rule Y) true)).trans
      (congrArg (fun move => move.thenMap (oldLeg rule Y)) (motion.upper f))
  · exact (congrArg (rule.input.motion f).thenMap (atEnd (newLeg rule Y) true)).trans
      (congrArg (fun move => move.thenMap (newLeg rule Y)) (rule.input.motion_upper f))

theorem trajectory_graph :
    ((named rule).map (P.paths f).graph).value.thenMap (trajectory rule f) =
      ((named rule).map f).value.thenMap (constant ((named rule).total Y)) := by
  apply SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X)
  · exact (congrArg (fun move => move.thenMap (applyPaths (oldLeg rule Y))) (motion.graph f)).trans
      (congrArg (entry.change f).value.thenMap (constant_natural (oldLeg rule Y)))
  · exact (congrArg (fun move => move.thenMap (applyPaths (newLeg rule Y))) (rule.input.motion_graph f)).trans
      (congrArg (rule.input.change f).thenMap (constant_natural (newLeg rule Y)))

theorem trajectory_index :
    (trajectory rule f).thenMap (applyPaths ((named rule).project Y)) =
      ((named rule).project (P.paths f).apex).thenMap (D.motion f) := by
  apply SignatureNativePrefixCellAttachment.ext (includeGuard rule (P.paths f).apex) (guardValue rule (P.paths f).apex)
  · exact motion.projects f
  · exact (rule.result.preserves f).symm

/-- The actual literal attachment is an evaluated arity in its old prefix. -/
def shape : Shape P.paths where
  space := (named rule).total
  change f := ((named rule).map f).value
  change_id := (named rule).map_id
  change_comp := (named rule).map_comp
  motion := trajectory rule
  motion_lower := trajectory_lower rule
  motion_upper := trajectory_upper rule
  motion_graph := trajectory_graph rule

def base : Morphism (shape rule) D where
  map := (named rule).project
  natural f := Map.equal_of_apply_eq fun point => (((named rule).map f).over point).symm
  preserves f := (trajectory_index rule f).symm

def seed : Morphism (total entry motion) (shape rule) where
  map := oldLeg rule
  natural _ := rfl
  preserves f := (trajectory_old rule f).symm

/-- The original constructor is retained as an actual whole-motion morphism. -/
def cell : Morphism rule.input (shape rule) where
  map := newLeg rule
  natural _ := rfl
  preserves f := (trajectory_new rule f).symm

theorem cell_over : (cell rule).thenMap (base rule) = rule.result := Morphism.ext rfl

theorem seed_over : (seed rule).thenMap (base rule) = projection entry motion := Morphism.ext rfl

theorem cell_guard : rule.boundary.thenMap (seed rule) = rule.includeGuard.thenMap (cell rule) :=
  Morphism.ext (funext fun X => glue (includeGuard rule X) (guardValue rule X))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedAttachmentShapes
