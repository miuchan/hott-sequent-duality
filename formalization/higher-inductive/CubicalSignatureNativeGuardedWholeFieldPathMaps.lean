import CubicalSignatureNativeGuardedWholeFieldPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedWholeFieldPathMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow diagram pathValue_full)
open SignatureNativeGuardedStationaryFieldPaths (Field model)
open SignatureNativeGuardedWholeFieldPaths (Whole realize left right trajectory realized_trajectory ofModel variableClockMap)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureAlgebraMapCubes (forget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

abbrev path (X : old.models.Obj) := old.paths (old.models.id X)

/-- An old arrow acts on the two actual identity mapping paths when it
    preserves both endpoints and the whole relevant arity and result
    trajectories. The action itself is in the original earlier category. -/
structure PathArrow {X Y : old.models.Obj} (f : old.models.Hom X Y) where
  value : old.models.Hom (path X).apex (path Y).apex
  lower : old.models.thenDo value (path Y).left = old.models.thenDo (path X).left f
  upper : old.models.thenDo value (path Y).right = old.models.thenDo (path X).right f
  arity : (rule.input.change value).thenMap (rule.input.motion (old.models.id Y)) =
    (rule.input.motion (old.models.id X)).thenMap (applyPaths (rule.input.change f))
  result : (entry.change value).value.thenMap (motion.value (old.models.id Y)) =
    (motion.value (old.models.id X)).thenMap (applyPaths (entry.change f).value)

/-- A strict functorial action on actual identity paths for a rule's
    input and result diagrams, with both actual evaluations marked. -/
structure Actions where
  arrow : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), PathArrow rule f
  identity : ∀ X, (arrow (old.models.id X)).value = old.models.id (path X).apex
  compose : ∀ {X Y Z : old.models.Obj} (f : old.models.Hom X Y) (g : old.models.Hom Y Z),
    (arrow (old.models.thenDo f g)).value = old.models.thenDo (arrow f).value (arrow g).value
  upperMarked : ∀ X, old.Marked (path X).right

variable {rule} {X Y : old.models.Obj} {f : old.models.Hom X Y} (move : PathArrow rule f)
  {first next : Field rule X} {otherFirst otherNext : Field rule Y}
  (initial : Whole first next) (other : Whole otherFirst otherNext)

/-- Preserve the actual field on the whole exterior cylinder. -/
abbrev Preserves := ∀ {d} (point : (Cylinder (rule.input.space X)).At d),
    (entry.change f).value.apply (initial.value.apply point) =
      other.value.apply ((rule.input.change f).apply point.1, point.2)

private theorem trajectory_reads (preserves : Preserves (f := f) initial other) :
    (trajectory initial).thenMap (applyPaths (entry.change f).value) =
      (rule.input.change move.value).thenMap (trajectory other) := by
  apply Map.equal_of_apply_eq
  intro d point
  let moving := (variableClockMap (rule.input.space X)).apply ((rule.input.motion (old.models.id X)).apply point)
  exact (preserves moving).trans (congrArg other.value.apply
    (Prod.ext (congrArg (fun map => map.apply point) move.arity).symm rfl))

variable (names : Naming entry motion)

private theorem name_index :
    ((realize initial names).value.thenMap (entry.change move.value).value).thenMap (entry.family (path Y).apex).family.projection =
      ((rule.input.change move.value).thenMap (realize other names).value).thenMap (entry.family (path Y).apex).family.projection :=
  (Map.equal_of_apply_eq fun point => (entry.change move.value).over ((realize initial names).value.apply point)).trans
    ((congrArg (fun map => map.thenMap (D.change move.value)) (realize initial names).over).trans
      ((rule.result.natural move.value).trans
        (congrArg (rule.input.change move.value).thenMap (realize other names).over).symm))

private theorem name_cap
    (bottom : first.value.thenMap (entry.change f).value = (rule.input.change f).thenMap otherFirst.value) :
    ((realize initial names).value.thenMap (entry.change move.value).value).thenMap (entry.change (path Y).left).value =
      ((rule.input.change move.value).thenMap (realize other names).value).thenMap (entry.change (path Y).left).value := by
  let start := (realize initial names).value
  have enter := (congrArg start.thenMap (entry.map_comp move.value (path Y).left)).symm.trans
    ((congrArg (fun arrow => start.thenMap (entry.change arrow).value) move.lower).trans
      (congrArg start.thenMap (entry.map_comp (path X).left f)))
  have reads := (congrArg (fun value => value.thenMap (entry.change f).value) (left initial names).preserves).trans
    (congrArg (rule.input.change (path X).left).thenMap bottom)
  have leave := (congrArg (fun value => value.thenMap otherFirst.value) (rule.input.change_comp (path X).left f)).symm.trans
    ((congrArg (fun arrow => (rule.input.change arrow).thenMap otherFirst.value) move.lower.symm).trans
      ((congrArg (fun value => value.thenMap otherFirst.value) (rule.input.change_comp move.value (path Y).left)).trans
        (congrArg (rule.input.change move.value).thenMap (left other names).preserves).symm))
  exact enter.trans (reads.trans leave)

/-- An actual old path action lifts through the guarded realization if
    the lower fields and the entire original exterior path agree. -/
def map (bottom : first.value.thenMap (entry.change f).value = (rule.input.change f).thenMap otherFirst.value)
    (preserves : Preserves (f := f) initial other) : Arrow (realize initial names) (realize other names) where
  old := move.value
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    apply names.ext (old.models.id Y)
    · exact congrArg (fun map => map.apply point) (name_index move initial other names)
    · exact congrArg (fun map => map.apply point) (name_cap move initial other names bottom)
    · let start := (realize initial names).value
      have whole := (congrArg start.thenMap move.result).trans
        ((congrArg (fun map => map.thenMap (applyPaths (entry.change f).value)) (realized_trajectory initial names)).trans
          ((trajectory_reads move initial other preserves).trans
            (congrArg (rule.input.change move.value).thenMap (realized_trajectory other names)).symm))
      exact congrArg (fun map => map.apply point) whole

section Constant

variable (target : Model rule)

def constant : Whole (ofModel target) (ofModel target) where
  value := (forget (rule.input.space target.old) 1).thenMap target.value
  index := congrArg (forget (rule.input.space target.old) 1).thenMap target.over
  boundary point _ := congrArg (fun f => f.apply point) target.onBoundary
  lower := rfl
  upper := rfl

/-- Realizing a stationary exterior field agrees strictly with the
    canonical guarded mapping path used in stationary completion. -/
theorem constant_realize : realize (constant target) names = (diagram names (Arrow.id target)).apex := by
  let first := realize (constant target) names
  let other := (diagram names (Arrow.id target)).apex
  have same : first.value = other.value := by
    apply Map.equal_of_apply_eq
    intro d point
    apply names.ext (old.models.id target.old)
    · exact congrArg (fun f => f.apply point) (first.over.trans other.over.symm)
    · exact congrArg (fun f => f.apply point) ((left (constant target) names).preserves.trans
        (diagram names (Arrow.id target)).left.preserves.symm)
    · exact congrArg (fun f => f.apply point) ((realized_trajectory (constant target) names).trans
        (pathValue_full names (Arrow.id target)).symm)
  cases first
  cases other
  congr

end Constant

end
end NatCubical.Glue.Sections.SignatureNativeGuardedWholeFieldPathMaps
