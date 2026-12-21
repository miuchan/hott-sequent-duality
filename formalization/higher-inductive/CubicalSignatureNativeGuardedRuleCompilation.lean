import CubicalSignatureNativeArityMotions
import CubicalSignatureNativeGuardedMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRuleCompilation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow category)
open SignatureNativeDependentMappingPaths (model left right graph)
open SignatureNativeArityMotions (Shape Morphism constant indices totals projection)
open SignatureNativeGuardedCellModels (Arity Rule)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedMappingPaths (PathEvaluation)
open SignatureNativeGuardedCellFilling (pullFace faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {K : Context.{u}} (input : Shape B)
  (parameter : Morphism input (constant B K)) (face : CofibrantParameterFace Cofibrations.original K)

/-- The written external guard is pulled to the actual selected parameter at each native model. -/
def arity : Arity (category B) where
  space := input.space
  change := input.change
  change_id := input.change_id
  change_comp := input.change_comp
  face X := pullFace face (parameter.map X)
  face_change {X _Y} f {_d} point :=
    congrArg face.extent (congrArg (fun (map : Map (input.space X) K) => map.apply point) (parameter.natural f)).symm

variable {X Y : Model B} (f : Arrow X Y)

theorem guard_path_active {d : Nat} (point : (faceContext ((arity input parameter face).face (model f))).At d) :
    ((arity input parameter face).face Y).Holds ((input.motion f).apply point.val) := by
  change face.Holds ((parameter.map Y).apply ((input.motion f).apply point.val))
  have stays : (parameter.map Y).apply ((input.motion f).apply point.val) =
      K.restrict ((parameter.map (model f)).apply point.val) CubeSub.weaken :=
    (congrArg (fun (map : Map (input.space (model f)) (paths K)) => map.apply point.val) (parameter.preserves f)).symm
  rw [stays]
  exact face.stable point.property CubeSub.weaken

def guardMotion : Map (faceContext ((arity input parameter face).face (model f)))
    (paths (faceContext ((arity input parameter face).face Y))) where
  apply point := ⟨(input.motion f).apply point.val, guard_path_active input parameter face f point⟩
  natural point sub := Subtype.ext ((input.motion f).natural point.val sub)

def guardShape : Shape B where
  space X := faceContext ((arity input parameter face).face X)
  change f := (arity input parameter face).guardMap f
  change_id := (arity input parameter face).guardMap_id
  change_comp := (arity input parameter face).guardMap_comp
  motion := guardMotion input parameter face
  motion_lower {_X _Y} f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (input.motion_lower f))
  motion_upper {_X _Y} f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (input.motion_upper f))
  motion_graph {_X _Y} f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (input.motion_graph f))

def guardInclusion : Morphism (guardShape input parameter face) input where
  map X := inclusion ((arity input parameter face).face X)
  natural f := ((arity input parameter face).guardMap_inclusion f).symm
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

section Compile

variable (result : Morphism input (indices B))
  (boundary : Morphism (guardShape input parameter face) (totals B))
  (over : ∀ X, (boundary.map X).thenMap X.projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (result.map X))

/-- Checked, trajectory-preserving result and boundary expressions produce a native rule. -/
def compile : Rule (nativeCarrier B) where
  arity := arity input parameter face
  index := result.map
  index_natural := result.natural
  boundary := boundary.map
  boundary_over := over
  boundary_natural := boundary.natural

/-- The whole pointwise evaluation follows from the expression laws, with no additional evaluator input. -/
def pathEvaluation : PathEvaluation (compile input parameter face result boundary over) f where
  arityPath := input.motion f
  arity_lower := input.motion_lower f
  arity_upper := input.motion_upper f
  arity_index := (result.preserves f).symm
  guardPath := guardMotion input parameter face f
  guard_arity := ((guardInclusion input parameter face).preserves f).symm
  guard_read := (boundary.preserves f).symm
  arity_graph := input.motion_graph f

end Compile

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRuleCompilation
