import CubicalSignatureNativePrefixExpressions
import CubicalSignatureNativeGuardedRuleCompilation

namespace NatCubical.Glue.Sections.SignatureNativePrefixRuleCompilation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals)
open SignatureNativeGuardedCellModels (Arity Rule)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativeGuardedCellFilling (pullFace faceContext inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {K : Context.{u}} (input : Shape P)
  (parameter : Morphism input (external P K)) (face : CofibrantParameterFace Cofibrations.original K)

/-- The written external guard is pulled to the actual selected parameter at each native model. -/
def arity : Arity C where
  space := input.space
  change := input.change
  change_id := input.change_id
  change_comp := input.change_comp
  face X := pullFace face (parameter.map X)
  face_change {X _Y} f {_d} point :=
    congrArg face.extent (congrArg (fun (map : Map (input.space X) K) => map.apply point) (parameter.natural f)).symm

variable {X Y : C.Obj} (f : C.Hom X Y)

theorem guard_path_active {d : Nat} (point : (faceContext ((arity input parameter face).face (P f).apex)).At d) :
    ((arity input parameter face).face Y).Holds ((input.motion f).apply point.val) := by
  change face.Holds ((parameter.map Y).apply ((input.motion f).apply point.val))
  have stays : (parameter.map Y).apply ((input.motion f).apply point.val) =
      K.restrict ((parameter.map (P f).apex).apply point.val) CubeSub.weaken :=
    (congrArg (fun (map : Map (input.space (P f).apex) (paths K)) => map.apply point.val) (parameter.preserves f)).symm
  rw [stays]
  exact face.stable point.property CubeSub.weaken

def guardMotion : Map (faceContext ((arity input parameter face).face (P f).apex))
    (paths (faceContext ((arity input parameter face).face Y))) where
  apply point := ⟨(input.motion f).apply point.val, guard_path_active input parameter face f point⟩
  natural point sub := Subtype.ext ((input.motion f).natural point.val sub)

def guardShape : Shape P where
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

variable (result : Morphism input (indices P))
  (boundary : Morphism (guardShape input parameter face) (totals P))
  (over : ∀ X, (boundary.map X).thenMap (carrier.obj X).projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (result.map X))

/-- Checked, trajectory-preserving result and boundary expressions produce a native rule. -/
def compile : Rule carrier where
  arity := arity input parameter face
  index := result.map
  index_natural := result.natural
  boundary := boundary.map
  boundary_over := over
  boundary_natural := boundary.natural

/-- The whole pointwise evaluation follows from the expression laws, with no additional evaluator input. -/
def pathEvaluation : Evaluation (compile input parameter face result boundary over) (P f) where
  arityPath := input.motion f
  arity_lower := input.motion_lower f
  arity_upper := input.motion_upper f
  arity_index := (result.preserves f).symm
  guardPath := guardMotion input parameter face f
  guard_arity := ((guardInclusion input parameter face).preserves f).symm
  guard_value := (boundary.preserves f).symm
  arity_graph := input.motion_graph f

end Compile

/-- Preserve existing verified native rules when using them as the first
    layer of a longer prefix. -/
def nativeEvaluation {B : Context.{u}} {rule : Rule (nativeCarrier B)}
    {X Y : SignatureNativeDependentSorts.Model B} {f : SignatureNativeDependentSorts.Arrow X Y}
    (evaluation : SignatureNativeGuardedMappingPaths.PathEvaluation rule f) :
    Evaluation rule (SignatureNativePrefixPaths.native B f) where
  arityPath := evaluation.arityPath
  arity_lower := evaluation.arity_lower
  arity_upper := evaluation.arity_upper
  arity_index := evaluation.arity_index
  arity_graph := evaluation.arity_graph
  guardPath := evaluation.guardPath
  guard_arity := evaluation.guard_arity
  guard_value := evaluation.guard_read

end
end NatCubical.Glue.Sections.SignatureNativePrefixRuleCompilation
