import CubicalSignatureBrownMappingPaths
import CubicalPresheafLineNaturality
import CubicalSignatureNativeArityMotions

namespace NatCubical.Glue.Sections.SignatureNativeArityMotionPaths

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureIdentityCompiler (Context)
open SignatureNativeArityMotions (Shape Morphism)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u

private theorem weaken_swap (d : Nat) :
    (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)).thenDo (swapFresh d) =
      (CubeSub.weaken : CubeSub d (d+1)).lift := by
  funext axis
  exact Fin.cases rfl (fun _ => rfl) axis

/-- Exchange the parameter of the motion and the parameter of the whole path. -/
def exchange (A : Presheaf.{u}) : Map (paths (paths A)) (paths (paths A)) where
  apply {d} point := A.restrict point (swapFresh d)
  natural {d e} point sub :=
    (A.compose point (swapFresh d) sub.lift.lift).trans
      ((congrArg (A.restrict point) (swap_lift_lift sub)).trans
        (A.compose point sub.lift.lift (swapFresh e)).symm)

/-- Apply an arity motion to an entire path, leaving the original path axis innermost. -/
def pathMotion {A D : Presheaf.{u}} (motion : Map A (paths D)) : Map (paths A) (paths (paths D)) :=
  (applyPaths motion).thenMap (exchange D)

theorem motion_endpoint {A D : Presheaf.{u}} (motion : Map A (paths D)) (side : Bool) :
    (pathMotion motion).thenMap (endpoint (paths D) side) =
      applyPaths (motion.thenMap (endpoint D side)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (D.compose (motion.apply point) (swapFresh d) (CubeSub.close side).lift).trans
    (congrArg (D.restrict (motion.apply point)) (swap_close_lift d side))

theorem endpoint_motion {A D : Presheaf.{u}} (motion : Map A (paths D)) (side : Bool) :
    (pathMotion motion).thenMap (applyPaths (endpoint D side)) = (endpoint A side).thenMap motion := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (D.compose (motion.apply point) (swapFresh d) (CubeSub.close side)).trans
    ((congrArg (D.restrict (motion.apply point)) (swap_close d side)).trans
      (motion.natural point (CubeSub.close side)))

theorem motion_constant {A D : Presheaf.{u}} (map : Map A D) :
    pathMotion (map.thenMap (constant D)) = (applyPaths map).thenMap (constant (paths D)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (D.compose (map.apply point) CubeSub.weaken (swapFresh d)).trans
    (congrArg (D.restrict (map.apply point)) (weaken_swap d))

theorem motion_precompose {A D E : Presheaf.{u}} (map : Map A D) (motion : Map D (paths E)) :
    pathMotion (map.thenMap motion) = (applyPaths map).thenMap (pathMotion motion) := rfl

theorem motion_postcompose {A D E : Presheaf.{u}} (motion : Map A (paths D)) (map : Map D E) :
    pathMotion (motion.thenMap (applyPaths map)) =
      (pathMotion motion).thenMap (applyPaths (applyPaths map)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact map.natural (motion.apply point) (swapFresh d)

private theorem lifted_weaken_swap (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (swapFresh d) =
      (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)) := by
  funext axis
  exact Fin.cases rfl (fun _ => rfl) axis

theorem constant_motion {A D : Presheaf.{u}} (motion : Map A (paths D)) :
    (constant A).thenMap (pathMotion motion) = motion.thenMap (applyPaths (constant D)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun value => D.restrict value (swapFresh d))
    (motion.natural point CubeSub.weaken)).symm.trans
      ((D.compose (motion.apply point) CubeSub.weaken.lift (swapFresh d)).trans
        (congrArg (D.restrict (motion.apply point)) (lifted_weaken_swap d)))

noncomputable section

variable {B : Context.{u}} {A D : Shape B}

/-- Entire cubical paths form an evaluated arity, with the two path axes distinguished. -/
def pathShape (shape : Shape B) : Shape B where
  space X := paths (shape.space X)
  change f := applyPaths (shape.change f)
  change_id X := congrArg applyPaths (shape.change_id X)
  change_comp f g := congrArg applyPaths (shape.change_comp f g)
  motion f := pathMotion (shape.motion f)
  motion_lower f := (motion_endpoint (shape.motion f) false).trans
    (congrArg applyPaths (shape.motion_lower f))
  motion_upper f := (motion_endpoint (shape.motion f) true).trans
    (congrArg applyPaths (shape.motion_upper f))
  motion_graph f := (motion_precompose (shape.change (SignatureNativeDependentMappingPaths.graph f))
    (shape.motion f)).symm.trans
      ((congrArg pathMotion (shape.motion_graph f)).trans (motion_constant (shape.change f)))

/-- Each signed endpoint is a morphism for the entire outer arity motion. -/
def endpointMorphism (shape : Shape B) (side : Bool) : Morphism (pathShape shape) shape where
  map X := endpoint (shape.space X) side
  natural f := Map.equal_of_apply_eq fun point => ((shape.change f).natural point (CubeSub.close side)).symm
  preserves f := (endpoint_motion (shape.motion f) side).symm

/-- Paths of a morphism preserve naturality and the whole motion square. -/
def pathMorphism (move : Morphism A D) : Morphism (pathShape A) (pathShape D) where
  map X := applyPaths (move.map X)
  natural f := congrArg applyPaths (move.natural f)
  preserves {_X Y} f := (motion_precompose (move.map (SignatureNativeDependentMappingPaths.model f))
    (D.motion f)).symm.trans
      ((congrArg pathMotion (move.preserves f)).trans (motion_postcompose (A.motion f) (move.map Y)))

/-- Reflexivity is an evaluated morphism, with constant paths in the inner coordinate. -/
def constantMorphism (shape : Shape B) : Morphism shape (pathShape shape) where
  map X := constant (shape.space X)
  natural f := Map.equal_of_apply_eq fun point => ((shape.change f).natural point CubeSub.weaken).symm
  preserves f := constant_motion (shape.motion f)

end

end NatCubical.Glue.Sections.SignatureNativeArityMotionPaths
