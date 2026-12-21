import CubicalSignatureNativeDependentMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeArityMotions

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (model left right graph indexTrajectory totalTrajectory
  indexTrajectory_lower indexTrajectory_upper indexGraph_trajectory trajectory_lower trajectory_upper
  trajectory_graph trajectory_projects)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

/-- A native arity that evaluates on the actual dependent mapping path of every prefix map. -/
structure Shape (B : Context.{u}) where
  space : Model B → Context.{u}
  change : ∀ {X Y}, Arrow X Y → Map (space X) (space Y)
  change_id : ∀ X, change (Arrow.id X) = Map.identityMap (space X)
  change_comp : ∀ {X Y Z} (first : Arrow X Y) (next : Arrow Y Z),
    change (first.thenMap next) = (change first).thenMap (change next)
  motion : ∀ {X Y} (f : Arrow X Y), Map (space (model f)) (paths (space Y))
  motion_lower : ∀ {X Y} (f : Arrow X Y),
    (motion f).thenMap (endpoint (space Y) false) = (change (left f)).thenMap (change f)
  motion_upper : ∀ {X Y} (f : Arrow X Y),
    (motion f).thenMap (endpoint (space Y) true) = change (right f)
  motion_graph : ∀ {X Y} (f : Arrow X Y),
    (change (graph f)).thenMap (motion f) = (change f).thenMap (BrownMappingPaths.constant (space Y))

variable {B : Context.{u}}

/-- An evaluated expression takes the same whole trajectory as its input maps. -/
structure Morphism (source target : Shape B) where
  map : ∀ X, Map (source.space X) (target.space X)
  natural : ∀ {X Y} (f : Arrow X Y),
    (map X).thenMap (target.change f) = (source.change f).thenMap (map Y)
  preserves : ∀ {X Y} (f : Arrow X Y),
    (map (model f)).thenMap (target.motion f) = (source.motion f).thenMap (applyPaths (map Y))

namespace Morphism

variable {A C D : Shape B}

theorem ext {one next : Morphism A C} (same : one.map = next.map) : one = next := by
  cases one
  cases next
  cases same
  rfl

def id (shape : Shape B) : Morphism shape shape where
  map X := Map.identityMap (shape.space X)
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def thenMap (first : Morphism A C) (next : Morphism C D) : Morphism A D where
  map X := (first.map X).thenMap (next.map X)
  natural {X Y} f := (congrArg (first.map X).thenMap (next.natural f)).trans
    (congrArg (fun value => value.thenMap (next.map Y)) (first.natural f))
  preserves {_X Y} f := (congrArg (first.map (model f)).thenMap (next.preserves f)).trans
    (congrArg (fun value => value.thenMap (applyPaths (next.map Y))) (first.preserves f))

end Morphism

/-- An external parameter remains fixed during a native motion. -/
def constant (B : Context.{u}) (K : Context.{u}) : Shape B where
  space _ := K
  change _ := Map.identityMap K
  change_id _ := rfl
  change_comp _ _ := rfl
  motion _ := BrownMappingPaths.constant K
  motion_lower _ := BrownMappingPaths.constant_endpoint K false
  motion_upper _ := BrownMappingPaths.constant_endpoint K true
  motion_graph _ := rfl

def indices (B : Context.{u}) : Shape B where
  space X := X.index.family.total
  change f := f.index.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := indexTrajectory f
  motion_lower := indexTrajectory_lower
  motion_upper := indexTrajectory_upper
  motion_graph f := Map.equal_of_apply_eq (indexGraph_trajectory f)

def totals (B : Context.{u}) : Shape B where
  space X := X.total.family.total
  change f := f.total.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := totalTrajectory f
  motion_lower := trajectory_lower
  motion_upper := trajectory_upper
  motion_graph f := Map.equal_of_apply_eq (trajectory_graph f)

def projection (B : Context.{u}) : Morphism (totals B) (indices B) where
  map X := X.projection.value
  natural f := congrArg FamilyMap.value f.commutes
  preserves f := (trajectory_projects f).symm

end
end NatCubical.Glue.Sections.SignatureNativeArityMotions
