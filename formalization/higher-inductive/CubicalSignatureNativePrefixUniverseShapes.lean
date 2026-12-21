import CubicalSignatureNativePrefixUniversePaths
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseShapes

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniversePaths (pathsOver trajectory trajectory_lower trajectory_upper trajectory_graph trajectory_projects)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} (S : Shape P)

abbrev paths : Paths (SignatureNativePrefixUniversePaths.extendedCarrier (S := S)) := pathsOver (S := S)

/-- Existing evaluated expressions keep all earlier models and paths literally. -/
def weaken (T : Shape P) : Shape (paths S) where
  space X := T.space X.old
  change f := T.change f.old
  change_id X := T.change_id X.old
  change_comp f g := T.change_comp f.old g.old
  motion f := T.motion f.old
  motion_lower f := T.motion_lower f.old
  motion_upper f := T.motion_upper f.old
  motion_graph f := T.motion_graph f.old

def weakenMap {T U : Shape P} (term : Morphism T U) : Morphism (weaken S T) (weaken S U) where
  map X := term.map X.old
  natural f := term.natural f.old
  preserves f := term.preserves f.old

/-- The newly selected small total space has evaluation on the whole enlarged mapping path. -/
def declaredTotal : Shape (paths S) where
  space X := X.total
  change f := f.value.value
  change_id _ := rfl
  change_comp _ _ := rfl
  motion f := trajectory f
  motion_lower f := trajectory_lower f
  motion_upper f := trajectory_upper f
  motion_graph f := trajectory_graph f

def declaredProjection : Morphism (declaredTotal S) (weaken S S) where
  map X := X.projection
  natural f := Map.equal_of_apply_eq fun point => (f.value.over point).symm
  preserves f := (trajectory_projects f).symm

/-- Compiled arities of the old model and their witnesses remain available
    after an actual dependent universe declaration. -/
def weakenGenerated : {T : Shape P} → Generated P T → Generated (paths S) (weaken S T)
  | _, .index => .index
  | _, .total => .total
  | _, .fixed K => .fixed K
  | _, .paths body => .paths (weakenGenerated body)
  | _, .products part entries => .products (fun j => weaken S (part j))
      (fun j => weakenGenerated (entries j))
  | _, .compatible l r left right common =>
      .compatible (weakenMap S l) (weakenMap S r)
        (weakenGenerated left) (weakenGenerated right) (weakenGenerated common)
  | _, .table q coordinate body =>
      .table q (weakenMap S coordinate) (weakenGenerated body)
  | _, .guard parameter face body =>
      .guard (weakenMap S parameter) face (weakenGenerated body)

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseShapes
