import CubicalSignatureNativeGeneratedPathReversal
import CubicalSignatureNativePrefixEndpointMotionSubstitution

namespace NatCubical.Glue.Sections.SignatureNativeReindexedEndpointPathActions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (entry : Endpoint D) (site : Morphism A D) (motion : Motions entry)

private abbrev pulledMotion := reindexMotions entry site motion
private abbrev result := total (reindex entry site) (pulledMotion entry site motion)

/-- The actual decoded value in a substituted family reads back to
    the original result on every motion, not just at the endpoints. -/
def reading : Morphism (result entry site motion) (total entry motion) where
  map X := (includeFamily entry site X).value
  natural f := (change_reads entry site f).symm
  preserves f := (reindexMotions_reads entry site motion f).symm

/-- The selected Cartesian chart transfers the exact path comparison
    through any supported result-index substitution. -/
theorem compatible {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    {target : C.Hom Y Y'} {apex : C.Hom (P f).apex (P g).apex}
    (base : Compatible f g target apex A) (value : Compatible f g target apex (total entry motion)) :
    Compatible f g target apex (result entry site motion) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((entry.family Y').family.reindexLift (site.map Y')).ext
  · exact congrArg (fun map => map.apply point)
      (SignatureNativeGeneratedPathSquares.observe (projection (reindex entry site) (pulledMotion entry site motion)) base)
  · exact congrArg (fun map => map.apply point)
      (SignatureNativeGeneratedPathSquares.observe (reading entry site motion) value)

/-- Reversing a substituted output reverses both its actual arity
    path and the original entire decoded value path. -/
theorem reverses {X Y : C.Obj} {f : C.Hom X Y} {flip : C.Hom (P f).apex (P f).apex}
    (base : Reverses f flip A) (value : Reverses f flip (total entry motion)) :
    Reverses f flip (result entry site motion) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((entry.family Y).family.reindexLift (site.map Y)).ext
  · exact congrArg (fun map => map.apply point)
      (SignatureNativeGeneratedPathReversal.observe (projection (reindex entry site) (pulledMotion entry site motion)) base)
  · exact congrArg (fun map => map.apply point)
      (SignatureNativeGeneratedPathReversal.observe (reading entry site motion) value)

end
end NatCubical.Glue.Sections.SignatureNativeReindexedEndpointPathActions
