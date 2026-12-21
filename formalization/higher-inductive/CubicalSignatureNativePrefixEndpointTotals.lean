import CubicalSignatureNativePrefixCodeLineEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixEndpointTotals

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths readSame interpretedArrow)
open SignatureNativePrefixUniversePaths (apex trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (entry : Endpoint S)

/-- An interpreted display may supply its whole trajectory directly.
    Only the three declared readings and the projection of the entire
    trajectory are needed to use its total as an evaluated shape. -/
structure Motions where
  value : ∀ {X Y} (f : C.Hom X Y),
    Map (entry.family (P f).apex).family.total (paths (entry.family Y).family.total)
  projects : ∀ {X Y} (f : C.Hom X Y),
    (value f).thenMap (applyPaths (entry.family Y).family.projection) =
      (entry.family (P f).apex).family.projection.thenMap (S.motion f)
  lower : ∀ {X Y} (f : C.Hom X Y), (value f).thenMap (endpoint _ false) =
    ((entry.change (P f).left).value).thenMap (entry.change f).value
  upper : ∀ {X Y} (f : C.Hom X Y), (value f).thenMap (endpoint _ true) = (entry.change (P f).right).value
  graph : ∀ {X Y} (f : C.Hom X Y), ((entry.change (P f).graph).value).thenMap (value f) =
    (entry.change f).value.thenMap (constant ((entry.family Y).family.total))

private theorem read_projects {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (equal : F = G) :
    (readSame equal).thenMap F.family.projection = G.family.projection := by
  cases equal
  rfl

/-- Literal evaluation of the chosen mapping path supplies a trajectory
    on the same original family and hence an evaluated total. -/
def ofExact (exact : ExactPaths entry) : Motions entry where
  value f := (readSame (exact.family f)).thenMap (trajectory (interpretedArrow entry f))
  projects f :=
    (congrArg (readSame (exact.family f)).thenMap (trajectory_projects (interpretedArrow entry f))).trans
      (congrArg (fun map => map.thenMap (S.motion f)) (read_projects (exact.family f)))
  lower f :=
    (congrArg (readSame (exact.family f)).thenMap (trajectory_lower (interpretedArrow entry f))).trans
      (congrArg (fun map => map.thenMap (entry.change f).value) (exact.lower f))
  upper f :=
    (congrArg (readSame (exact.family f)).thenMap (trajectory_upper (interpretedArrow entry f))).trans (exact.upper f)
  graph f :=
    (congrArg (fun map => map.thenMap (trajectory (interpretedArrow entry f))) (exact.graph f)).trans
      (trajectory_graph (interpretedArrow entry f))

variable (motion : Motions entry)

def total : Shape P where
  space X := (entry.family X).family.total
  change f := (entry.change f).value
  change_id := entry.map_id
  change_comp := entry.map_comp
  motion := motion.value
  motion_lower := motion.lower
  motion_upper := motion.upper
  motion_graph := motion.graph

/-- This is the literal dependent projection of the chosen family,
    including on the complete motion of the original base. -/
def projection : Morphism (total entry motion) S where
  map X := (entry.family X).family.projection
  natural f := Map.equal_of_apply_eq fun point => ((entry.change f).over point).symm
  preserves f := (motion.projects f).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixEndpointTotals
