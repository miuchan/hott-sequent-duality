import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativePrefixSigmaEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (first : Endpoint S) (second : Over first) (lower : Motions first)

/-- The actual upper diagram lives on the total of the lower family,
    with the lower family's given whole trajectory. -/
def upperEndpoint : Endpoint (total first lower) where
  family := second.family
  change := second.change
  map_id := second.map_id
  map_comp := second.map_comp

variable (upper : Motions (upperEndpoint first second lower))

private abbrev forward (X : C.Obj) := pack (first.family X) (second.family X)
private abbrev reverse (X : C.Obj) := unpack (first.family X) (second.family X)

section Motion

variable {X Y : C.Obj} (f : C.Hom X Y)

private def moved : Map ((sigma first second).family (P f).apex).family.total (paths ((sigma first second).family Y).family.total) :=
  ((reverse first second (P f).apex).thenMap (upper.value f)).thenMap (applyPaths (forward first second Y))

private theorem moved_projects :
    (moved first second lower upper f).thenMap (applyPaths ((sigma first second).family Y).family.projection) =
      ((sigma first second).family (P f).apex).family.projection.thenMap (S.motion f) := by
  have firstRead := congrArg (fun move =>
    ((reverse first second (P f).apex).thenMap move).thenMap
      (applyPaths (first.family Y).family.projection)) (upper.projects f)
  have secondRead := congrArg (fun move => ((reverse first second (P f).apex).thenMap
    (second.family (P f).apex).family.projection).thenMap move) (lower.projects f)
  exact firstRead.trans secondRead

private theorem moved_end (side : Bool) (read : Map (second.family (P f).apex).family.total (second.family Y).family.total)
    (atEnd : (upper.value f).thenMap (endpoint (second.family Y).family.total side) = read) :
    (moved first second lower upper f).thenMap (endpoint ((sigma first second).family Y).family.total side) =
      ((reverse first second (P f).apex).thenMap read).thenMap (forward first second Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (reverse first second (P f).apex).apply point
  exact ((forward first second Y).natural ((upper.value f).apply original) (CubeSub.close side)).trans
    (congrArg (forward first second Y).apply (congrArg (fun move => move.apply original) atEnd))

private theorem moved_graph :
    ((sigma first second).change (P f).graph).value.thenMap (moved first second lower upper f) =
      ((sigma first second).change f).value.thenMap (constant ((sigma first second).family Y).family.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (reverse first second X).apply point
  let final := (second.change f).value.apply original
  exact (congrArg (forward first second Y).apply
      (congrArg (fun move => move.apply original) (upper.graph f))).trans
    ((forward first second Y).natural final CubeSub.weaken).symm

end Motion

/-- The sum follows the entire trajectory of the nested upper value.
    Only the component trajectories are required. The lower one is the
    specified base action of that upper motion. -/
def sigmaMotions : Motions (sigma first second) where
  value := moved first second lower upper
  projects := moved_projects first second lower upper
  lower f := moved_end first second lower upper f false _ (upper.lower f)
  upper f := moved_end first second lower upper f true _ (upper.upper f)
  graph := moved_graph first second lower upper

/-- Reading the entire summed path in nested coordinates recovers the
    original upper trajectory, including its actual lower member. -/
theorem sigmaMotions_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((sigmaMotions first second lower upper).value f).thenMap
      (applyPaths (unpack (first.family Y) (second.family Y))) =
      (unpack (first.family (P f).apex) (second.family (P f).apex)).thenMap (upper.value f) :=
  Map.equal_of_apply_eq fun _ => rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints
