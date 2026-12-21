import CubicalSignatureAdaptiveCoverLifting

import CubicalSignatureNativePrefixEndpointPathNames
import CubicalSignatureNativeUniversePathNames

namespace NatCubical.Glue.Sections.SignatureNativePrefixEndpointNamedPathComparison

open SignatureIdentityCompiler (Context)

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixUniversePaths
  (apex left right graph trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph graph_left apex_ext)
open SignatureNativeUniversePathNames (Name name name_base name_source name_whole maps_ext)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

open RoofLocalization (Functor)
open BrownMappingPaths (endpoint)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  (E : Endpoint S) (motion : Motions E) (named : Naming E motion) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev native := interpretedArrow E f
private abbrev family := E.family (P f).apex
private abbrev chosen := apex (native E f)

private def inputs : Name (native E f) (family E f).family.total where
  base := (family E f).family.projection
  source := (E.change (P f).left).value
  whole := motion.value f
  source_over := Map.equal_of_apply_eq fun point => (E.change (P f).left).over point
  whole_over := motion.projects f
  starts := motion.lower f

private def outputs : Request E f (chosen E f).total where
  base := (chosen E f).projection
  cap := (left (native E f)).value.value
  full := trajectory (native E f)
  cap_over := Map.equal_of_apply_eq fun point => (left (native E f)).value.over point
  full_over := trajectory_projects (native E f)
  starts := trajectory_lower (native E f)

abbrev toPath := name (native E f) (inputs E motion f)
abbrev fromPath := named.value f (outputs E f)

theorem to_base : (toPath E motion f).thenMap (chosen E f).projection = (family E f).family.projection :=
  name_base (native E f) (inputs E motion f)

theorem to_left : (toPath E motion f).thenMap (left (native E f)).value.value = (E.change (P f).left).value :=
  name_source (native E f) (inputs E motion f)

theorem to_whole : (toPath E motion f).thenMap (trajectory (native E f)) = motion.value f :=
  name_whole (native E f) (inputs E motion f)

theorem to_right : (toPath E motion f).thenMap (right (native E f)).value.value = (E.change (P f).right).value :=
  (congrArg (toPath E motion f).thenMap (trajectory_upper (native E f)).symm).trans
    ((congrArg (fun map => map.thenMap (endpoint _ true)) (to_whole E motion f)).trans (motion.upper f))

theorem to_graph : (E.change (P f).graph).value.thenMap (toPath E motion f) = (graph (native E f)).value.value := by
  apply maps_ext (native E f)
  · exact (congrArg (E.change (P f).graph).value.thenMap (to_base E motion f)).trans
      (Map.equal_of_apply_eq fun point => ((E.change (P f).graph).over point).trans
        ((graph (native E f)).value.over point).symm)
  · have first : (E.change (P f).graph).value.thenMap (E.change (P f).left).value =
        Map.identityMap (E.family X).family.total :=
      (E.map_comp (P f).graph (P f).left).symm.trans
        ((congrArg (fun g => (E.change g).value) (P f).graph_left).trans (E.map_id X))
    have next : (graph (native E f)).value.value.thenMap (left (native E f)).value.value =
        Map.identityMap (E.family X).family.total :=
      congrArg (fun g => g.value.value) (graph_left (native E f))
    exact (congrArg (E.change (P f).graph).value.thenMap (to_left E motion f)).trans (first.trans next.symm)
  · exact (congrArg (E.change (P f).graph).value.thenMap (to_whole E motion f)).trans
      ((motion.graph f).trans (trajectory_graph (native E f)).symm)

/-- An endpoint admitting whole compatible path names is isomorphic over
    its old arity to the native mapping-path apex, on every cube. The
    comparison commutes with the two evaluations and the constant graph. -/
def comparison : Iso (family E f).family.total (chosen E f).total where
  forward := toPath E motion f
  backward := fromPath E motion named f
  backward_forward point := named.ext f
    ((congrArg (fun map => map.apply ((toPath E motion f).apply point)) (named.atBase f (outputs E f))).trans
      (congrArg (fun map => map.apply point) (to_base E motion f)))
    ((congrArg (fun map => map.apply ((toPath E motion f).apply point)) (named.atCap f (outputs E f))).trans
      (congrArg (fun map => map.apply point) (to_left E motion f)))
    ((congrArg (fun map => map.apply ((toPath E motion f).apply point)) (named.atFull f (outputs E f))).trans
      (congrArg (fun map => map.apply point) (to_whole E motion f)))
  forward_backward point := apex_ext (native E f)
    ((congrArg (fun map => map.apply ((fromPath E motion named f).apply point)) (to_base E motion f)).trans
      (congrArg (fun map => map.apply point) (named.atBase f (outputs E f))))
    ((congrArg (fun map => map.apply ((fromPath E motion named f).apply point)) (to_left E motion f)).trans
      (congrArg (fun map => map.apply point) (named.atCap f (outputs E f))))
    ((congrArg (fun map => map.apply ((fromPath E motion named f).apply point)) (to_whole E motion f)).trans
      (congrArg (fun map => map.apply point) (named.atFull f (outputs E f))))

end
end NatCubical.Glue.Sections.SignatureNativePrefixEndpointNamedPathComparison
