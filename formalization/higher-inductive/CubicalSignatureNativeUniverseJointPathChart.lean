import CubicalSignatureNativeUniversePathNames
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeUniverseJointPathChart

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open SignatureNativePrefixUniversePaths (apex left right trajectory trajectory_projects trajectory_lower trajectory_upper apex_ext)
open SignatureNativeUniversePathNames (Name name name_base name_whole)
open SignatureNativeGuardedCellModelsPullbacks (JointlyMonic)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {Y : Model S}

private abbrev f (Y : Model S) := Arrow.id Y
private abbrev oldPath (Y : Model S) := P (C.id Y.old)

/-- The chosen two projections of a whole identity path, into an
    arbitrary literal receiving display. -/
structure Projection (Y : Model S) where
  target : Model S
  project : Arrow (apex (f Y)) target
  lower : Arrow target Y
  upper : Arrow target Y
  lower_reads : project.thenMap lower = left (f Y)
  upper_reads : project.thenMap upper = right (f Y)

variable (data : Projection Y)

private abbrev endMap (side : Bool) := if side then data.upper else data.lower
private abbrev leg (Y : Model S) (side : Bool) := if side then right (f Y) else left (f Y)

private theorem joint_projection (side : Bool) : data.project.thenMap (endMap data side) = leg Y side := by
  cases side
  · exact data.lower_reads
  · exact data.upper_reads

private abbrev M := matchingTarget (data.project)

private theorem base_restrict (Y : Model S) (side : Bool) {d : Nat} (point : (S.space (oldPath Y).apex).At d) :
    (S.space Y.old).restrict ((S.motion (C.id Y.old)).apply point) (CubeSub.close side) =
      (S.change (leg Y side).old).apply point := by
  cases side
  · exact (congrArg (fun map => map.apply point) (S.motion_lower (C.id Y.old))).trans
      (congrArg (fun map => map.apply ((S.change (oldPath Y).left).apply point)) (S.change_id Y.old))
  · exact congrArg (fun map => map.apply point) (S.motion_upper (C.id Y.old))

private theorem request_end (side : Bool) {d : Nat} (point : (M data).At d) :
    Y.projection.apply ((endMap data side).value.value.apply point.val.1) =
      (S.space Y.old).restrict ((S.motion (C.id Y.old)).apply point.val.2) (CubeSub.close side) := by
  have same :=
    ((S.change_comp (data.project).old (endMap data side).old).symm.trans
      (congrArg S.change (congrArg Arrow.old (joint_projection data side))))
  exact ((endMap data side).value.over point.val.1).trans
    ((congrArg (S.change (endMap data side).old).apply point.property.symm).trans
      ((congrArg (fun map => map.apply point.val.2) same).trans (base_restrict Y side point.val.2).symm))

private def request : Map (M data) (relativeEnds Y.projection) where
  apply point := ⟨(S.motion (C.id Y.old)).apply point.val.2, fun side => (endMap data side).value.value.apply point.val.1,
    fun side => request_end data side point⟩
  natural point sub := RelativeEnds.ext _ ((S.motion (C.id Y.old)).natural point.val.2 sub)
    (funext fun side => (endMap data side).value.value.natural point.val.1 sub)

private abbrev both (Y : Model S) := relativeEndsMap Y.projection
private abbrev Literal := (both Y).pullback (request data)

private theorem trajectory_ends (side : Bool) {d : Nat} (point : (apex (f Y)).total.At d) :
    Y.total.restrict ((trajectory (f Y)).apply point) (CubeSub.close side) =
      (endMap data side).value.value.apply ((data.project).value.value.apply point) := by
  cases side
  · exact (congrArg (fun map => map.apply point) (trajectory_lower (f Y))).trans
      (congrArg (fun arrow => arrow.value.value.apply point) (joint_projection data false)).symm
  · exact (congrArg (fun map => map.apply point) (trajectory_upper (f Y))).trans
      (congrArg (fun arrow => arrow.value.value.apply point) (joint_projection data true)).symm

private def pack : Map (apex (f Y)).total (Literal data) where
  apply point := ⟨((matchingMap (data.project)).apply point, (trajectory (f Y)).apply point), RelativeEnds.ext _
    (congrArg (fun map => map.apply point) (trajectory_projects (f Y))) (funext fun side => trajectory_ends data side point)⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingMap (data.project)).natural point sub) ((trajectory (f Y)).natural point sub))

private def pathInput : Name (f Y) (Literal data) where
  base := ⟨fun point => point.val.1.val.2, fun _ _ => rfl⟩
  source := ⟨fun point => (endMap data false).value.value.apply point.val.1.val.1,
    fun point sub => (endMap data false).value.value.natural point.val.1.val.1 sub⟩
  whole := ⟨fun point => point.val.2, fun _ _ => rfl⟩
  source_over := Map.equal_of_apply_eq fun point =>
    (request_end data false point.val.1).trans (base_restrict Y false point.val.1.val.2)
  whole_over := Map.equal_of_apply_eq fun point => congrArg RelativeEnds.named point.property
  starts := Map.equal_of_apply_eq fun point => congrArg (fun values => values.point false) point.property

private abbrev unpack := name (f Y) (pathInput data)

private theorem unpack_whole {d : Nat} (point : (Literal data).At d) :
    (trajectory (f Y)).apply ((unpack data).apply point) = point.val.2 :=
  congrArg (fun map => map.apply point) (name_whole (f Y) (pathInput data))

private theorem unpack_base {d : Nat} (point : (Literal data).At d) :
    (apex (f Y)).projection.apply ((unpack data).apply point) = point.val.1.val.2 :=
  congrArg (fun map => map.apply point) (name_base (f Y) (pathInput data))

variable (bothMonic : JointlyMonic data.lower.value.value data.upper.value.value)

include bothMonic in
private theorem unpack_match {d : Nat} (point : (Literal data).At d) :
    (matchingMap (data.project)).apply ((unpack data).apply point) = point.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · have reading (side : Bool) : (endMap data side).value.value.apply ((data.project).value.value.apply ((unpack data).apply point)) =
        (endMap data side).value.value.apply point.val.1.val.1 :=
      (trajectory_ends data side ((unpack data).apply point)).symm.trans
        ((congrArg (fun whole => Y.total.restrict whole (CubeSub.close side)) (unpack_whole data point)).trans
          (congrArg (fun data => data.point side) point.property))
    exact bothMonic (reading false) (reading true)
  · exact unpack_base data point

private def chart : Iso (apex (f Y)).total (Literal data) where
  forward := pack data
  backward := unpack data
  backward_forward point := apex_ext (f Y) (unpack_base data _)
    (congrArg (fun map => map.apply ((pack data).apply point)) (SignatureNativeUniversePathNames.name_source (f Y) (pathInput data)) |>.trans
      (congrArg (fun arrow => arrow.value.value.apply point) (joint_projection data false)))
    (unpack_whole data _)
  forward_backward point := Subtype.ext (Prod.ext (unpack_match data bothMonic point) (unpack_whole data point))

/-- The declared fibre's simultaneous endpoint evaluation is an
    original Kan map. It is the old evaluated arity's exact pullback
    of the whole-path two-endpoint lifting operation. -/
def matchingKan : Kan Cofibrations.original (matchingMap (data.project)) :=
  let reads : (chart data bothMonic).over (matchingMap (data.project)) = (both Y).pullbackProjection (request data) :=
    Map.equal_of_apply_eq (unpack_match data bothMonic)
  (chart data bothMonic).readKan _ (reads.symm ▸ pullbackKan (both Y) (request data) (relativeEndsKan Y.projection Y.family.kan))

end
end NatCubical.Glue.Sections.SignatureNativeUniverseJointPathChart
