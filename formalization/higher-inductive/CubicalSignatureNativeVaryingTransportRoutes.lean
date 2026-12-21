import CubicalSignatureNativeVaryingSpanLineSampling

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTransportRoutes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureNativeVaryingCodeLineSpans (endpointArrow_trajectory totalMap_trajectory)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeLinePathSpans (trajectory nameMap_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : JointSpan ends} {Y : Model ends} (f : P.models.Hom X.span.middle.old Y.old)

abbrev Way (X : JointSpan ends) (Y : Model ends) :=
  (SignatureNativeVaryingReedySpans.category ends).Hom X ((transport ends).obj Y)

private abbrev base := X.span.middle.projection.thenMap (S.change f)

/-- Natural whole trajectories with both signed cubes prescribed by the
    actual span and its earlier arrow. -/
structure Trajectory where
  whole : Map X.span.middle.total (paths Y.native.total)
  over : ∀ {d} (point : X.span.middle.total.At d),
    (whole.apply point).1 = (clock (S.space Y.old)).line ((base f).apply point)
  signed : ∀ side {d} (point : X.span.middle.total.At d),
    (endpoint Y.native.total side).apply (whole.apply point) =
      (Y.includeEnd side).value.apply (((ends side).change f).value.apply ((X.span.leg side).value.value.apply point))

variable {f}

private abbrev named (data : Trajectory f) :=
  SignatureNativeLinePathSpans.nameMap (clock (S.space Y.old)) Y.native.family (base f) data.whole data.over

/-- The actual transport reassembles a strict varying span route from
    the full trajectory, without changing any endpoint map or old arrow. -/
def route (data : Trajectory f) : Way X Y where
  middle := ⟨f, ⟨(named data).value, fun _ => rfl⟩⟩
  signed side := by
    let L := (transport ends).obj Y
    let left := (SignatureNativePrefixUniverseModels.category S).thenDo (⟨f, ⟨(named data).value, fun _ => rfl⟩⟩ :
      SignatureNativePrefixUniverseModels.Arrow X.span.middle L.span.middle) (L.span.leg side)
    let right := (SignatureNativePrefixUniverseModels.category S).thenDo (X.span.leg side) ((ends side).asFunctor.map f)
    have old : left.old = right.old :=
      (P.models.then_id f).trans ((P.models.id_then f).symm.trans
        (congrArg (fun old => P.models.thenDo old f) (X.span.overId side).symm))
    refine SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun point => ?_)
    apply (Y.includeEnd_lift side).ext
    · exact (left.value.over point).trans ((congrArg (fun move => (S.change move).apply point.1) old).trans
        (right.value.over point).symm)
    · exact (endpointArrow_trajectory Y side ((named data).value.apply point)).trans
        ((congrArg (endpoint Y.native.total side).apply (nameMap_trajectory _ _ _ _ data.over point)).trans
          (data.signed side point))

theorem route_reads (data : Trajectory f) {d : Nat} (point : X.span.middle.total.At d) :
    (trajectory (clock (S.space Y.old)) Y.native.family).apply ((route data).middle.value.value.apply point) =
      data.whole.apply point :=
  nameMap_trajectory _ _ _ _ data.over point

/-- Read the entire original trajectory of an existing strict route. -/
def read (move : Way X Y) : Trajectory move.middle.old where
  whole := move.middle.value.value.thenMap (trajectory (clock (S.space Y.old)) Y.native.family)
  over point := congrArg (clock (S.space Y.old)).line (move.middle.value.over point)
  signed side {_} point :=
    (endpointArrow_trajectory Y side (move.middle.value.value.apply point)).symm.trans
      (congrArg (fun move => (SignatureNativePrefixUniverseModels.Arrow.value move).value.apply point)
        (move.signed side) |> congrArg (Y.includeEnd side).value.apply)

/-- Reading and reassembling keep the original strict native arrow. -/
theorem route_read (move : Way X Y) : route (read move) = move := by
  apply Move.ext ends
  refine SignatureNativePrefixUniverseModels.Arrow.ext rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext (clock (S.space Y.old)) Y.native.family
  · exact (move.middle.value.over point).symm
  · exact route_reads (read move) point

private theorem trajectory_ext {first later : Trajectory f} (same : first.whole = later.whole) : first = later := by
  cases first
  cases later
  cases same
  rfl

theorem read_route (data : Trajectory f) : read (route data) = data :=
  trajectory_ext (Map.equal_of_apply_eq fun point => route_reads data point)

/-- Read the original trajectory at a specified earlier arrow. -/
def readOver (move : {move : Way X Y // move.middle.old = f}) : Trajectory f :=
  move.property ▸ read move.val

def routeOver (data : Trajectory f) : {move : Way X Y // move.middle.old = f} :=
  ⟨route data, rfl⟩

theorem route_readOver (move : {move : Way X Y // move.middle.old = f}) :
    routeOver (readOver move) = move := by
  rcases move with ⟨move, rfl⟩
  exact Subtype.ext (route_read move)

theorem read_routeOver (data : Trajectory f) : readOver (routeOver data) = data :=
  read_route data

private abbrev compose {Z : Model ends} (move : Way X Y) (next : Arrow Y Z) : Way X Z :=
  (SignatureNativeVaryingReedySpans.category ends).thenDo move ((transport ends).map next)

/-- On an arbitrary receiving line refinement the whole route is simply
    postcomposed on each original trajectory, in every cubical degree. -/
theorem read_target {Z : Model ends} (move : Way X Y) (next : Arrow Y Z) :
    (read (compose move next)).whole =
      (read move).whole.thenMap (applyPaths next.native.value.value) := by
  exact Map.equal_of_apply_eq fun point => totalMap_trajectory next (move.middle.value.value.apply point)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTransportRoutes
