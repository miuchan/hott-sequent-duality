import CubicalSignatureNativePrefixCodeLinePairPath
import CubicalSignatureNativePrefixCodeLinePathLegs
import CubicalSignatureNativePrefixUniversePathSquares
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPathSquares

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow pairEndpoints pairArity)
open SignatureNativePrefixCodeLineLimits (pathLeft pathRight pathGraph)
open SignatureNativePrefixCodeLinePairPath (pair_apex pair_atEnd pair_line pair_lower pair_whole pair_upper_read pair_graph_read)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixUniversePathSquares (Square)
open SignatureNativePrefixCodeLinePathLegs (ready)
open SignatureNativePrefixUniversePaths (trajectory left apex_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths}
  {X Y U V : Model (pairEndpoints S)} {f : Arrow X Y} {g : Arrow U V} {a : Arrow X U} {b : Arrow Y V}
  (square : Square (f := f.native.old.old) (g := g.native.old.old) a.native.old.old b.native.old.old)
  (commutes : f.thenMap b = a.thenMap g)

private abbrev firstCommuting := congrArg (fun arrow : Arrow X V => arrow.native.old.old) commutes
private abbrev secondCommuting := congrArg (fun arrow : Arrow X V => arrow.native.old) commutes
private abbrev thirdCommuting := congrArg Arrow.native commutes

/-- Lift the lower selected endpoint declaration through its actual
    universe path square. -/
def firstLift := square.lift (firstCommuting commutes)

private def second : Square (f := f.native.old) (g := g.native.old) a.native.old b.native.old :=
  ⟨firstLift square commutes, square.lift_left (firstCommuting commutes), square.lift_right (firstCommuting commutes),
    square.weaken_compatible (firstCommuting commutes) square.arity⟩

/-- The upper selected endpoint declaration retains the whole first
    comparison and acts on its own actual dependent path. -/
def secondLift := (second square commutes).lift (secondCommuting commutes)

private def third : Square (f := f.native) (g := g.native) a.native b.native where
  old := secondLift square commutes
  atSource := (second square commutes).lift_left (secondCommuting commutes)
  atTarget := (second square commutes).lift_right (secondCommuting commutes)
  arity := Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point.1)
    ((second square commutes).weaken_compatible (secondCommuting commutes) (second square commutes).arity)) rfl

private abbrev raw := (third square commutes).lift (thirdCommuting commutes)

private abbrev sideMap (side : Bool) := ((pairEndpoints S side).change (secondLift square commutes)).value
private abbrev firstSign (side : Bool) := ((pair_apex S f).includeEnd side).value.thenMap (raw square commutes).value.value
private abbrev nextSign (side : Bool) := (sideMap square commutes side).thenMap ((pair_apex S g).includeEnd side).value

/-- The paired earlier declarations themselves supply the two signed
    motion squares. These are exact computations on arbitrary chosen
    endpoint families. -/
theorem side_trajectory (side : Bool) : (sideMap square commutes side).thenMap (pair_line S g side) =
    (pair_line S f side).thenMap (applyPaths ((pairEndpoints S side).change b.native.old).value) := by
  cases side with
  | false => exact square.lift_trajectory (firstCommuting commutes)
  | true => exact (second square commutes).lift_trajectory (secondCommuting commutes)

private theorem sign_base (side : Bool) {d : Nat}
    (point : ((pairEndpoints S side).family (pair_apex S f).old).family.total.At d) :
    ((firstSign square commutes side).apply point).1 = ((nextSign square commutes side).apply point).1 := by
  let before := (pair_apex S f).includeEnd side
  let after := (pair_apex S g).includeEnd side
  let family := ((pairEndpoints S side).family (pair_apex S f).old).family
  exact ((raw square commutes).value.over (before.value.apply point)).trans
    ((congrArg ((cylinder (pairArity S)).change (secondLift square commutes)).apply (before.over point)).trans
      ((congrArg (fun map => map.apply (family.projection.apply point)) ((signed (pairArity S) side).natural (secondLift square commutes))).trans
        (((after.over ((sideMap square commutes side).apply point)).trans
          (congrArg ((signed (pairArity S) side).map (pair_apex S g).old).apply
            (((pairEndpoints S side).change (secondLift square commutes)).over point))).symm)))

private theorem sign_left (side : Bool) : (firstSign square commutes side).thenMap (left g.native).value.value =
    (nextSign square commutes side).thenMap (left g.native).value.value := by
  let e := pairEndpoints S side
  let atIn := ((pair_apex S f).includeEnd side).value
  let start := (e.change (left f.native).old).value
  have earlier := (third square commutes).atSource
  have reading : (sideMap square commutes side).thenMap (e.change (left g.native).old).value =
      start.thenMap (e.change a.native.old).value :=
    ((e.map_comp (secondLift square commutes) (left g.native).old).symm.trans
      (congrArg (fun arrow => (e.change arrow).value) earlier)).trans (e.map_comp (left f.native).old a.native.old)
  exact (congrArg atIn.thenMap (congrArg (fun arrow => arrow.value.value) ((third square commutes).lift_left (thirdCommuting commutes)))).trans
    ((congrArg (·.thenMap a.native.value.value) (pair_lower S f side)).trans
      ((congrArg start.thenMap (a.atEnd side)).trans
        ((congrArg (·.thenMap (U.includeEnd side).value) reading.symm).trans
          (congrArg (sideMap square commutes side).thenMap (pair_lower S g side)).symm)))

private theorem sign_whole (side : Bool) : (firstSign square commutes side).thenMap (trajectory g.native) =
    (nextSign square commutes side).thenMap (trajectory g.native) := by
  let into := ((pair_apex S f).includeEnd side).value
  exact (congrArg into.thenMap ((third square commutes).lift_trajectory (thirdCommuting commutes))).trans
    ((congrArg (·.thenMap (applyPaths b.native.value.value)) (pair_whole S f side)).trans
      ((congrArg (fun map => (pair_line S f side).thenMap (applyPaths map)) (b.atEnd side)).trans
        ((congrArg (·.thenMap (applyPaths (V.includeEnd side).value)) (side_trajectory square commutes side).symm).trans
          (congrArg (sideMap square commutes side).thenMap (pair_whole S g side)).symm)))

/-- The actual repaired paired code-line path comparison, with both
    signed maps supplied by the two earlier universe comparisons. -/
def lift : Arrow (pair_apex S f) (pair_apex S g) where
  native := raw square commutes
  atEnd side := Map.equal_of_apply_eq fun point => apex_ext g.native (sign_base square commutes side point)
    (congrArg (fun map => map.apply point) (sign_left square commutes side))
    (congrArg (fun map => map.apply point) (sign_whole square commutes side))

private abbrev pathReady (f : Arrow X Y) :=
  ready f (pair_atEnd S f) ⟨pair_lower S f, pair_line S f, pair_whole S f, pair_upper_read S f, pair_graph_read S f⟩

theorem lift_left : (lift square commutes).thenMap (pathLeft g (pathReady g)) = (pathLeft f (pathReady f)).thenMap a :=
  Arrow.ext ((third square commutes).lift_left (thirdCommuting commutes))

theorem lift_right : (lift square commutes).thenMap (pathRight g (pathReady g)) = (pathRight f (pathReady f)).thenMap b :=
  Arrow.ext ((third square commutes).lift_right (thirdCommuting commutes))

theorem lift_trajectory : (lift square commutes).native.value.value.thenMap (trajectory g.native) =
    (trajectory f.native).thenMap (applyPaths b.native.value.value) :=
  (third square commutes).lift_trajectory (thirdCommuting commutes)

theorem lift_graph (oldGraph : old.models.thenDo (old.paths f.native.old.old.old).graph square.old =
    old.models.thenDo a.native.old.old.old (old.paths g.native.old.old.old).graph) :
    (pathGraph f (pathReady f)).thenMap (lift square commutes) = a.thenMap (pathGraph g (pathReady g)) :=
  Arrow.ext ((third square commutes).lift_graph (thirdCommuting commutes)
    ((second square commutes).lift_graph (secondCommuting commutes) (square.lift_graph (firstCommuting commutes) oldGraph)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPathSquares
