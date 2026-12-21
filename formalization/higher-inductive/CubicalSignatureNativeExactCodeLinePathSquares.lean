import CubicalSignatureNativePrefixCodeLinePathSquares
import CubicalSignatureNativePrefixCodeLinePathReversal

namespace NatCubical.Glue.Sections.SignatureNativeExactCodeLinePathSquares

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths ready)
open SignatureNativePrefixCodeLineLimits (installed pathLeft pathRight pathGraph SignedArrow)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativePrefixCodeLinePathSquares (Square)
open SignatureNativePrefixCodeLinePathReversal (signed_whole)
open SignatureNativePrefixUniversePaths (apex apex_ext left right graph trajectory)
open SignatureNativePrefixCylinders (cylinder signed)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  {ends : Bool → Endpoint S} {X Y U V : Model ends} {f : Arrow X Y} {g : Arrow U V} {a : Arrow X U} {b : Arrow Y V}
  (exact : ∀ side, ExactPaths (ends side))

abbrev motions := fun side => ofExact (ends side) (exact side)
abbrev line (f : Arrow X Y) := installed (ready f exact).prescribed

variable (square : Square (f := f) (g := g) a b (motions exact)) (commutes : f.thenMap b = a.thenMap g)

abbrev rawSquare : SignatureNativePrefixUniversePathSquares.Square (f := f.native) (g := g.native) a.native b.native :=
  ⟨square.old, square.atSource, square.atTarget, square.cylinder_compatible⟩

private abbrev raw := (rawSquare exact square).lift (congrArg Arrow.native commutes)
private abbrev enter (f : Arrow X Y) (side : Bool) := ((line exact f).includeEnd side).value
private abbrev faces (side : Bool) := ((ends side).change square.old).value
private abbrev first (side : Bool) := (enter exact f side).thenMap (raw exact square commutes).value.value
private abbrev next (side : Bool) := (faces exact square side).thenMap ((line exact g).includeEnd side).value

private theorem atBase (side : Bool) {d : Nat} (point : ((ends side).family (P f.native.old).apex).family.total.At d) :
    (apex g.native).projection.apply ((first exact square commutes side).apply point) =
      (apex g.native).projection.apply ((next exact square side).apply point) :=
  let before := (line exact f).includeEnd side
  let after := (line exact g).includeEnd side
  ((raw exact square commutes).value.over (before.value.apply point)).trans
    ((congrArg ((cylinder S).change square.old).apply (before.over point)).trans
      ((congrArg (fun map => map.apply point.1) ((signed S side).natural square.old)).trans
        (((after.over ((faces exact square side).apply point)).trans
          (congrArg ((signed S side).map (P g.native.old).apex).apply (((ends side).change square.old).over point))).symm)))

private theorem atCap (side : Bool) : (first exact square commutes side).thenMap (left g.native).value.value =
    (next exact square side).thenMap (left g.native).value.value := by
  let selected := ends side
  let bySource := (selected.change (P f.native.old).left).value
  have read := congrArg (fun arrow => arrow.value.value)
    ((rawSquare exact square).lift_left (congrArg Arrow.native commutes))
  have source : (faces exact square side).thenMap (selected.change (P g.native.old).left).value =
      bySource.thenMap (selected.change a.native.old).value :=
    ((selected.map_comp square.old (P g.native.old).left).symm.trans
      (congrArg (fun move => (selected.change move).value) square.atSource)).trans
        (selected.map_comp (P f.native.old).left a.native.old)
  exact (congrArg (enter exact f side).thenMap read).trans
    ((congrArg (fun map => map.thenMap a.native.value.value) ((ready f exact).left side)).trans
      ((congrArg bySource.thenMap (a.atEnd side)).trans
        ((congrArg (fun map => map.thenMap (U.includeEnd side).value) source.symm).trans
          (congrArg (faces exact square side).thenMap ((ready g exact).left side)).symm)))

private theorem atTrajectory (side : Bool) : (first exact square commutes side).thenMap (trajectory g.native) =
    (next exact square side).thenMap (trajectory g.native) :=
  (congrArg (enter exact f side).thenMap ((rawSquare exact square).lift_trajectory (congrArg Arrow.native commutes))).trans
    ((congrArg (fun map => map.thenMap (applyPaths b.native.value.value)) (signed_whole f exact side)).trans
      ((congrArg (fun map => (SignatureNativePrefixCodeLinePathReversal.faceRead f exact side).thenMap (applyPaths map))
          (b.atEnd side)).trans
        ((congrArg (fun map => map.thenMap (applyPaths (V.includeEnd side).value)) (square.endpoint side).symm).trans
          (congrArg (faces exact square side).thenMap (signed_whole g exact side)).symm)))

/-- The whole path square is strictly signed for the actual path
    models installed from the checked literal endpoint charts. -/
def lift : Arrow (line exact f) (line exact g) :=
  ⟨raw exact square commutes, fun side => Map.equal_of_apply_eq fun point => apex_ext g.native
    (atBase exact square commutes side point)
    (congrArg (fun map => map.apply point) (atCap exact square commutes side))
    (congrArg (fun map => map.apply point) (atTrajectory exact square commutes side))⟩

theorem lift_left : (lift exact square commutes).thenMap (pathLeft g (ready g exact)) =
    (pathLeft f (ready f exact)).thenMap a :=
  Arrow.ext ((rawSquare exact square).lift_left (congrArg Arrow.native commutes))

theorem lift_right : (lift exact square commutes).thenMap (pathRight g (ready g exact)) =
    (pathRight f (ready f exact)).thenMap b :=
  Arrow.ext ((rawSquare exact square).lift_right (congrArg Arrow.native commutes))

theorem lift_graph (oldGraph : C.thenDo (P f.native.old).graph square.old = C.thenDo a.native.old (P g.native.old).graph) :
    (pathGraph f (ready f exact)).thenMap (lift exact square commutes) =
      a.thenMap (pathGraph g (ready g exact)) :=
  Arrow.ext ((rawSquare exact square).lift_graph (congrArg Arrow.native commutes) oldGraph)

theorem lift_trajectory : (lift exact square commutes).native.value.value.thenMap (trajectory g.native) =
    (trajectory f.native).thenMap (applyPaths b.native.value.value) :=
  (rawSquare exact square).lift_trajectory (congrArg Arrow.native commutes)

theorem lift_identity {J K : Model ends} {map : Arrow J K}
    (identity : Square (f := map) (g := map) (Arrow.id J) (Arrow.id K) (motions exact))
    (commuting : map.thenMap (Arrow.id K) = (Arrow.id J).thenMap map)
    (oldIdentity : identity.old = C.id (P map.native.old).apex) :
    lift exact identity commuting = Arrow.id (line exact map) :=
  Arrow.ext (SignatureNativePrefixUniversePathSquares.Square.lift_identity
    (rawSquare exact identity) (congrArg Arrow.native commuting) oldIdentity)

theorem lift_then {W Z : Model ends} {h : Arrow W Z} {c : Arrow U W} {d : Arrow V Z}
    (step : Square (f := g) (g := h) c d (motions exact)) (stepCommutes : g.thenMap d = c.thenMap h)
    (combined : Square (f := f) (g := h) (a.thenMap c) (b.thenMap d) (motions exact))
    (combinedCommutes : f.thenMap (b.thenMap d) = (a.thenMap c).thenMap h)
    (oldComposition : C.thenDo square.old step.old = combined.old) :
    (lift exact square commutes).thenMap (lift exact step stepCommutes) = lift exact combined combinedCommutes :=
  Arrow.ext ((rawSquare exact square).lift_then (congrArg Arrow.native commutes)
    (rawSquare exact step) (congrArg Arrow.native stepCommutes) (rawSquare exact combined)
    (congrArg Arrow.native combinedCommutes) oldComposition)

end
end NatCubical.Glue.Sections.SignatureNativeExactCodeLinePathSquares
