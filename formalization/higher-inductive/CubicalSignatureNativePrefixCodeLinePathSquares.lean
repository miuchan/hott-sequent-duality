import CubicalSignatureNativeMixedCodeLineNamedExtension
import CubicalSignatureNativePrefixUniversePathSquares

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathSquares

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineNamedPathComparison (realigned displayIso include_lower include_trajectory)
open SignatureNativeGeneratedPathSquares (Compatible)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths paths)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y U V : Model ends} {f : Arrow X Y} {g : Arrow U V}
  (a : Arrow X U) (b : Arrow Y V) (motion : ∀ side, Motions (ends side))

/-- An earlier path square keeps the actual arity and each prescribed
    endpoint's complete motion. Endpoint classifiers may vary with the
    original earlier maps. -/
structure Square where
  old : C.Hom (P f.native.old).apex (P g.native.old).apex
  atSource : C.thenDo old (P g.native.old).left = C.thenDo (P f.native.old).left a.native.old
  atTarget : C.thenDo old (P g.native.old).right = C.thenDo (P f.native.old).right b.native.old
  arity : Compatible f.native.old g.native.old b.native.old old S
  endpoint : ∀ side, Compatible f.native.old g.native.old b.native.old old (total (ends side) (motion side))

namespace Square

variable {a b motion} (square : Square (f := f) (g := g) a b motion) (commutes : f.thenMap b = a.thenMap g)

theorem cylinder_compatible : Compatible f.native.old g.native.old b.native.old square.old (cylinder S) :=
  Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point.1) square.arity) rfl

private abbrev raw : SignatureNativePrefixUniversePathSquares.Square (f := f.native) (g := g.native) a.native b.native :=
  ⟨square.old, square.atSource, square.atTarget, square.cylinder_compatible⟩

private abbrev nativeSquare := square.raw.lift (congrArg Arrow.native commutes)
private abbrev before := SignatureNativePrefixUniversePaths.apex f.native
private abbrev after := SignatureNativePrefixUniversePaths.apex g.native
private abbrev rawLower (f : Arrow X Y) := (SignatureNativePrefixUniversePaths.left f.native).value.value
private abbrev rawTrajectory (f : Arrow X Y) := SignatureNativePrefixUniversePaths.trajectory f.native

variable (named : ∀ side, Naming (ends side) (motion side))

private abbrev backIn (side : Bool) := ((realigned f motion named).includeEnd side).value.thenMap (displayIso f motion named).backward
private abbrev backOut (side : Bool) := ((realigned g motion named).includeEnd side).value.thenMap (displayIso g motion named).backward
private abbrev priorSign (side : Bool) := ((ends side).change square.old).value
private abbrev onLeft (side : Bool) := (backIn (f := f) (motion := motion) named side).thenMap (nativeSquare square commutes).value.value
private abbrev onRight (side : Bool) := (priorSign square side).thenMap (backOut (g := g) (motion := motion) named side)

private theorem signed_base (side : Bool) {d : Nat}
    (point : ((ends side).family (P f.native.old).apex).family.total.At d) :
    (after (g := g)).projection.apply ((onLeft square commutes named side).apply point) =
      (after (g := g)).projection.apply ((onRight square named side).apply point) := by
  let p := ((ends side).family (P f.native.old).apex).family.projection.apply point
  let e := ((realigned f motion named).includeEnd side)
  let out := ((realigned g motion named).includeEnd side)
  exact ((nativeSquare square commutes).value.over ((backIn (f := f) (motion := motion) named side).apply point)).trans
    ((congrArg ((cylinder S).change square.old).apply (e.over point)).trans
      ((congrArg (fun map => map.apply p) ((signed S side).natural square.old)).trans
        (((out.over ((priorSign square side).apply point)).trans
          (congrArg ((signed S side).map (P g.native.old).apex).apply (((ends side).change square.old).over point))).symm)))

private theorem signed_lower (side : Bool) : (onLeft square commutes named side).thenMap (rawLower g) =
    (onRight square named side).thenMap (rawLower g) := by
  let into := backIn (f := f) (motion := motion) named side
  let endsAlong := ((ends side).change (P f.native.old).left).value
  have reads := congrArg (fun arrow => arrow.value.value) (square.raw.lift_left (congrArg Arrow.native commutes))
  have old : (priorSign square side).thenMap ((ends side).change (P g.native.old).left).value =
      endsAlong.thenMap ((ends side).change a.native.old).value :=
    (((ends side).map_comp square.old (P g.native.old).left).symm.trans
      (congrArg (fun move => ((ends side).change move).value) square.atSource)).trans
        ((ends side).map_comp (P f.native.old).left a.native.old)
  exact (congrArg into.thenMap reads).trans
    ((congrArg (fun map => map.thenMap a.native.value.value) (include_lower f motion named side)).trans
      ((congrArg endsAlong.thenMap (a.atEnd side)).trans
        ((congrArg (fun map => map.thenMap (U.includeEnd side).value) old.symm).trans
          (congrArg (priorSign square side).thenMap (include_lower g motion named side)).symm)))

private theorem signed_full (side : Bool) : (onLeft square commutes named side).thenMap (rawTrajectory g) =
    (onRight square named side).thenMap (rawTrajectory g) := by
  let into := backIn (f := f) (motion := motion) named side
  let endsAlong := (motion side).value f.native.old
  exact (congrArg into.thenMap (square.raw.lift_trajectory (congrArg Arrow.native commutes))).trans
    ((congrArg (fun map => map.thenMap (applyPaths b.native.value.value)) (include_trajectory f motion named side)).trans
      ((congrArg (fun map => endsAlong.thenMap (applyPaths map)) (b.atEnd side)).trans
        ((congrArg (fun map => map.thenMap (applyPaths (V.includeEnd side).value)) (square.endpoint side).symm).trans
          (congrArg (priorSign square side).thenMap (include_trajectory g motion named side)).symm)))

private theorem signed_reads (side : Bool) : onLeft square commutes named side = onRight square named side :=
  Map.equal_of_apply_eq fun point => SignatureNativePrefixUniversePaths.apex_ext g.native
    (signed_base square commutes named side point)
    (congrArg (fun map => map.apply point) (signed_lower square commutes named side))
    (congrArg (fun map => map.apply point) (signed_full square commutes named side))

/-- The actual signed square on the two realigned mapping paths.
    The three reads verify preservation of both exact prescribed ends. -/
def lift : Arrow (realigned f motion named) (realigned g motion named) where
  native := ⟨square.old, ⟨(displayIso f motion named).backward.thenMap
    ((nativeSquare square commutes).value.value.thenMap (displayIso g motion named).forward), fun point =>
      (nativeSquare square commutes).value.over ((displayIso f motion named).backward.apply point)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map : Map ((ends side).family (P f.native.old).apex).family.total (after (g := g)).total =>
      (displayIso g motion named).forward.apply (map.apply point)) (signed_reads square commutes named side)).trans
      ((displayIso g motion named).forward_backward
        (((realigned g motion named).includeEnd side).value.apply ((priorSign square side).apply point)))

theorem lift_reads : (lift square commutes named).native.value.value.thenMap (displayIso g motion named).backward =
    (displayIso f motion named).backward.thenMap (nativeSquare square commutes).value.value :=
  Map.equal_of_apply_eq fun point => (displayIso g motion named).backward_forward
    ((nativeSquare square commutes).value.value.apply ((displayIso f motion named).backward.apply point))

theorem lift_trajectory : ((lift square commutes named).native.value.value.thenMap (displayIso g motion named).backward).thenMap
    (rawTrajectory g) = (((displayIso f motion named).backward.thenMap (rawTrajectory f)).thenMap (applyPaths b.native.value.value)) :=
  (congrArg (·.thenMap (rawTrajectory g)) (lift_reads square commutes named)).trans
    (congrArg (displayIso f motion named).backward.thenMap (square.raw.lift_trajectory (congrArg Arrow.native commutes)))

theorem lift_left : (lift square commutes named).thenMap (SignatureNativePrefixCodeLineNamedPaths.lower g motion named) =
    (SignatureNativePrefixCodeLineNamedPaths.lower f motion named).thenMap a := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext square.atSource
  exact (congrArg (·.thenMap (rawLower g)) (lift_reads square commutes named)).trans
    (congrArg (displayIso f motion named).backward.thenMap
      (congrArg (fun arrow => arrow.value.value) (square.raw.lift_left (congrArg Arrow.native commutes))))

theorem lift_right : (lift square commutes named).thenMap (SignatureNativePrefixCodeLineNamedPaths.upper g motion named) =
    (SignatureNativePrefixCodeLineNamedPaths.upper f motion named).thenMap b := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext square.atTarget
  exact (congrArg (·.thenMap (SignatureNativePrefixUniversePaths.right g.native).value.value) (lift_reads square commutes named)).trans
    (congrArg (displayIso f motion named).backward.thenMap
      (congrArg (fun arrow => arrow.value.value) (square.raw.lift_right (congrArg Arrow.native commutes))))

theorem lift_graph (oldGraph : C.thenDo (P f.native.old).graph square.old = C.thenDo a.native.old (P g.native.old).graph) :
    (SignatureNativePrefixCodeLineNamedPaths.graph f motion named).thenMap (lift square commutes named) =
      a.thenMap (SignatureNativePrefixCodeLineNamedPaths.graph g motion named) := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext oldGraph
  apply Map.equal_of_apply_eq
  intro d point
  let originalGraph := (SignatureNativePrefixUniversePaths.graph f.native).value.value.apply point
  let chartIn := displayIso f motion named
  let chartOut := displayIso g motion named
  change chartOut.forward.apply ((nativeSquare square commutes).value.value.apply (chartIn.backward.apply (chartIn.forward.apply originalGraph))) = _
  exact (congrArg (fun value => chartOut.forward.apply ((nativeSquare square commutes).value.value.apply value))
    (chartIn.backward_forward originalGraph)).trans
      (congrArg (fun arrow => chartOut.forward.apply (arrow.value.value.apply point))
        (square.raw.lift_graph (congrArg Arrow.native commutes) oldGraph))

end Square

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathSquares
