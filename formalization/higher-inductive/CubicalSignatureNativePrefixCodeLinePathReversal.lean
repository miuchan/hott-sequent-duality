import CubicalSignatureNativePrefixUniversePathReversal
import CubicalSignatureNativeMixedCodeLineEvaluated
import CubicalSignatureNativePrefixEndpointTotals

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathReversal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixUniversePaths (apex left right trajectory apex_ext)
open SignatureNativePrefixCodeLineLimits (PathReady installed SignedArrow pathLeft pathRight)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths prescribed ready readSame interpretedArrow)
open SignatureNativePrefixCodeLinePairPath (endpointProjection apex_at_signed includeEnd_eq signed_trajectory)
open SignatureNativePrefixEndpointTotals (total ofExact)
open SignatureNativeGuardedPathReversal (reversePath reversePath_map)
open SignatureNativeGeneratedPathReversal (Reverses)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open BrownMappingPaths (paths applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  {ends : Bool → Endpoint S}

private abbrev reflexivity (X : Model ends) := Arrow.id X
private abbrev path (X : Model ends) := P (C.id X.old)

/-- Reversal data live on the original old path, the old input arity
    and the two evaluated whole endpoint motions. -/
structure Reversal (X : Model ends) (exact : ∀ side, ExactPaths (ends side)) where
  flip : C.Hom (path X).apex (path X).apex
  involutive : C.thenDo flip flip = C.id (path X).apex
  atLeft : C.thenDo flip (path X).left = (path X).right
  arity : Reverses (C.id X.old) flip S
  atEnd : ∀ side, Reverses (C.id X.old) flip (total (ends side) (ofExact (ends side) (exact side)))

section ExactChart

variable {X Y : Model ends} (f : Arrow X Y) (exact : ∀ side, ExactPaths (ends side))

/-- The complete target path of the chosen signed endpoint member
    reads through the literal old path display. -/
abbrev faceRead (side : Bool) :=
  (readSame ((exact side).family f.native.old)).thenMap
    (trajectory (interpretedArrow (ends side) f.native.old))

theorem installed_chart (side : Bool) :
    ((installed (ready f exact).prescribed).includeEnd side).value =
      (readSame ((exact side).family f.native.old)).thenMap (endpointProjection f side).value := by
  let clock := (signed S side).map (P f.native.old).apex
  have rename {chosen : Fibrant.{u+1,u} (S.space (P f.native.old).apex)}
      (same : (apex (interpretedArrow (ends side) f.native.old)).family = chosen) :
      ((apex f.native).family.family.realizedMap clock
          (congrArg Fibrant.family ((apex_at_signed f side).trans same))).value =
        (readSame same).thenMap (endpointProjection f side).value := by
    cases same
    rfl
  exact (congrArg FamilyMap.value (includeEnd_eq (installed (ready f exact).prescribed) side)).trans
    (rename ((exact side).family f.native.old))

theorem signed_whole (side : Bool) :
    ((installed (ready f exact).prescribed).includeEnd side).value.thenMap (trajectory f.native) =
      (faceRead f exact side).thenMap (applyPaths (Y.includeEnd side).value) :=
  (congrArg (fun map => map.thenMap (trajectory f.native)) (installed_chart f exact side)).trans
    (congrArg (readSame ((exact side).family f.native.old)).thenMap (signed_trajectory f side))

end ExactChart

namespace Reversal

variable {X : Model ends} {exact : ∀ side, ExactPaths (ends side)} (rev : Reversal X exact)

private abbrev original := (reflexivity X).native
private abbrev selected := ready (reflexivity X) exact
private abbrev signedPath := installed (selected (X := X) (exact := exact)).prescribed

private theorem cylinder_reverses : Reverses (C.id X.old) rev.flip (cylinder S) :=
  Map.equal_of_apply_eq fun {d} point => Prod.ext
    (congrArg (fun read => read.apply point.1) rev.arity)
    (((representable 1).compose point.2 CubeSub.weaken (reverseLineSub d)).trans
      (congrArg ((representable 1).restrict point.2) (reverseLine_weaken d))).symm

/-- The whole path reversal leaves the independent code-line clock
    unchanged while reversing the older path coordinate. -/
def native : SignatureNativePrefixUniversePathReversal.Reversal X.native :=
  ⟨rev.flip, rev.involutive, rev.atLeft, cylinder_reverses rev⟩

private abbrev raw := (native rev).lift
private theorem signed_project (side : Bool)
    {d : Nat} (point : ((ends side).family (path X).apex).family.total.At d) :
    (apex (original (X := X))).projection.apply
        ((raw rev).value.value.apply (((signedPath (X := X) (exact := exact)).includeEnd side).value.apply point)) =
      (apex (original (X := X))).projection.apply
        (((signedPath (X := X) (exact := exact)).includeEnd side).value.apply (((ends side).change rev.flip).value.apply point)) := by
  let incl := (signedPath (X := X) (exact := exact)).includeEnd side
  let prior := ((ends side).family (path X).apex).family.projection.apply point
  let changed := (ends side).change rev.flip
  exact (((raw rev).value.over (incl.value.apply point)).trans
    (congrArg ((cylinder S).change rev.flip).apply (incl.over point))).trans
    ((congrArg (fun map => map.apply prior) ((signed S side).natural rev.flip)).trans
      (((incl.over (changed.value.apply point)).trans
        (congrArg ((signed S side).map (path X).apex).apply (changed.over point))).symm))

private theorem signed_cap (side : Bool) :
    (((signedPath (X := X) (exact := exact)).includeEnd side).value.thenMap (raw rev).value.value).thenMap
        (left (original (X := X))).value.value =
      ((((ends side).change rev.flip).value).thenMap
        ((signedPath (X := X) (exact := exact)).includeEnd side).value).thenMap
        (left (original (X := X))).value.value := by
  let chosen := selected (X := X) (exact := exact)
  let incl := (signedPath (X := X) (exact := exact)).includeEnd side
  let endpoint := ends side
  have base := ((endpoint.map_comp rev.flip (path X).left).symm.trans
    (congrArg (fun arrow => (endpoint.change arrow).value) rev.atLeft))
  exact (congrArg (fun arrow => incl.value.thenMap arrow.value.value) (native rev).lift_left).trans
    ((chosen.right side).trans ((congrArg (fun map => map.thenMap (X.includeEnd side).value) base.symm).trans
      (congrArg (endpoint.change rev.flip).value.thenMap (chosen.left side)).symm))

private theorem signed_line (side : Bool) :
    (((signedPath (X := X) (exact := exact)).includeEnd side).value.thenMap (raw rev).value.value).thenMap
        (trajectory (original (X := X))) =
      ((((ends side).change rev.flip).value).thenMap
        ((signedPath (X := X) (exact := exact)).includeEnd side).value).thenMap
        (trajectory (original (X := X))) := by
  let incl := (signedPath (X := X) (exact := exact)).includeEnd side
  let target := (X.includeEnd side).value
  let endpointTotal := ((ends side).family X.old).family.total
  exact (congrArg incl.value.thenMap (native rev).lift_trajectory).trans
    ((congrArg (fun map => map.thenMap (reversePath X.native.total))
      (signed_whole (reflexivity X) exact side)).trans
      ((congrArg (faceRead (reflexivity X) exact side).thenMap (reversePath_map target).symm).trans
        ((congrArg (fun map => map.thenMap (applyPaths target)) (rev.atEnd side).symm).trans
          (congrArg ((ends side).change rev.flip).value.thenMap
            (signed_whole (reflexivity X) exact side)).symm)))

/-- The actual whole-family reversal preserves both chosen signed
    inclusions. This uses the literal old base, upper cap and full path. -/
theorem signed : SignedArrow (signedPath (X := X) (exact := exact)) (signedPath (X := X) (exact := exact)) (raw rev) := by
  intro side
  apply Map.equal_of_apply_eq
  intro d point
  exact apex_ext (original (X := X)) (signed_project rev side point)
    (congrArg (fun map => map.apply point) (signed_cap rev side))
    (congrArg (fun map => map.apply point) (signed_line rev side))

def lift : Arrow (signedPath (X := X) (exact := exact)) (signedPath (X := X) (exact := exact)) :=
  ⟨raw rev, signed rev⟩

theorem lift_involutive : rev.lift.thenMap rev.lift = Arrow.id (signedPath (X := X) (exact := exact)) :=
  Arrow.ext (native rev).lift_involutive

def inverse : Inverse (E := SignatureNativePrefixCodeLineModels.category ends) rev.lift :=
  ⟨rev.lift, lift_involutive rev, lift_involutive rev⟩

theorem lift_left :
    rev.lift.thenMap (pathLeft (reflexivity X) (selected (X := X) (exact := exact))) =
      pathRight (reflexivity X) (selected (X := X) (exact := exact)) :=
  Arrow.ext (native rev).lift_left

theorem lift_right :
    rev.lift.thenMap (pathRight (reflexivity X) (selected (X := X) (exact := exact))) =
      pathLeft (reflexivity X) (selected (X := X) (exact := exact)) :=
  Arrow.ext (native rev).lift_right

theorem lift_trajectory :
    rev.lift.native.value.value.thenMap (trajectory (original (X := X))) =
      (trajectory (original (X := X))).thenMap (reversePath X.native.total) :=
  (native rev).lift_trajectory

/-- Fixing the original graph fixes its strict signed lift. -/
theorem lift_graph (fixed : C.thenDo (path X).graph rev.flip = (path X).graph) :
    (SignatureNativePrefixCodeLineLimits.pathGraph (reflexivity X) (selected (X := X) (exact := exact))).thenMap
      rev.lift = SignatureNativePrefixCodeLineLimits.pathGraph (reflexivity X) (selected (X := X) (exact := exact)) :=
  Arrow.ext ((native rev).lift_graph fixed)

/-- Any checked signed square with this native lift commutes with
    reversal as soon as its original old square does. -/
theorem lift_natural {Y : Model ends} {move : Arrow X Y} (next : Reversal Y exact)
    (pathMove : Arrow (signedPath (X := X) (exact := exact)) (signedPath (X := Y) (exact := exact)))
    (square : SignatureNativePrefixUniversePathSquares.Square
      (f := (reflexivity X).native) (g := (reflexivity Y).native) move.native move.native)
    (commutes : (reflexivity X).native.thenMap move.native = move.native.thenMap (reflexivity Y).native)
    (reads : pathMove.native = square.lift commutes)
    (natural : C.thenDo rev.flip square.old = C.thenDo square.old next.flip) :
    rev.lift.thenMap pathMove = pathMove.thenMap next.lift := by
  apply Arrow.ext
  change (raw rev).thenMap pathMove.native = pathMove.native.thenMap (raw next)
  exact (congrArg (raw rev).thenMap reads).trans
    (((native rev).lift_natural (native next) square commutes natural).trans
      (congrArg (fun arrow => arrow.thenMap (raw next)) reads).symm)

end Reversal

variable {old : Prefix B} {S' : Shape old.paths} {ends' : Bool → Endpoint S'}
  (checked : SignatureNativeMixedCodeLineEvaluated.Endpoints old ends') (X' : Model ends')
  (rev : Reversal X' checked.paths)

include rev in
/-- At a checked code-line installation the actual upper evaluation
    inherits its original mark from reversal of the marked lower leg. -/
theorem upperMarked :
    (SignatureNativeMixedCodeLineEvaluated.adjoin old checked).Marked
      (((SignatureNativeMixedCodeLineEvaluated.adjoin old checked).paths (Arrow.id X')).right) := by
  let installedPrefix := SignatureNativeMixedCodeLineEvaluated.adjoin old checked
  let rightArrow := pathRight (reflexivity X') (ready (reflexivity X') checked.paths)
  change installedPrefix.Marked rightArrow
  exact (congrArg (fun arrow => installedPrefix.Marked arrow) rev.lift_left).mp
    (installedPrefix.composeMarked (installedPrefix.isoMarked rev.inverse) (installedPrefix.leftMarked (Arrow.id X')))

/-- The original whole-cylinder shape of the installed code line reads
    the new reversal literally. -/
theorem wholeTotal_reverses :
    Reverses (P := (SignatureNativeMixedCodeLineEvaluated.adjoin old checked).paths)
      (Arrow.id X') rev.lift
      (SignatureNativeMixedCodeLineExtension.wholeTotalWith old ends' checked.unitEnds
        (fun f => ready f checked.paths)
        (SignatureNativePrefixCodeLineMatchingGlue.cones old ends' checked.arity checked.matching checked.kan)) :=
  rev.lift_trajectory

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePathReversal
