import CubicalSignatureNativeTorusDeclaredRelationCoherence

namespace NatCubical.Glue.Sections.SignatureNativeTorusProtectedFreeFace

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusJComposition (Site Filled Request request read upper)
open SignatureNativeTorusExplicitFreeComparison (upperMap)
open SignatureNativeTorusDeclaredRelationCoherence (upper_base_of_request upper_side_of_request)
open SignatureNativeRelativeSectionCubes (pathMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEndsMap)

universe u

noncomputable section

variable {S : Context.{u}} (site : Site S) (order : Bool)

private abbrev E := (data site.reader).total
private abbrev atPoint {d : Nat} (point : S.At d) := (data site.reader).point.apply (site.parameter.apply point)

private theorem kept_side {d e : Nat} (point : S.At d) (sub : CubeSub d e) (filled : (Filled site).At e)
    (held : (read site).apply filled = (request site order).apply (S.restrict point sub)) (side : Bool) :
    (E site).restrict (upper site filled) (CubeSub.close side) = (E site).restrict (atPoint site point) sub :=
  (upper_side_of_request site order side (S.restrict point sub) filled held).trans
    ((congrArg (data site.reader).point.apply (site.parameter.natural point sub).symm).trans
      ((data site.reader).point.natural (site.parameter.apply point) sub).symm)

private theorem kept_base {d e : Nat} (point : S.At d) (sub : CubeSub d e) (filled : (Filled site).At e)
    (held : (read site).apply filled = (request site order).apply (S.restrict point sub)) :
    (data site.reader).over.apply (upper site filled) =
      site.scope.total.restrict (site.parameter.apply point) (sub.thenDo CubeSub.weaken) :=
  (upper_base_of_request site order (S.restrict point sub) filled held).trans
    ((congrArg (fun point => site.scope.total.restrict point CubeSub.weaken) (site.parameter.natural point sub).symm).trans
      (site.scope.total.compose _ sub CubeSub.weaken))

/-- Read the whole square from a generalized path of protected fillers. -/
def squareAt {d : Nat} (point : S.At d) (cube : (Filled site).At (d+1))
    (held : (read site).apply cube = (request site order).apply (S.restrict point CubeSub.weaken)) :
    BasedSquare (data site.reader).over (site.parameter.apply point) (atPoint site point)
      (upper site ((Filled site).restrict cube (CubeSub.close false)))
      (upper site ((Filled site).restrict cube (CubeSub.close true))) where
  value := (E site).restrict (upper site cube) (swapFresh d)
  atBase := (((data site.reader).over.natural (upper site cube) (swapFresh d)).symm.trans
    (congrArg (fun cube => site.scope.total.restrict cube (swapFresh d))
      (kept_base site order point CubeSub.weaken cube held))).trans (by
        rw [site.scope.total.compose]
        exact congrArg (site.scope.total.restrict (site.parameter.apply point)) (by funext _; rfl))
  lower := by
    change (E site).restrict ((E site).restrict (upper site cube) (swapFresh d)) (CubeSub.close false) = _
    rw [(E site).compose, swap_close]
    exact (upperMap site).natural cube (CubeSub.close false)
  upper := by
    change (E site).restrict ((E site).restrict (upper site cube) (swapFresh d)) (CubeSub.close true) = _
    rw [(E site).compose, swap_close]
    exact (upperMap site).natural cube (CubeSub.close true)
  side side := by
    change (E site).restrict ((E site).restrict (upper site cube) (swapFresh d)) (closeJ d side) = _
    rw [(E site).compose, swap_close_lift]
    exact kept_side site order point CubeSub.weaken cube held side

theorem squareAt_natural {d e : Nat} {point : S.At d} {next : S.At e}
    {cube : (Filled site).At (d+1)} {after : (Filled site).At (e+1)}
    {held : (read site).apply cube = (request site order).apply (S.restrict point CubeSub.weaken)}
    {heldAfter : (read site).apply after = (request site order).apply (S.restrict next CubeSub.weaken)}
    (sub : CubeSub d e) (agrees : (Filled site).restrict cube sub.lift = after) :
    (E site).restrict (squareAt site order point cube held).value sub.lift.lift =
      (squareAt site order next after heldAfter).value := by
  change (E site).restrict ((E site).restrict (upper site cube) (swapFresh d)) sub.lift.lift =
    (E site).restrict (upper site after) (swapFresh e)
  rw [(E site).compose, swap_lift_lift, ← (E site).compose]
  exact congrArg (fun cube => (E site).restrict cube (swapFresh e))
    (((upperMap site).natural cube sub.lift).trans (congrArg (upperMap site).apply agrees))

abbrev Track := RelativeMapHomotopy (request site order) (read site)

variable (line : Track site order)

abbrev endEdge {d : Nat} (side : Bool) (point : S.At d) := upper site ((line.atEnd side).value.apply point)

/-- The remaining free face of a whole protected line is a based
    square between the two originally specified free edges. -/
def square {d : Nat} (point : S.At d) :
    BasedSquare (data site.reader).over (site.parameter.apply point) (atPoint site point)
      (endEdge site order line false point) (endEdge site order line true point) :=
  squareAt site order point (line.line point) ((line.lineAt point).trans ((request site order).natural point CubeSub.weaken))

theorem square_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E site).restrict (square site order line point).value sub.lift.lift =
      (square site order line (S.restrict point sub)).value :=
  squareAt_natural site order sub (line.natural point sub)

abbrev Parallel := RelativeMapHomotopy ((pathMap (request site order) line).thenMap (relativeEndsMap (read site)))
  (relativeEndsMap (read site))

variable (higher : Parallel site order line)

private abbrev time (d : Nat) : CubeSub d ((d+1)+1) := CubeSub.weaken.thenDo CubeSub.weaken.lift

private theorem higher_horn {d : Nat} (point : S.At d) :
    (read site).apply (higher.line point) = (request site order).apply (S.restrict point (time d)) := by
  have named := congrArg (fun cube => cube.named) (higher.lineAt point)
  change (read site).apply (higher.line point) =
    (Request site).restrict ((read site).apply (line.line point)) CubeSub.weaken.lift at named
  exact named.trans ((congrArg (fun cube => (Request site).restrict cube CubeSub.weaken.lift) (line.lineAt point)).trans
    (((Request site).compose ((request site order).apply point) CubeSub.weaken CubeSub.weaken.lift).trans
      ((request site order).natural point (time d))))

private theorem higher_fixed {d : Nat} (point : S.At d) (side : Bool) :
    (Filled site).restrict (higher.line point) (CubeSub.close side) =
      (Filled site).restrict ((line.atEnd side).value.apply point) CubeSub.weaken :=
  congrArg (fun cube => cube.point side) (higher.lineAt point)

/-- A comparison of two protected lines reads as a homotopy of whole
    based squares fixing both free endpoint edges. -/
def cylinder {d : Nat} (point : S.At d) :
    BasedSquare (data site.reader).over (site.scope.total.restrict (site.parameter.apply point) CubeSub.weaken)
      ((E site).restrict (atPoint site point) CubeSub.weaken)
      ((E site).restrict (endEdge site order line false point) CubeSub.weaken.lift)
      ((E site).restrict (endEdge site order line true point) CubeSub.weaken.lift) where
  value := (E site).restrict (upper site (higher.line point)) (swapFresh (d+1))
  atBase := (((data site.reader).over.natural (upper site (higher.line point)) (swapFresh (d+1))).symm.trans
    (congrArg (fun cube => site.scope.total.restrict cube (swapFresh (d+1)))
      (kept_base site order point (time d) (higher.line point) (higher_horn site order line higher point)))).trans (by
        rw [site.scope.total.compose, site.scope.total.compose]
        exact congrArg (site.scope.total.restrict (site.parameter.apply point)) (by funext _; rfl))
  lower := by
    change (E site).restrict ((E site).restrict (upper site (higher.line point)) (swapFresh (d+1))) (CubeSub.close false) = _
    rw [(E site).compose, swap_close]
    exact ((upperMap site).natural (higher.line point) (CubeSub.close false)).trans
      ((congrArg (upperMap site).apply (higher_fixed site order line higher point false)).trans
        ((upperMap site).natural ((line.atEnd false).value.apply point) CubeSub.weaken).symm)
  upper := by
    change (E site).restrict ((E site).restrict (upper site (higher.line point)) (swapFresh (d+1))) (CubeSub.close true) = _
    rw [(E site).compose, swap_close]
    exact ((upperMap site).natural (higher.line point) (CubeSub.close true)).trans
      ((congrArg (upperMap site).apply (higher_fixed site order line higher point true)).trans
        ((upperMap site).natural ((line.atEnd true).value.apply point) CubeSub.weaken).symm)
  side sign := by
    change (E site).restrict ((E site).restrict (upper site (higher.line point)) (swapFresh (d+1))) (closeJ (d+1) sign) = _
    rw [(E site).compose, swap_close_lift]
    exact (kept_side site order point (time d) (higher.line point) (higher_horn site order line higher point) sign).trans
      (((E site).compose (atPoint site point) CubeSub.weaken CubeSub.weaken.lift).symm.trans
        (restrict_weaken_lift (E site) (atPoint site point) CubeSub.weaken))

theorem cylinder_face {d : Nat} (point : S.At d) (side : Bool) (atSide : Track site order)
    (selected : (higher.atEnd side).value = pathMap (request site order) atSide) :
    (E site).restrict (cylinder site order line higher point).value (CubeSub.close side).lift.lift =
      (square site order atSide point).value := by
  change (E site).restrict ((E site).restrict (upper site (higher.line point)) (swapFresh (d+1)))
    (CubeSub.close side).lift.lift = (E site).restrict (upper site (atSide.line point)) (swapFresh d)
  rw [(E site).compose, swap_lift_lift, ← (E site).compose]
  exact congrArg (fun cube => (E site).restrict cube (swapFresh d))
    (((upperMap site).natural (higher.line point) (CubeSub.close side).lift).trans
      (congrArg (upperMap site).apply (congrArg (fun map => map.apply point) selected)))

theorem cylinder_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E site).restrict (cylinder site order line higher point).value sub.lift.lift.lift =
      (cylinder site order line higher (S.restrict point sub)).value := by
  change (E site).restrict ((E site).restrict (upper site (higher.line point)) (swapFresh (d+1))) sub.lift.lift.lift =
    (E site).restrict (upper site (higher.line (S.restrict point sub))) (swapFresh (e+1))
  rw [(E site).compose, swap_lift_lift sub.lift, ← (E site).compose]
  exact congrArg (fun cube => (E site).restrict cube (swapFresh (e+1)))
    (((upperMap site).natural (higher.line point) sub.lift.lift).trans (congrArg (upperMap site).apply (higher.natural point sub)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusProtectedFreeFace
