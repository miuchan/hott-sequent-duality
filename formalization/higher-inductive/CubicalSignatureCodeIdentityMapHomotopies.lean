import CubicalSignatureCodeIdentityMapCubes
import CubicalSignatureParameterizedMapSquares
import CubicalSignatureFixedMapCoherence

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureNativeAlgebraMaps (IdentityField)
open RelativeMapHomotopy (FixedSquare)
open SignatureAlgebraMapCubes (asParamRelative readLine nameSquare restrict_compose restrict_id
  nameSquare_earlier_fixed nameSquare_end_eq nameSquare_restrict thenMap_restrict constant time)

universe u

variable {source target : IdentityField.{u}} {base : Map source.base target.base} {rank : Nat}
  (reference : Square (source := source) (target := target) base rank)

set_option hygiene false in
local notation "face" => SignatureAlgebraMapCubes.restrict

variable (change : FixedSquare
  (asParamRelative (face reference.path (CubeSub.close false : CubeSub (rank+1) rank)))
  (asParamRelative (face reference.path (CubeSub.close true : CubeSub (rank+1) rank))))

private abbrev nameChange :=
  nameSquare (source := source.endpoint false) (target := target.endpoint true) (base := base) (rank := rank) change.coherence

/-- A fixed-endpoint change of transport coherence gives a cube of actual comparisons with
    the two endpoint maps held fixed in its newest exterior dimension. -/
def fromFixedSquare : Square (source := source) (target := target) base (rank+1) where
  lower := face reference.lower CubeSub.weaken
  upper := face reference.upper CubeSub.weaken
  path := face (nameChange reference change) (swapFresh rank)
  atFalse := by
    refine (restrict_compose (nameChange reference change) _ _).trans ?_
    refine (congrArg (face (nameChange reference change)) (swap_close rank false)).trans ?_
    refine (nameSquare_earlier_fixed (source := source.endpoint false) (target := target.endpoint true)
      change.coherence false _ (fun point => change.fixed point false)).trans ?_
    exact (congrArg (fun cube => face cube CubeSub.weaken) reference.atFalse).trans
      (thenMap_restrict reference.lower (constant target.transport.forward) CubeSub.weaken)
  atTrue := by
    refine (restrict_compose (nameChange reference change) _ _).trans ?_
    refine (congrArg (face (nameChange reference change)) (swap_close rank true)).trans ?_
    refine (nameSquare_earlier_fixed (source := source.endpoint false) (target := target.endpoint true)
      change.coherence true _ (fun point => change.fixed point true)).trans ?_
    exact (congrArg (fun cube => face cube CubeSub.weaken) reference.atTrue).trans
      (thenMap_restrict (constant source.transport.forward) reference.upper CubeSub.weaken)

theorem fromFixedSquare_end (side : Bool) (ending : Square (source := source) (target := target) base rank)
    (lower : reference.lower = ending.lower) (upper : reference.upper = ending.upper)
    (coherence : change.atEnd side = readLine ending.path) :
    restrict (fromFixedSquare reference change) (CubeSub.close side : CubeSub (rank+1) rank) = ending := by
  refine Square.ext ((restrict_compose reference.lower CubeSub.weaken (CubeSub.close side)).trans ((restrict_id _).trans lower))
    ((restrict_compose reference.upper CubeSub.weaken (CubeSub.close side)).trans ((restrict_id _).trans upper)) ?_
  exact (restrict_compose (nameChange reference change) (swapFresh rank) (CubeSub.close side).lift).trans
    ((congrArg (face (nameChange reference change)) (swap_close_lift rank side)).trans
      (nameSquare_end_eq (source := source.endpoint false) (target := target.endpoint true) change.coherence side ending.path coherence))

theorem fromFixedSquare_restrict {degree : Nat} (sub : CubeSub rank degree)
    (moved : FixedSquare
      (asParamRelative (face (restrict reference sub).path (CubeSub.close false : CubeSub (degree+1) degree)))
      (asParamRelative (face (restrict reference sub).path (CubeSub.close true : CubeSub (degree+1) degree))))
    (reading : change.coherence.precompose (time (source.endpoint false).family.family.total sub) = moved.coherence) :
    restrict (fromFixedSquare reference change) sub.lift = fromFixedSquare (restrict reference sub) moved := by
  have lower := (restrict_compose reference.lower CubeSub.weaken sub.lift).trans
    ((congrArg (face reference.lower) (weaken_lift sub)).trans (restrict_compose reference.lower sub CubeSub.weaken).symm)
  have upper := (restrict_compose reference.upper CubeSub.weaken sub.lift).trans
    ((congrArg (face reference.upper) (weaken_lift sub)).trans (restrict_compose reference.upper sub CubeSub.weaken).symm)
  refine Square.ext lower upper ?_
  refine (restrict_compose (nameChange reference change) (swapFresh rank) sub.lift.lift).trans ?_
  refine (congrArg (face (nameChange reference change)) (swap_lift_lift sub)).trans ?_
  refine (restrict_compose (nameChange reference change) sub.lift.lift (swapFresh degree)).symm.trans ?_
  refine congrArg (fun cube => face cube (swapFresh degree)) ?_
  exact (nameSquare_restrict (source := source.endpoint false) (target := target.endpoint true) change.coherence sub).trans
    (congrArg (nameSquare (source := source.endpoint false) (target := target.endpoint true)) reading)

theorem fromFixedSquare_restrict_to {degree : Nat} (sub : CubeSub rank degree)
    (ending : Square (source := source) (target := target) base degree)
    (referenceChange : restrict reference sub = ending)
    (moved : FixedSquare
      (asParamRelative (face ending.path (CubeSub.close false : CubeSub (degree+1) degree)))
      (asParamRelative (face ending.path (CubeSub.close true : CubeSub (degree+1) degree))))
    (reading : change.coherence.precompose (time (source.endpoint false).family.family.total sub) = moved.coherence) :
    restrict (fromFixedSquare reference change) sub.lift = fromFixedSquare ending moved := by
  cases referenceChange
  exact fromFixedSquare_restrict reference change sub moved reading

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
