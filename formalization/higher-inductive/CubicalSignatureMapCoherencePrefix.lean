import CubicalSignatureParameterizedMapSquares
import CubicalSignatureFixedMapCoherence

namespace NatCubical.Glue.Sections.SignatureAlgebraMapCubes

open BoundSides (CubeSub)
open SquareAxes (closeJ swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureNativeAlgebraMaps (UniverseField)
open RelativeMapHomotopy (FixedSquare)

universe u

variable {source target : UniverseField.{u}} {base : Map source.base target.base} {rank : Nat}

private theorem closePrefix (path : At (source := source) (target := target) base (rank+1)) (side : Bool) :
    restrict (restrict path (CubeSub.weaken : CubeSub rank (rank+1)).lift) (CubeSub.close side) =
      restrict (restrict path (CubeSub.close side : CubeSub (rank+1) rank)) CubeSub.weaken :=
  (restrict_compose path _ _).trans
    ((congrArg (restrict path) (CubeSub.lift_close (CubeSub.weaken : CubeSub rank (rank+1)) side)).trans
      (restrict_compose path _ _).symm)

private theorem prefixUnchanged (path : At (source := source) (target := target) base (rank+1)) (side : Bool) :
    restrict (restrict path (CubeSub.weaken : CubeSub rank (rank+1)).lift) (closeJ rank side) = path := by
  refine (restrict_compose path _ _).trans ?_
  have shape : (CubeSub.weaken : CubeSub rank (rank+1)).lift.thenDo (closeJ rank side) = CubeSub.identity := by
    rw [CubeSub.lift_compose, weaken_close, cube_lift_identity]
  exact (congrArg (restrict path) shape).trans (restrict_id path)

variable {lower upper : At (source := source) (target := target) base rank}
  (lead : At (source := source) (target := target) base (rank+1))
  (square : FixedSquare (asParamRelative lower) (asParamRelative upper))
  (joins : restrict lead (CubeSub.close true : CubeSub (rank+1) rank) = lower)

private def turn := restrict (nameSquare square.coherence) (swapFresh rank)

private theorem turn_end (side : Bool) :
    restrict (turn square) (CubeSub.close side : CubeSub (rank+2) (rank+1)) =
      restrict (if side then upper else lower) CubeSub.weaken := by
  refine (restrict_compose (nameSquare square.coherence) _ _).trans ?_
  refine (congrArg (restrict (nameSquare square.coherence)) (swap_close rank side)).trans ?_
  exact nameSquare_earlier_fixed square.coherence side (if side then upper else lower)
    (fun point => by cases side <;> exact square.fixed point _)

private theorem turn_outer (side : Bool) (tail : At (source := source) (target := target) base (rank+1))
    (faces : square.atEnd side = readLine tail) : restrict (turn square) (closeJ rank side) = tail :=
  (restrict_compose (nameSquare square.coherence) _ _).trans
    ((congrArg (restrict (nameSquare square.coherence)) (swap_close_lift rank side)).trans
      (nameSquare_end_eq square.coherence side tail faces))

include joins in
private theorem joinsTurn : restrict (restrict lead (CubeSub.weaken : CubeSub rank (rank+1)).lift)
      (CubeSub.close true : CubeSub (rank+2) (rank+1)) = restrict (turn square) (CubeSub.close false) :=
  (closePrefix lead true).trans ((congrArg (fun cube => restrict cube CubeSub.weaken) joins).trans
    (turn_end square false).symm)

private def prefixCube : At (source := source) (target := target) base (rank+2) :=
  restrict (concatenate (restrict lead (CubeSub.weaken : CubeSub rank (rank+1)).lift)
    (turn square) (joinsTurn lead square joins)) (swapFresh rank)

private theorem prefixCube_fixed (side : Bool) :
    restrict (prefixCube lead square joins) (closeJ rank side) =
      restrict (if side then upper else restrict lead (CubeSub.close false : CubeSub (rank+1) rank)) CubeSub.weaken := by
  refine (restrict_compose _ (swapFresh rank) (closeJ rank side)).trans ?_
  refine (congrArg (restrict _) (swap_close_lift rank side)).trans ?_
  cases side
  · exact (concatenate_left _ _ _).trans (closePrefix lead false)
  · exact (concatenate_right _ _ _).trans (turn_end square true)

/-- Concatenation with a fixed prefix acts on homotopies between paths
    while retaining the two outer endpoint maps literally. -/
def prefixCoherence :
    FixedSquare (asParamRelative (restrict lead (CubeSub.close false : CubeSub (rank+1) rank)))
      (asParamRelative upper) where
  coherence := readSquare (prefixCube lead square joins)
  fixed point side := by
    cases side
    · exact readSquare_earlier_fixed _ false _ (prefixCube_fixed lead square joins false) point
    · exact readSquare_earlier_fixed _ true _ (prefixCube_fixed lead square joins true) point

theorem prefixCoherence_end (side : Bool)
    (tail : At (source := source) (target := target) base (rank+1)) (face : square.atEnd side = readLine tail)
    (direct : restrict lead (CubeSub.close true : CubeSub (rank+1) rank) = restrict tail (CubeSub.close false)) :
    (prefixCoherence lead square joins).atEnd side = readLine (concatenate lead tail direct) := by
  refine (readSquare_end (prefixCube lead square joins) side).trans (congrArg readLine ?_)
  let first := restrict lead (CubeSub.weaken : CubeSub rank (rank+1)).lift
  let next := turn square
  let join := joinsTurn lead square joins
  refine (restrict_compose (concatenate first next join) (swapFresh rank) (CubeSub.close side)).trans ?_
  refine (congrArg (restrict (concatenate first next join)) (swap_close rank side)).trans ?_
  have leading := prefixUnchanged lead side
  have trailing := turn_outer square side tail face
  have localJoin : restrict (restrict first (closeJ rank side)) (CubeSub.close true : CubeSub (rank+1) rank) =
      restrict (restrict next (closeJ rank side)) (CubeSub.close false) :=
    (congrArg (fun value => restrict value (CubeSub.close true)) leading).trans
      (direct.trans (congrArg (fun value => restrict value (CubeSub.close false)) trailing).symm)
  exact (concatenate_restrict first next join (CubeSub.close side) localJoin).trans
    (concatenate_congr leading trailing localJoin direct)

private theorem rename_swap {degree : Nat}
    (cube : At (source := source) (target := target) base (rank+2)) (sub : CubeSub rank degree) :
    restrict (restrict cube (swapFresh rank)) sub.lift.lift =
      restrict (restrict cube sub.lift.lift) (swapFresh degree) :=
  (restrict_compose cube _ _).trans ((congrArg (restrict cube) (swap_lift_lift sub)).trans
    (restrict_compose cube _ _).symm)

private theorem weaken_exterior {degree : Nat}
    (cube : At (source := source) (target := target) base (rank+1)) (sub : CubeSub rank degree) :
    restrict (restrict cube (CubeSub.weaken : CubeSub rank (rank+1)).lift) sub.lift.lift =
      restrict (restrict cube sub.lift) (CubeSub.weaken : CubeSub degree (degree+1)).lift := by
  refine (restrict_compose cube _ _).trans ?_
  have shape : (CubeSub.weaken : CubeSub rank (rank+1)).lift.thenDo sub.lift.lift =
      sub.lift.thenDo (CubeSub.weaken : CubeSub degree (degree+1)).lift := by
    rw [CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift]
  exact (congrArg (restrict cube) shape).trans (restrict_compose cube _ _).symm

private theorem turn_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (turn square) sub.lift.lift =
      turn (lower := restrict lower sub) (upper := restrict upper sub) (square.precompose (time source.family.family.total sub)) := by
  refine (rename_swap (nameSquare square.coherence) sub).trans ?_
  exact congrArg (fun cube => restrict cube (swapFresh degree)) (nameSquare_restrict square.coherence sub)

theorem prefixCoherence_restrict {degree : Nat} (sub : CubeSub rank degree)
    (changedJoin : restrict (restrict lead sub.lift) (CubeSub.close true : CubeSub (degree+1) degree) = restrict lower sub) :
    (prefixCoherence lead square joins).coherence.precompose (time source.family.family.total sub) =
      (prefixCoherence (lower := restrict lower sub) (upper := restrict upper sub) (restrict lead sub.lift)
        (square.precompose (time source.family.family.total sub)) changedJoin).coherence := by
  refine (readSquare_restrict (prefixCube lead square joins) sub).symm.trans (congrArg readSquare ?_)
  let clock := time source.family.family.total sub
  let moved : FixedSquare (asParamRelative (restrict lower sub)) (asParamRelative (restrict upper sub)) := square.precompose clock
  let first := restrict lead (CubeSub.weaken : CubeSub rank (rank+1)).lift
  let next := turn square
  let join := joinsTurn lead square joins
  refine (rename_swap (concatenate first next join) sub).trans (congrArg (fun cube => restrict cube (swapFresh degree)) ?_)
  have leading := weaken_exterior lead sub
  have trailing := turn_restrict square sub
  have after : restrict (restrict first sub.lift.lift) (CubeSub.close true : CubeSub (degree+2) (degree+1)) =
      restrict (restrict next sub.lift.lift) (CubeSub.close false) :=
    (congrArg (fun value => restrict value (CubeSub.close true)) leading).trans
      ((joinsTurn (restrict lead sub.lift) moved changedJoin).trans
        (congrArg (fun value => restrict value (CubeSub.close false)) trailing).symm)
  exact (concatenate_restrict first next join sub.lift after).trans
    (concatenate_congr leading trailing after (joinsTurn (restrict lead sub.lift) moved changedJoin))

theorem prefixCoherence_congr {lead' : At (source := source) (target := target) base (rank+1)}
    {lower' upper' : At (source := source) (target := target) base rank}
    (square' : FixedSquare (asParamRelative lower') (asParamRelative upper'))
    (join' : restrict lead' (CubeSub.close true : CubeSub (rank+1) rank) = lower')
    (leading : lead = lead') (low : lower = lower') (high : upper = upper')
    (paths : square.coherence = square'.coherence) :
    (prefixCoherence lead square joins).coherence = (prefixCoherence lead' square' join').coherence := by
  cases leading
  cases low
  cases high
  cases square
  cases square'
  cases paths
  rfl

end NatCubical.Glue.Sections.SignatureAlgebraMapCubes
