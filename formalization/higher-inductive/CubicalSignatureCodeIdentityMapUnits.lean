import CubicalSignatureCodeIdentityMapComposition
import CubicalSignatureCodeIdentityMapHomotopies
import CubicalSignatureParameterizedMapWhiskering

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SignatureNativeAlgebraMaps (IdentityField)
open RelativeMapHomotopy (FixedSquare stationary stationary_end unitCoherence unitCoherence_zero unitCoherence_one unitCoherence_fixed)
open SignatureAlgebraMapCubes (At asParamRelative readLine readLine_end readLine_degenerate readLine_restrict time
  concatLine_congr namedConcat relativeJoin)

universe u

variable {source target : IdentityField.{u}} {base : Map source.base target.base} {rank : Nat}
  (cube : Square (source := source) (target := target) base rank)

set_option hygiene false in
local notation "face" => SignatureAlgebraMapCubes.restrict
set_option hygiene false in
local notation "SourceId" => constantSquare (rank := rank) (IdentityField.Square.identity source)
set_option hygiene false in
local notation "TargetId" => constantSquare (rank := rank) (IdentityField.Square.identity target)
set_option hygiene false in
local notation "Cross" => At (source := source.endpoint false) (target := target.endpoint true) base
set_option hygiene false in
local notation "Kan" => (target.endpoint true).family.kan

private theorem firstPath_sourceId : firstPath (SourceId) cube = cube.path := rfl

private theorem nextPath_targetId : nextPath cube (TargetId) = cube.path := rfl

private theorem nextPath_sourceId :
    nextPath (SourceId) cube = face (face cube.path (CubeSub.close true : CubeSub (rank+1) rank)) CubeSub.weaken :=
  congrArg (fun path : Cross rank => face path CubeSub.weaken) cube.atTrue.symm

private theorem firstPath_targetId :
    firstPath cube (TargetId) = face (face cube.path (CubeSub.close false : CubeSub (rank+1) rank)) CubeSub.weaken :=
  congrArg (fun path : Cross rank => face path CubeSub.weaken) cube.atFalse.symm

/-- Keep the signed endpoints of the actual transport path while
forming its chosen left or right unit coherence. -/
def unitFixed (following : Bool) :
    FixedSquare (asParamRelative (face cube.path (CubeSub.close false : CubeSub (rank+1) rank)))
      (asParamRelative (face cube.path (CubeSub.close true : CubeSub (rank+1) rank))) where
  coherence := unitCoherence (Kan) (readLine cube.path) following
  fixed point side := by
    have atSide := unitCoherence_fixed (Kan) (readLine cube.path) following side point
    cases side
    · exact atSide.trans (congrArg
        (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end cube.path false))
    · exact atSide.trans (congrArg
        (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end cube.path true))

theorem unitFixed_one (following : Bool) : (unitFixed cube following).atEnd true = readLine cube.path :=
  unitCoherence_one (Kan) (readLine cube.path) following

private theorem stationary_right :
    readLine (nextPath (SourceId) cube) = stationary ((readLine cube.path).atEnd true) :=
  (congrArg readLine (nextPath_sourceId cube)).trans
    ((readLine_degenerate (face cube.path (CubeSub.close true : CubeSub (rank+1) rank))).trans
      (congrArg stationary (readLine_end cube.path true).symm))

private theorem stationary_left :
    readLine (firstPath cube (TargetId)) = stationary ((readLine cube.path).atEnd false) :=
  (congrArg readLine (firstPath_targetId cube)).trans
    ((readLine_degenerate (face cube.path (CubeSub.close false : CubeSub (rank+1) rank))).trans
      (congrArg stationary (readLine_end cube.path false).symm))

theorem leftUnit_fixed_zero :
    (unitFixed cube true).atEnd false = readLine (compose (SourceId) cube).path := by
  refine (unitCoherence_zero (Kan) (readLine cube.path) true).trans ?_
  let first := firstPath (SourceId) cube
  let next := nextPath (SourceId) cube
  let join := pathsJoin (SourceId) cube
  exact (concatLine_congr (congrArg readLine (firstPath_sourceId cube).symm)
    (stationary_right cube).symm (stationary_end ((readLine cube.path).atEnd true) false).symm
    (relativeJoin first next join)).trans (namedConcat first next join).symm

theorem rightUnit_fixed_zero :
    (unitFixed cube false).atEnd false = readLine (compose cube (TargetId)).path := by
  refine (unitCoherence_zero (Kan) (readLine cube.path) false).trans ?_
  let first := firstPath cube (TargetId)
  let next := nextPath cube (TargetId)
  let join := pathsJoin cube (TargetId)
  exact (concatLine_congr (stationary_left cube).symm (congrArg readLine (nextPath_targetId cube).symm)
    (stationary_end ((readLine cube.path).atEnd false) true)
    (relativeJoin first next join)).trans (namedConcat first next join).symm

/-- The left unit of whole code-identity comparison, as a new cube of
the same original map presheaf. -/
def leftUnit : Square (source := source) (target := target) base (rank+1) :=
  fromFixedSquare cube (unitFixed cube true)

theorem leftUnit_zero :
    restrict (leftUnit cube) (CubeSub.close false : CubeSub (rank+1) rank) = compose (SourceId) cube :=
  fromFixedSquare_end cube (unitFixed cube true) false _ rfl rfl (leftUnit_fixed_zero cube)

theorem leftUnit_one :
    restrict (leftUnit cube) (CubeSub.close true : CubeSub (rank+1) rank) = cube :=
  fromFixedSquare_end cube (unitFixed cube true) true _ rfl rfl (unitFixed_one cube true)

/-- The right unit of whole code-identity comparison, with the same
supplied endpoint families. -/
def rightUnit : Square (source := source) (target := target) base (rank+1) :=
  fromFixedSquare cube (unitFixed cube false)

theorem rightUnit_zero :
    restrict (rightUnit cube) (CubeSub.close false : CubeSub (rank+1) rank) = compose cube (TargetId) :=
  fromFixedSquare_end cube (unitFixed cube false) false _ rfl rfl (rightUnit_fixed_zero cube)

theorem rightUnit_one :
    restrict (rightUnit cube) (CubeSub.close true : CubeSub (rank+1) rank) = cube :=
  fromFixedSquare_end cube (unitFixed cube false) true _ rfl rfl (unitFixed_one cube false)

theorem unitFixed_restrict {degree : Nat} (following : Bool) (sub : CubeSub rank degree) :
    (unitFixed cube following).coherence.precompose (time (source.endpoint false).family.family.total sub) =
      (unitFixed (restrict cube sub) following).coherence :=
  congrArg (fun path => unitCoherence (Kan) path following) (readLine_restrict cube.path sub).symm

theorem leftUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (leftUnit cube) sub.lift = leftUnit (restrict cube sub) :=
  fromFixedSquare_restrict cube (unitFixed cube true) sub (unitFixed (restrict cube sub) true)
    (unitFixed_restrict cube true sub)

theorem rightUnit_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (rightUnit cube) sub.lift = rightUnit (restrict cube sub) :=
  fromFixedSquare_restrict cube (unitFixed cube false) sub (unitFixed (restrict cube sub) false)
    (unitFixed_restrict cube false sub)

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
