import CubicalSignatureNativePointedCotensors
import CubicalSignatureNativeUniverseCotensorLocalization

namespace NatCubical.Glue.Sections.SignatureNativePointedRelativeCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Arrow Marked liftPullback category)
open SignatureNativePointedCotensors (StrictCube constantArrow diagonal read)
open SignatureNativeUniverseCotensorLocalization (literalUniform)
open SignatureNativeUniverseRelativeCotensor (literalCotensor)
open SignatureNativeUniverseEnrichedRoofs (MarkedCotensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

universe u

noncomputable section

variable {B : Context.{u}} {rank : Nat} {A U V W : Model B}

private theorem uniform (B : Context.{u}) (rank : Nat) : MarkedCotensor (literalCotensor B rank) :=
  literalUniform B rank

def pullback (left : Arrow U A) (cover : Marked left) :
    Pullback (D := category B) (constantArrow A rank) (diagonal (StrictCube.constant left rank)) :=
  liftPullback _ _ (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.pullback
    (uniform B rank) left.value cover)

abbrev model (left : Arrow U A) (cover : Marked left) : Model B := (pullback (rank := rank) left cover).apex

abbrev projection (left : Arrow U A) (cover : Marked left) : Arrow (model (rank := rank) left cover) A :=
  (pullback left cover).left

theorem projection_marked (left : Arrow U A) (cover : Marked left) :
    Marked (projection (rank := rank) left cover) :=
  (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.chosen (uniform B rank) left.value cover).property

abbrev curve (left : Arrow U A) (cover : Marked left) :
    Arrow (model (rank := rank) left cover) (SignatureNativePointedCotensors.model U rank) :=
  (pullback left cover).right

def evaluate (left : Arrow U A) (cover : Marked left) : StrictCube (model (rank := rank) left cover) U rank :=
  read (curve left cover)

theorem evaluate_over (left : Arrow U A) (cover : Marked left) :
    (evaluate left cover).thenMap (StrictCube.constant left rank) =
      StrictCube.constant (projection left cover) rank :=
  StrictCube.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.evaluate_over
    (uniform B rank) left.value cover)

section Names

open SignatureNativeUniverseEnrichedRoofs (Cube)

private theorem constant_square (left : Arrow U A) :
    left.thenMap (constantArrow A rank) =
      (constantArrow U rank).thenMap (diagonal (StrictCube.constant left rank)) := by
  apply Arrow.ext
  let co := literalCotensor B rank
  exact (co.constant_name left.value).symm.trans
    ((congrArg co.name (Cube.identity_thenMap (Cube.constant left.value)).symm).trans
      (co.name_diagonal (Cube.identity U.family rank) (Cube.constant left.value)).symm)

def constant (left : Arrow U A) (cover : Marked left) : Arrow U (model (rank := rank) left cover) :=
  (pullback left cover).lift left (constantArrow U rank) (constant_square left)

theorem constant_projection (left : Arrow U A) (cover : Marked left) :
    (constant left cover).thenMap (projection (rank := rank) left cover) = left :=
  (pullback left cover).lift_left left (constantArrow U rank) (constant_square left)

theorem constant_evaluate (left : Arrow U A) (cover : Marked left) :
    (StrictCube.constant (constant left cover) rank).thenMap (evaluate left cover) =
      StrictCube.constant (Arrow.id U) rank :=
  StrictCube.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.constant_evaluate (uniform B rank) left.value cover)

private theorem map_square {left : Arrow U A} (cover : Marked left) (next : Arrow V A)
    (value : StrictCube U V rank)
    (over : value.thenMap (StrictCube.constant next rank) = StrictCube.constant left rank) :
    (projection left cover).thenMap (constantArrow A rank) =
      ((curve left cover).thenMap (diagonal value)).thenMap (diagonal (StrictCube.constant next rank)) := by
  let root := (curve (rank := rank) left cover).value
  let co := literalCotensor B rank
  have same := (co.diagonal_thenMap value.value (Cube.constant next.value)).trans
    (congrArg co.diagonal (congrArg StrictCube.value over))
  exact Arrow.ext ((congrArg Arrow.value (pullback (rank := rank) left cover).square).trans
    ((congrArg root.thenFamily same.symm).trans (FamilyMap.equal_of_value_eq fun _ => rfl)))

def map {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : StrictCube U V rank)
    (over : value.thenMap (StrictCube.constant next rank) = StrictCube.constant left rank) :
    Arrow (model (rank := rank) left a) (model (rank := rank) next b) :=
  (pullback next b).lift (projection left a) ((curve left a).thenMap (diagonal value)) (map_square a next value over)

theorem map_projection {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : StrictCube U V rank)
    (over : value.thenMap (StrictCube.constant next rank) = StrictCube.constant left rank) :
    (map a b value over).thenMap (projection next b) = projection left a :=
  (pullback next b).lift_left _ _ (map_square a next value over)

theorem map_evaluate {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : StrictCube U V rank)
    (over : value.thenMap (StrictCube.constant next rank) = StrictCube.constant left rank) :
    (StrictCube.constant (map a b value over) rank).thenMap (evaluate next b) =
      (evaluate left a).thenMap value :=
  StrictCube.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.map_evaluate (uniform B rank) a b value.value (congrArg StrictCube.value over))

theorem map_identity {left : Arrow U A} (cover : Marked left)
    (over : (StrictCube.constant (Arrow.id U) rank).thenMap (StrictCube.constant left rank) =
      StrictCube.constant left rank) :
    map cover cover (StrictCube.constant (Arrow.id U) rank) over = Arrow.id (model left cover) :=
  Arrow.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.map_identity (uniform B rank) cover)

theorem map_then {left : Arrow U A} {middle : Arrow V A} {last : Arrow W A}
    (a : Marked left) (b : Marked middle) (c : Marked last)
    (one : StrictCube U V rank) (two : StrictCube V W rank)
    (oneOver : one.thenMap (StrictCube.constant middle rank) = StrictCube.constant left rank)
    (twoOver : two.thenMap (StrictCube.constant last rank) = StrictCube.constant middle rank)
    (bothOver : (one.thenMap two).thenMap (StrictCube.constant last rank) = StrictCube.constant left rank) :
    (map a b one oneOver).thenMap (map b c two twoOver) = map a c (one.thenMap two) bothOver :=
  Arrow.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.map_then (uniform B rank) a b c one.value two.value
    (congrArg StrictCube.value oneOver) (congrArg StrictCube.value twoOver) (congrArg StrictCube.value bothOver))

theorem map_constant {left : Arrow U A} {next : Arrow V A} (a : Marked left) (b : Marked next)
    (value : Arrow U V) (over : value.thenMap next = left)
    (cubeOver : (StrictCube.constant value rank).thenMap (StrictCube.constant next rank) =
      StrictCube.constant left rank) :
    (constant left a).thenMap (map a b (StrictCube.constant value rank) cubeOver) =
      value.thenMap (constant (rank := rank) next b) :=
  Arrow.ext (SignatureNativeUniverseEnrichedRoofs.RelativeCotensor.map_constant (uniform B rank) a b value.value (congrArg Arrow.value over)
    (congrArg StrictCube.value cubeOver))

end Names
end
end NatCubical.Glue.Sections.SignatureNativePointedRelativeCotensor
