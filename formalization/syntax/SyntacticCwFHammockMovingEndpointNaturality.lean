import SyntacticCwFHammockMovingEndpointLeg

namespace SyntacticCwF.Hammock.MovingEndpointLeg

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open FixedShapes (Square)

universe u

variable {C A B : SortCategory.{u,u}} (M : Marking C)
variable {source : Functor A C} {target : Functor B C}

/-- A comparison which preserves the actual moving endpoint, including
    the original arrow at that endpoint. -/
structure OverMap (source : Functor A C) (target : Functor B C) where
  functor : Functor A B
  endpoint (x : A.Obj) : target.obj (functor.obj x) = source.obj x
  reads {x y : A.Obj} (f : A.Hom x y) : HEq (target.map (functor.map f)) (source.map f)

private def moveLeg {X X' Y : C.Obj} (same : X = X') {direction : Direction}
    (leg : Edge M direction X' Y) : Edge M direction X Y :=
  same.symm ▸ leg

private theorem moveSquare {X U X' U' Y : C.Obj} (front : X = X') (back : U = U')
    {f : C.Hom X U} {g : C.Hom X' U'} (reads : HEq f g) {direction : Direction}
    {first : Edge M direction X' Y} {next : Edge M direction U' Y}
    (commutes : Square M g (C.id Y) first next) :
    Square M f (C.id Y) (moveLeg M front first) (moveLeg M back next) := by
  cases front
  cases back
  cases eq_of_heq reads
  exact commutes

namespace OverMap

variable (F : OverMap source target) (Y : C.Obj) (direction : Direction)

def extendObject (x : Object M source Y direction) : Object M target Y direction :=
  ⟨F.functor.obj x.old, moveLeg M (F.endpoint x.old) x.leg⟩

/-- Attach the same signed arrow to a comparison over the moving
    endpoint. Each new square reads the original square. -/
def extend : Functor (category M source Y direction) (category M target Y direction) where
  obj := F.extendObject M Y direction
  map move := ⟨F.functor.map move.old,
    moveSquare M (F.endpoint _) (F.endpoint _) (F.reads _) move.square⟩
  map_id x := Move.ext (F.functor.map_id x.old)
  map_comp first next := Move.ext (F.functor.map_comp first.old next.old)

variable {M Y direction} {F G : OverMap source target}

private theorem stationary {X Y : C.Obj} {direction : Direction} (leg : Edge M direction X Y) :
    Square M (C.id X) (C.id Y) leg leg := by
  cases direction
  · exact (C.id_then leg).trans (C.then_id leg).symm
  · exact (C.id_then leg.val).trans (C.then_id leg.val).symm

/-- A natural transformation whose endpoint component is the identity
    extends across either sign without changing the attached arrow. -/
def extendTransformation (comparison : Transformation F.functor G.functor)
    (stationaryAt : ∀ x, HEq (target.map (comparison.component x)) (C.id (source.obj x))) :
    Transformation (F.extend M Y direction) (G.extend M Y direction) where
  component x := ⟨comparison.component x.old,
    moveSquare M (F.endpoint x.old) (G.endpoint x.old) (stationaryAt x.old) (stationary x.leg)⟩
  natural f := Move.ext (comparison.natural f.old)

end OverMap
end SyntacticCwF.Hammock.MovingEndpointLeg
