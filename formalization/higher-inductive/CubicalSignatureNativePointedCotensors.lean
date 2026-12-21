import CubicalSignatureNativePointedCubeCalculus
import CubicalSignatureNativeUniverseCotensorContraction
import CubicalSignatureNativeUniverseRelativeCotensor

namespace NatCubical.Glue.Sections.SignatureNativePointedCotensors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePointedRoofs (Model Arrow Marked)
open SignatureNativePointedCubeCalculus (NativeCube pointImage pointConstant)
open SignatureNativeUniverseCotensors
  (cotensor readFamily nameFamily read_name name_read read_precompose name_precompose pullCube)
open SignatureNativeUniverseEnrichedRoofs (NativeCotensor)
open SignatureNativeUniverseRelativeCotensor (literalCotensor preservesMarking)

universe u

noncomputable section

variable {B : Context.{u}} {A C D : Model B} {rank : Nat}

def pointFamily (target : Model B) :
    FamilyMap (Map.identityMap B) target.family.family.projection (Map.identityMap B) :=
  ⟨target.point, target.sectionAt⟩

def pointCube (target : Model B) (rank : Nat) :
    SignatureNativeUniverseCotensors.Cube (Map.identityMap B) target.family rank :=
  ⟨pointConstant target rank, fun probe => target.sectionAt probe.1⟩

/-- The literal cotensor carries the constant name of the actual external point. -/
def model (target : Model B) (rank : Nat) : Model B where
  family := cotensor target.family rank
  point := (nameFamily target.family rank (pointCube target rank)).value
  sectionAt parameter := (nameFamily target.family rank (pointCube target rank)).over parameter

theorem model_point_read (target : Model B) (rank : Nat) :
    readFamily target.family rank (pointFamily (model target rank)) = pointCube target rank :=
  read_name target.family rank (pointCube target rank)

/-- A strict cube preserves the named point simultaneously at every exterior probe. -/
structure StrictCube (source target : Model B) (rank : Nat) where
  value : NativeCube source target rank
  point_eq : pointImage value = pointConstant target rank

namespace StrictCube

theorem ext {first next : StrictCube A C rank} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def constant (arrow : Arrow A C) (rank : Nat) : StrictCube A C rank :=
  ⟨SignatureNativeUniverseEnrichedRoofs.Cube.constant arrow.value,
    Map.equal_of_apply_eq fun probe => congrArg (fun point => point.apply probe.1) arrow.point_eq⟩

def thenMap (first : StrictCube A C rank) (next : StrictCube C D rank) : StrictCube A D rank :=
  ⟨first.value.thenMap next.value, Map.equal_of_apply_eq fun probe =>
    (congrArg (fun member => next.value.value.apply (member, probe.2))
      (congrArg (fun point : Map (Parameters B rank) C.family.family.total =>
        point.apply probe) first.point_eq)).trans
      (congrArg (fun point : Map (Parameters B rank) D.family.family.total =>
        point.apply probe) next.point_eq)⟩

def restrict (cube : StrictCube A C rank) {degree : Nat} (sub : CubeSub rank degree) :
    StrictCube A C degree :=
  ⟨cube.value.restrict sub, Map.equal_of_apply_eq fun probe =>
    congrArg (fun point => point.apply ((SignatureAlgebraMapCubes.time B sub).apply probe)) cube.point_eq⟩

end StrictCube

theorem point_read_precompose (arrow : SignatureNativeUniverseRoofs.Arrow A.family (model C rank).family) :
    (readFamily C.family rank ((pointFamily A).thenFamily arrow)).value =
      pointImage (readFamily C.family rank arrow) :=
  congrArg FamilyMap.value (read_precompose C.family rank (pointFamily A) arrow)

def read (arrow : Arrow A (model C rank)) : StrictCube A C rank where
  value := readFamily C.family rank arrow.value
  point_eq := by
    have pointEquation : (pointFamily A).thenFamily arrow.value = pointFamily (model C rank) :=
      FamilyMap.equal_of_value_eq fun probe => congrArg (fun point => point.apply probe) arrow.point_eq
    exact (point_read_precompose (A := A) arrow.value).symm.trans
      ((congrArg (fun named => (readFamily C.family rank named).value) pointEquation).trans
        (congrArg FamilyMap.value (model_point_read C rank)))

def name (cube : StrictCube A C rank) : Arrow A (model C rank) where
  value := nameFamily C.family rank cube.value
  point_eq := by
    have same : pullCube C.family rank (pointFamily A) cube.value = pointCube C rank :=
      FamilyMap.equal_of_value_eq fun probe => congrArg (fun point => point.apply probe) cube.point_eq
    exact congrArg FamilyMap.value
      ((name_precompose C.family rank (pointFamily A) cube.value).symm.trans
        (congrArg (nameFamily C.family rank) same))

theorem read_name_strict (cube : StrictCube A C rank) : read (name cube) = cube :=
  StrictCube.ext (read_name C.family rank cube.value)

theorem name_read_strict (arrow : Arrow A (model C rank)) : name (read arrow) = arrow :=
  Arrow.ext (name_read C.family rank arrow.value)

def evaluation (target : Model B) (rank : Nat) : StrictCube (model target rank) target rank :=
  read (Arrow.id (model target rank))

def constantArrow (target : Model B) (rank : Nat) : Arrow target (model target rank) :=
  name (StrictCube.constant (Arrow.id target) rank)

/-- Acting on an entire clock by a strict cube preserves the named point. -/
def diagonal (cube : StrictCube A C rank) : Arrow (model A rank) (model C rank) :=
  name ((evaluation A rank).thenMap cube)

theorem diagonal_marked (arrow : Arrow A C) (covered : Marked arrow) (rank : Nat) :
    Marked (diagonal (StrictCube.constant arrow rank)) :=
  preservesMarking arrow.value rank covered

end
end NatCubical.Glue.Sections.SignatureNativePointedCotensors
