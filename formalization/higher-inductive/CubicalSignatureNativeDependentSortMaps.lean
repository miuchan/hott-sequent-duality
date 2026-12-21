import CubicalSignatureNativeDependentSorts
import CubicalSignatureNativeCellMappingKan
import CubicalSignatureNativeUniverseEnrichedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeDependentSorts

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseEnrichedRoofs renaming Cube → NativeCube
open SignatureNativePointedChoiceFilling (maps postcompose)
open SignatureNativeCellMappingKan (choiceProjectionKan)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
  (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B} {rank : Nat}

/-- A varying-index map cube keeps both whole maps and the literal projection equation. -/
structure Cube (X Y : Model B) (rank : Nat) where
  index : NativeCube X.index Y.index rank
  total : NativeCube X.total Y.total rank
  commutes : (NativeCube.constant X.projection).thenMap index =
    total.thenMap (NativeCube.constant Y.projection)

namespace Cube

theorem ext {first next : Cube X Y rank} (index : first.index = next.index) (total : first.total = next.total) :
    first = next := by
  cases first
  cases next
  cases index
  cases total
  rfl

theorem commutes_at (cube : Cube X Y rank) {d : Nat}
    (point : (SignatureAlgebraMapCubes.Parameters X.total.family.total rank).At d) :
    cube.index.value.apply (X.projection.value.apply point.1, point.2) =
      Y.projection.value.apply (cube.total.value.apply point) :=
  congrArg (fun map => map.value.apply point) cube.commutes

def restrict (cube : Cube X Y rank) {degree : Nat} (sub : CubeSub rank degree) : Cube X Y degree where
  index := cube.index.restrict sub
  total := cube.total.restrict sub
  commutes := FamilyMap.equal_of_value_eq fun point =>
    cube.commutes_at ((SignatureAlgebraMapCubes.time X.total.family.total sub).apply point)

abbrev presheaf (X Y : Model B) : Presheaf.{u+1} where
  At rank := Cube X Y rank
  restrict cube sub := Cube.restrict cube sub
  identity := by
    intro d cube
    exact ext (cube.index.restrict_id) (cube.total.restrict_id)
  compose := by
    intro d e f cube first next
    exact ext (cube.index.restrict_compose first next) (cube.total.restrict_compose first next)
  congruent := by
    intro d e cube first next same
    exact ext (first := cube.restrict first) (next := cube.restrict next)
      (cube.index.restrict_congruent same) (cube.total.restrict_congruent same)

def thenMap (first : Cube X Y rank) (next : Cube Y Z rank) : Cube X Z rank where
  index := first.index.thenMap next.index
  total := first.total.thenMap next.total
  commutes := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun parameter => next.index.value.apply (parameter, point.2)) (first.commutes_at point)).trans
      (next.commutes_at (first.total.value.apply point, point.2))

theorem thenMap_restrict (first : Cube X Y rank) (next : Cube Y Z rank) {degree : Nat} (sub : CubeSub rank degree) :
    (first.thenMap next).restrict sub = (first.restrict sub).thenMap (next.restrict sub) :=
  ext (NativeCube.thenMap_restrict _ _ sub) (NativeCube.thenMap_restrict _ _ sub)

def constant (arrow : Arrow X Y) (rank : Nat) : Cube X Y rank where
  index := NativeCube.constant arrow.index
  total := NativeCube.constant arrow.total
  commutes := FamilyMap.equal_of_value_eq fun point => arrow.commutes_at point.1

def atZero (cube : Cube X Y 0) : Arrow X Y where
  index := cube.index.atZero
  total := cube.total.atZero
  commutes := FamilyMap.equal_of_value_eq fun point => cube.commutes_at (point,
    (SignatureInferredResultRealization.pointParameter X.total.family.total).apply point)

theorem atZero_constant (arrow : Arrow X Y) : atZero (constant arrow 0) = arrow :=
  Arrow.ext (NativeCube.atZero_constant _) (NativeCube.atZero_constant _)

theorem constant_atZero (cube : Cube X Y 0) : constant cube.atZero 0 = cube :=
  ext (NativeCube.constant_atZero _) (NativeCube.constant_atZero _)

def lower : Map (presheaf X Y) (NativeCube.presheaf X.index Y.index) :=
  ⟨fun cube => cube.index, fun _ _ => rfl⟩

/-- The actual degreewise category of native family-map cubes. -/
def familyCategory (B : Context.{u}) (rank : Nat) : SortCategory where
  Obj := SignatureNativeUniverseRoofs.Model B
  Hom source target := NativeCube source target rank
  id model := NativeCube.identity model rank
  thenDo := NativeCube.thenMap
  id_then := NativeCube.identity_thenMap
  then_id := NativeCube.thenMap_identity
  assoc := NativeCube.thenMap_assoc

def rankedCategory (B : Context.{u}) (rank : Nat) : SortCategory where
  Obj := Model B
  Hom source target := Cube source target rank
  id model := constant (Arrow.id model) rank
  thenDo := Cube.thenMap
  id_then one := ext (NativeCube.identity_thenMap one.index) (NativeCube.identity_thenMap one.total)
  then_id one := ext (NativeCube.thenMap_identity one.index) (NativeCube.thenMap_identity one.total)
  assoc a b c := ext (NativeCube.thenMap_assoc a.index b.index c.index)
    (NativeCube.thenMap_assoc a.total b.total c.total)

def indexEvaluation (B : Context.{u}) (rank : Nat) : Functor (rankedCategory B rank) (familyCategory B rank) where
  obj value := value.index
  map value := value.index
  map_id _ := rfl
  map_comp _ _ := rfl

def totalEvaluation (B : Context.{u}) (rank : Nat) : Functor (rankedCategory B rank) (familyCategory B rank) where
  obj value := value.total
  map value := value.total
  map_id _ := rfl
  map_comp _ _ := rfl

def naturalProjection (B : Context.{u}) (rank : Nat) :
    Transformation (totalEvaluation B rank) (indexEvaluation B rank) where
  component value := NativeCube.constant value.projection
  natural cube := cube.commutes.symm

def restrictFunctor (B : Context.{u}) {first next : Nat} (sub : CubeSub first next) :
    Functor (rankedCategory B first) (rankedCategory B next) where
  obj value := value
  map cube := cube.restrict sub
  map_id value := ext (NativeCube.constant_restrict (Arrow.id value).index sub)
    (NativeCube.constant_restrict (Arrow.id value).total sub)
  map_comp one two := thenMap_restrict one two sub

theorem projection_restrict (model : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    ((naturalProjection B rank).component model).restrict sub = (naturalProjection B degree).component model :=
  NativeCube.constant_restrict model.projection sub

end Cube

/-- The actual result index of a lower cube is evaluated after the original projection. -/
def resultIndex (X Y : Model B) :
    Map (NativeCube.presheaf X.index Y.index) (maps X.total.family.total Y.index.family.total) where
  apply cube := ((NativeCube.constant X.projection).thenMap cube).value
  natural _ _ := rfl

abbrev literal (X Y : Model B) :=
  (postcompose X.total.family.total Y.projection.value).pullback (resultIndex X Y)

def pack : Map (Cube.presheaf X Y) (literal X Y) where
  apply cube := ⟨(cube.index, cube.total.value), (congrArg FamilyMap.value cube.commutes).symm⟩
  natural _ _ := rfl

private theorem unpack_at {n : Nat} (pair : (literal X Y).At n)
    (point : (SignatureAlgebraMapCubes.Parameters X.total.family.total n).At d) :
    Y.projection.value.apply (pair.val.2.apply point) =
      pair.val.1.value.apply (X.projection.value.apply point.1, point.2) :=
  congrArg (fun map => map.apply point) pair.property

def unpack : Map (literal X Y) (Cube.presheaf X Y) where
  apply pair :=
    ⟨pair.val.1, ⟨pair.val.2, fun point =>
      (Y.projection.over (pair.val.2.apply point)).symm.trans
        ((congrArg Y.index.family.projection.apply (unpack_at pair point)).trans
          ((pair.val.1.over (X.projection.value.apply point.1, point.2)).trans (X.projection.over point.1)))⟩,
      FamilyMap.equal_of_value_eq fun point => (unpack_at pair point).symm⟩
  natural _ _ := Cube.ext rfl (FamilyMap.equal_of_value_eq fun _ => rfl)

/-- The strict projection equation is the actual pullback over the computed result index. -/
def literalIso (X Y : Model B) : Iso (Cube.presheaf X Y) (literal X Y) where
  forward := pack
  backward := unpack
  backward_forward _ := Cube.ext rfl (FamilyMap.equal_of_value_eq fun _ => rfl)
  forward_backward _ := Subtype.ext rfl

/-- The lower evaluation is a fibration for varying indices, not only on a single fixed fibre. -/
def lowerKan (X Y : Model B) : Kan Cofibrations.original (Cube.lower (X := X) (Y := Y)) := by
  let iso := literalIso X Y
  have same : iso.over (Cube.lower (X := X) (Y := Y)) =
      (postcompose X.total.family.total Y.projection.value).pullbackProjection (resultIndex X Y) :=
    Map.equal_of_apply_eq fun _ => rfl
  exact iso.readKan (Cube.lower (X := X) (Y := Y))
    (same.symm ▸ choiceProjectionKan X.total.family.total Y.projection.value (resultIndex X Y) Y.kan)

section FixedBasePostcomposition

variable (P : SignatureNativeUniverseRoofs.Model B) (target : Model B)

def throughProjection : Map (NativeCube.presheaf P target.total) (NativeCube.presheaf P target.index) :=
  ⟨fun cube => cube.thenMap (NativeCube.constant target.projection), fun _ _ => rfl⟩

private def rawIndex : Map (NativeCube.presheaf P target.index) (maps P.family.total target.index.family.total) :=
  ⟨fun cube => cube.value, fun _ _ => rfl⟩

private abbrev rawLift := (postcompose P.family.total target.projection.value).pullback (rawIndex P target)

private def rawPack : Map (NativeCube.presheaf P target.total) (rawLift P target) :=
  ⟨fun cube => ⟨((throughProjection P target).apply cube, cube.value), rfl⟩, fun _ _ => rfl⟩

private def rawUnpack : Map (rawLift P target) (NativeCube.presheaf P target.total) where
  apply pair :=
    ⟨pair.val.2, fun point =>
      (target.projection.over (pair.val.2.apply point)).symm.trans
        ((congrArg target.index.family.projection.apply (congrArg (fun map => map.apply point) pair.property)).trans
          (pair.val.1.over point))⟩
  natural _ _ := FamilyMap.equal_of_value_eq fun _ => rfl

private def rawIso : Iso (NativeCube.presheaf P target.total) (rawLift P target) where
  forward := rawPack P target
  backward := rawUnpack P target
  backward_forward _ := FamilyMap.equal_of_value_eq fun _ => rfl
  forward_backward pair :=
    Subtype.ext (Prod.ext (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) pair.property) rfl)

/-- The actual native mapping presheaf retains the relative fibration over the projected maps. -/
def throughProjectionKan : Kan Cofibrations.original (throughProjection P target) := by
  let iso := rawIso P target
  have over : iso.over (throughProjection P target) =
      (postcompose P.family.total target.projection.value).pullbackProjection (rawIndex P target) :=
    Map.equal_of_apply_eq fun pair =>
      FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) pair.property
  exact iso.readKan (throughProjection P target)
    (over.symm ▸ choiceProjectionKan P.family.total target.projection.value (rawIndex P target) target.kan)

end FixedBasePostcomposition

end
end NatCubical.Glue.Sections.SignatureNativeDependentSorts
