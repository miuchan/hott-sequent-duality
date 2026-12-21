import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureRankedArrowCalculus

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v

/-- A chosen cotensor by a fixed cube carries constant naming and
    evaluation on the diagonal of two copies of that cube. -/
structure Cotensor (C : SortCategory.{u,v}) where
  power : Functor C C
  constant : ∀ X, C.Hom X (power.obj X)
  diagonal : ∀ X, C.Hom (power.obj (power.obj X)) (power.obj X)
  constant_natural : ∀ {X Y} (f : C.Hom X Y),
    C.thenDo f (constant Y) = C.thenDo (constant X) (power.map f)
  diagonal_natural : ∀ {X Y} (f : C.Hom X Y),
    C.thenDo (diagonal X) (power.map f) = C.thenDo (power.map (power.map f)) (diagonal Y)
  outer_unit : ∀ X, C.thenDo (constant (power.obj X)) (diagonal X) = C.id (power.obj X)
  inner_unit : ∀ X, C.thenDo (power.map (constant X)) (diagonal X) = C.id (power.obj X)
  diagonal_assoc : ∀ X, C.thenDo (power.map (diagonal X)) (diagonal X) = C.thenDo (diagonal (power.obj X)) (diagonal X)

namespace Cotensor

variable {C : SortCategory.{u,v}} (T : Cotensor C) {X Y Z W : C.Obj}

abbrev Cube (X Y : C.Obj) := C.Hom X (T.power.obj Y)

def extend (arrow : T.Cube X Y) : C.Hom (T.power.obj X) (T.power.obj Y) :=
  C.thenDo (T.power.map arrow) (T.diagonal Y)

def constantCube (arrow : C.Hom X Y) : T.Cube X Y := C.thenDo arrow (T.constant Y)

def thenCube (first : T.Cube X Y) (next : T.Cube Y Z) : T.Cube X Z := C.thenDo first (extend T next)

theorem extend_ident (X : C.Obj) : extend T (T.constant X) = C.id (T.power.obj X) := T.inner_unit X

theorem unit_extend (arrow : T.Cube X Y) : C.thenDo (T.constant X) (extend T arrow) = arrow :=
  (C.assoc _ _ _).symm.trans
    ((congrArg (fun map => C.thenDo map (T.diagonal Y)) (T.constant_natural arrow).symm).trans
      ((C.assoc _ _ _).trans ((congrArg (C.thenDo arrow) (T.outer_unit Y)).trans (C.then_id arrow))))

theorem extend_post (arrow : T.Cube X Y) (after : C.Hom Y Z) :
    C.thenDo (extend T arrow) (T.power.map after) = extend T (C.thenDo arrow (T.power.map after)) := by
  unfold extend
  rw [T.power.map_comp, C.assoc, T.diagonal_natural, C.assoc]

theorem extend_comp (first : T.Cube X Y) (next : T.Cube Y Z) :
    extend T (thenCube T first next) = C.thenDo (extend T first) (extend T next) := by
  unfold thenCube extend
  rw [T.power.map_comp, T.power.map_comp]
  simp only [C.assoc]
  rw [T.diagonal_assoc,
    ← C.assoc (T.power.map (T.power.map next)), ← T.diagonal_natural,
    C.assoc (T.diagonal Y)]

theorem unit_then (arrow : T.Cube X Y) : thenCube T (T.constant X) arrow = arrow := unit_extend T arrow

theorem then_unit (arrow : T.Cube X Y) : thenCube T arrow (T.constant Y) = arrow :=
  (congrArg (C.thenDo arrow) (extend_ident T Y)).trans (C.then_id arrow)

theorem then_assoc (first : T.Cube X Y) (next : T.Cube Y Z) (after : T.Cube Z W) :
    thenCube T (thenCube T first next) after = thenCube T first (thenCube T next after) :=
  (C.assoc _ _ _).trans (congrArg (C.thenDo first) (extend_comp T next after).symm)

theorem constant_then (first : C.Hom X Y) (next : T.Cube Y Z) :
    thenCube T (constantCube T first) next = C.thenDo first next :=
  (C.assoc _ _ _).trans (congrArg (C.thenDo first) (unit_extend T next))

theorem extend_constant (arrow : C.Hom X Y) : extend T (constantCube T arrow) = T.power.map arrow := by
  unfold extend constantCube
  rw [T.power.map_comp, C.assoc, T.inner_unit, C.then_id]

theorem then_constant (first : T.Cube X Y) (next : C.Hom Y Z) :
    thenCube T first (constantCube T next) = C.thenDo first (T.power.map next) :=
  congrArg (C.thenDo first) (extend_constant T next)

theorem then_post (first : T.Cube X Y) (next : T.Cube Y Z) (after : C.Hom Z W) :
    C.thenDo (thenCube T first next) (T.power.map after) = thenCube T first (C.thenDo next (T.power.map after)) :=
  (C.assoc _ _ _).trans (congrArg (C.thenDo first) (extend_post T next after))

def category : SortCategory.{u,v} where
  Obj := C.Obj
  Hom := T.Cube
  id := T.constant
  thenDo := thenCube T
  id_then := unit_then T
  then_id := then_unit T
  assoc := then_assoc T

end Cotensor

end NatCubical.Glue.Sections.SignatureRankedArrowCalculus
