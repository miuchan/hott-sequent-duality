import CubicalSignatureNativeDependentSorts
import CubicalSignatureNativeGuardedCellFilling

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u x y

noncomputable section

/-- An actual input telescope and a specified original face, natural on the prefix. -/
structure Arity (C : SortCategory.{x,y}) where
  space : C.Obj → Context.{u}
  change : ∀ {X Y}, C.Hom X Y → Map (space X) (space Y)
  change_id : ∀ X, change (C.id X) = Map.identityMap (space X)
  change_comp : ∀ {X Y Z} (one : C.Hom X Y) (next : C.Hom Y Z),
    change (C.thenDo one next) = (change one).thenMap (change next)
  face : ∀ X, CofibrantParameterFace Cofibrations.original (space X)
  face_change : ∀ {X Y} (arrow : C.Hom X Y) {d : Nat} (point : (space X).At d),
    (face Y).extent ((change arrow).apply point) = (face X).extent point

namespace Arity

variable {C : SortCategory.{x,y}} (arity : Arity.{u,x,y} C) {X Y Z : C.Obj}

def guardMap (arrow : C.Hom X Y) : Map (faceContext (arity.face X)) (faceContext (arity.face Y)) where
  apply point := ⟨(arity.change arrow).apply point.val, by
    change ((arity.face Y).extent ((arity.change arrow).apply point.val)).holds _
    rw [arity.face_change arrow point.val]
    exact point.property⟩
  natural point sub := Subtype.ext ((arity.change arrow).natural point.val sub)

theorem guardMap_inclusion (arrow : C.Hom X Y) :
    (arity.guardMap arrow).thenMap (inclusion (arity.face Y)) =
      (inclusion (arity.face X)).thenMap (arity.change arrow) := rfl

theorem guardMap_id (X : C.Obj) : arity.guardMap (C.id X) = Map.identityMap (faceContext (arity.face X)) :=
  Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun move => move.apply point.val) (arity.change_id X))

theorem guardMap_comp (one : C.Hom X Y) (next : C.Hom Y Z) :
    arity.guardMap (C.thenDo one next) = (arity.guardMap one).thenMap (arity.guardMap next) :=
  Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun move => move.apply point.val) (arity.change_comp one next))

end Arity

variable {B : Context.{u}} {C : SortCategory.{x,y}}

/-- The chosen dependent output sort, its computed result index, and the old boundary. -/
structure Rule (carrier : Functor C (SignatureNativeDependentSorts.category B)) where
  arity : Arity.{u,x,y} C
  index : ∀ X, Map (arity.space X) (carrier.obj X).index.family.total
  index_natural : ∀ {X Y} (arrow : C.Hom X Y),
    (index X).thenMap (carrier.map arrow).index.value = (arity.change arrow).thenMap (index Y)
  boundary : ∀ X, Map (faceContext (arity.face X)) (carrier.obj X).total.family.total
  boundary_over : ∀ X, (boundary X).thenMap (carrier.obj X).projection.value =
    (inclusion (arity.face X)).thenMap (index X)
  boundary_natural : ∀ {X Y} (arrow : C.Hom X Y),
    (boundary X).thenMap (carrier.map arrow).total.value = (arity.guardMap arrow).thenMap (boundary Y)

variable {carrier : Functor C (SignatureNativeDependentSorts.category B)} (rule : Rule carrier)

/-- The constructor is an actual value over its index and its specified face. -/
structure Model where
  old : C.Obj
  value : Map (rule.arity.space old) (carrier.obj old).total.family.total
  over : value.thenMap (carrier.obj old).projection.value = rule.index old
  onBoundary : (inclusion (rule.arity.face old)).thenMap value = rule.boundary old

variable {rule} {first next last : Model rule}

structure Arrow (first next : Model rule) where
  old : C.Hom first.old next.old
  preserves : first.value.thenMap (carrier.map old).total.value = (rule.arity.change old).thenMap next.value

namespace Arrow

theorem ext {a b : Arrow first next} (same : a.old = b.old) : a = b := by
  cases a
  cases b
  cases same
  rfl

theorem preserves_at (arrow : Arrow first next) {d : Nat} (point : (rule.arity.space first.old).At d) :
    (carrier.map arrow.old).total.value.apply (first.value.apply point) =
      next.value.apply ((rule.arity.change arrow.old).apply point) :=
  congrArg (fun move => move.apply point) arrow.preserves

def id (model : Model rule) : Arrow model model where
  old := C.id model.old
  preserves := by
    rw [carrier.map_id, rule.arity.change_id]
    exact Map.equal_of_apply_eq fun _ => rfl

def thenMap (one : Arrow first next) (two : Arrow next last) : Arrow first last where
  old := C.thenDo one.old two.old
  preserves := by
    rw [carrier.map_comp, rule.arity.change_comp]
    exact Map.equal_of_apply_eq fun point =>
      (congrArg (carrier.map two.old).total.value.apply (one.preserves_at point)).trans
        (two.preserves_at ((rule.arity.change one.old).apply point))

end Arrow

variable (rule)

def category : SortCategory where
  Obj := Model rule
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then move := Arrow.ext (C.id_then move.old)
  then_id move := Arrow.ext (C.then_id move.old)
  assoc one two three := Arrow.ext (C.assoc one.old two.old three.old)

def forget : Functor (category rule) C where
  obj model := model.old
  map arrow := arrow.old
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Marked (W : ∀ {a b : C.Obj}, C.Hom a b → Prop) {a b : Model rule} (move : Arrow a b) : Prop :=
  W move.old

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModels
