import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedComma

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Transformation Inverse)

universe u v w x y z

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} (forget : Functor D C) (seed : C.Obj)

/-- The strict comma under a specified object retains the whole route
    into the restricted model as part of its data. -/
structure Object where
  model : D.Obj
  route : C.Hom seed (forget.obj model)

variable {forget seed}

abbrev Arrow (X Y : Object forget seed) := {move : D.Hom X.model Y.model //
  C.thenDo X.route (forget.map move) = Y.route}

variable (forget seed)

def category : SortCategory where
  Obj := Object forget seed
  Hom := Arrow
  id X := ⟨D.id X.model, (congrArg (C.thenDo X.route) (forget.map_id _)).trans (C.then_id _)⟩
  thenDo {X _ _} f g := ⟨D.thenDo f.val g.val, (congrArg (C.thenDo X.route) (forget.map_comp _ _)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (fun map => C.thenDo map (forget.map g.val)) f.property).trans g.property))⟩
  id_then f := Subtype.ext (D.id_then f.val)
  then_id f := Subtype.ext (D.then_id f.val)
  assoc f g h := Subtype.ext (D.assoc f.val g.val h.val)

abbrev mark (marks : ∀ {X Y}, D.Hom X Y → Prop) {X Y : Object forget seed} (f : Arrow X Y) := marks f.val

def restrictAlong {Base : SortCategory.{y,z}} (observe : Functor C Base) (initial : Base.Obj) :
    Functor (category (forget.comp observe) initial) (category observe initial) where
  obj X := ⟨forget.obj X.model, X.route⟩
  map f := ⟨forget.map f.val, f.property⟩
  map_id _ := Subtype.ext (forget.map_id _)
  map_comp _ _ := Subtype.ext (forget.map_comp _ _)

abbrev localized (marks : ∀ {X Y}, D.Hom X Y → Prop) :=
  Localization.category (D := category forget seed) (fun {_ _} f => mark forget seed marks f)

section Replace

variable {E : SortCategory.{y,z}} {observe : Functor E C} (forward : Functor D E)
  (compare : Transformation forget (forward.comp observe))

/-- A functor over the base up to a strict natural transformation
    carries the prescribed route by postcomposition with that map. -/
def replace : Functor (category forget seed) (category observe seed) where
  obj X := ⟨forward.obj X.model, C.thenDo X.route (compare.component X.model)⟩
  map {X Y} f := ⟨forward.map f.val, (C.assoc _ _ _).trans
    ((congrArg (C.thenDo X.route) (compare.natural f.val).symm).trans
      ((C.assoc _ _ _).symm.trans (congrArg (fun map => C.thenDo map (compare.component Y.model)) f.property)))⟩
  map_id _ := Subtype.ext (forward.map_id _)
  map_comp _ _ := Subtype.ext (forward.map_comp _ _)

end Replace

section Invert

variable (marks : ∀ {X Y}, D.Hom X Y → Prop) {X Y : Object forget seed} (f : Arrow X Y)
  (factor : Localization.MarkedFactor marks f.val)

/-- The actual path factor retains the original route by taking its
    graph. Both marked legs preserve that route, so inversion already
    holds in the strict comma. -/
def liftFactor : Localization.MarkedFactor (C := category forget seed) (fun {_ _} move => mark forget seed marks move) f := by
  let slot : Object forget seed := ⟨factor.apex, C.thenDo X.route (forget.map factor.graph)⟩
  have routeGraph : C.thenDo X.route (forget.map factor.graph) = slot.route := rfl
  have routeLeft : C.thenDo slot.route (forget.map factor.left) = X.route :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo X.route) ((forget.map_comp _ _).symm.trans
      ((congrArg forget.map factor.graph_left).trans (forget.map_id _)))).trans (C.then_id _))
  have routeRight : C.thenDo slot.route (forget.map factor.right) = Y.route :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo X.route) ((forget.map_comp _ _).symm.trans
      (congrArg forget.map factor.graph_right))).trans f.property)
  exact ⟨slot, ⟨factor.graph, routeGraph⟩, ⟨factor.left, routeLeft⟩, ⟨factor.right, routeRight⟩,
    Subtype.ext factor.graph_left, Subtype.ext factor.graph_right, factor.left_marked, factor.right_marked⟩

end Invert

section Lift

variable {A : SortCategory.{y,z}} {X Y X' Y' : A.Obj}

def castArrow (source : X = X') (target : Y = Y') (f : A.Hom X Y) : A.Hom X' Y' := by
  cases source
  cases target
  exact f

theorem castArrow_refl (f : A.Hom X Y) : castArrow (Eq.refl X) (Eq.refl Y) f = f := rfl

variable {forget seed}

/-- A larger marked arrow lying over a specified smaller arrow, with
    exact object and arrow equalities after restriction. -/
structure MarkLift (marks : ∀ {X Y}, D.Hom X Y → Prop) {X Y : C.Obj} (f : C.Hom X Y) where
  source : D.Obj
  target : D.Obj
  move : D.Hom source target
  source_eq : forget.obj source = X
  target_eq : forget.obj target = Y
  reads : castArrow source_eq target_eq (forget.map move) = f
  marked : marks move

variable (forget seed)

def liftMarkAlong {Base : SortCategory.{y,z}} (observe : Functor C Base) (initial : Base.Obj)
    (marks : ∀ {X Y}, D.Hom X Y → Prop) {X Y : Object observe initial} (f : Arrow X Y)
    (lift : MarkLift (forget := forget) marks f.val) :
    MarkLift (forget := restrictAlong forget observe initial)
      (fun {_ _} move => mark (forget.comp observe) initial marks move) f := by
  rcases X with ⟨X, fromSeed⟩
  rcases Y with ⟨Y, toSeed⟩
  rcases lift with ⟨source, target, move, source_eq, target_eq, reads, marked⟩
  change forget.obj source = X at source_eq
  change forget.obj target = Y at target_eq
  subst X
  subst Y
  have whole : forget.map move = f.val := reads
  let first : Object (forget.comp observe) initial := ⟨source, fromSeed⟩
  let next : Object (forget.comp observe) initial := ⟨target, toSeed⟩
  let lifted : Arrow first next := ⟨move,
    (congrArg (Base.thenDo fromSeed) (congrArg observe.map whole)).trans f.property⟩
  exact ⟨first, next, lifted, rfl, rfl, Subtype.ext whole, marked⟩

def MarkLift.inverts {E : SortCategory.{y,z}} {U : Functor D C} (G : Functor C E)
    {marks : ∀ {X Y}, D.Hom X Y → Prop} {X Y : C.Obj} {f : C.Hom X Y} (lift : MarkLift (forget := U) marks f)
    (inverted : ∀ {X Y} (map : D.Hom X Y), marks map → Inverse (G.map (U.map map))) : Inverse (G.map f) := by
  rcases lift with ⟨source, target, move, a, b, reads, marked⟩
  subst X
  subst Y
  exact (congrArg G.map reads) ▸ inverted move marked

end Lift
end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedComma
