import SyntacticCwFTelescopePullbacks

namespace SyntacticCwF

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)

universe u v w t x y

/-- A chosen whole-context path object and its exact reflexivity equations. -/
structure ContextPath (D : SortCategory.{u,v}) (Y : D.Obj) where
  total : D.Obj
  source : D.Hom total Y
  target : D.Hom total Y
  refl : D.Hom Y total
  refl_source : D.thenDo refl source = D.id Y
  refl_target : D.thenDo refl target = D.id Y

namespace ContextPath

variable {D : SortCategory.{u,v}} {X Y : D.Obj} (P : ContextPath D Y)

/-- A homotopy is a whole path tuple with both substitutions as its
    judgmentally fixed endpoints. -/
def Rel (f g : D.Hom X Y) : Prop :=
  ∃ p : D.Hom X P.total, D.thenDo p P.source = f ∧ D.thenDo p P.target = g

theorem reflexive (f : D.Hom X Y) : P.Rel f f :=
  ⟨D.thenDo f P.refl,
    (D.assoc _ _ _).trans ((congrArg (D.thenDo f) P.refl_source).trans (D.then_id f)),
    (D.assoc _ _ _).trans ((congrArg (D.thenDo f) P.refl_target).trans (D.then_id f))⟩

theorem precompose {Z : D.Obj} (u : D.Hom Z X) {f g : D.Hom X Y} (same : P.Rel f g) :
    P.Rel (D.thenDo u f) (D.thenDo u g) := by
  obtain ⟨p, first, next⟩ := same
  exact ⟨D.thenDo u p,
    (D.assoc _ _ _).trans (congrArg (D.thenDo u) first),
    (D.assoc _ _ _).trans (congrArg (D.thenDo u) next)⟩

end ContextPath

/-- These are precisely the ordinary whole-context constructions made
    by parameterized identity elimination. Their categorical
    consequences use no choice of coherent higher composition. -/
structure PathObjects (D : SortCategory.{u,v}) where
  path : ∀ Y : D.Obj, ContextPath D Y
  reverse : ∀ {X Y} {f g : D.Hom X Y}, (path Y).Rel f g → (path Y).Rel g f
  concatenate : ∀ {X Y} {f g h : D.Hom X Y}, (path Y).Rel f g → (path Y).Rel g h → (path Y).Rel f h
  apply : ∀ {X Y Z} {f g : D.Hom X Y} (k : D.Hom Y Z),
    (path Y).Rel f g → (path Z).Rel (D.thenDo f k) (D.thenDo g k)
  retract : ∀ Y, (path (path Y).total).Rel (D.thenDo (path Y).source (path Y).refl) (D.id (path Y).total)

namespace PathObjects

variable {D : SortCategory.{u,v}} (paths : PathObjects D)

abbrev Homotopy {X Y : D.Obj} (f g : D.Hom X Y) := (paths.path Y).Rel f g

def setoid (X Y : D.Obj) : Setoid (D.Hom X Y) where
  r := paths.Homotopy
  iseqv := {
    refl := (paths.path Y).reflexive
    symm := paths.reverse
    trans := paths.concatenate }

theorem compose_homotopy {X Y Z : D.Obj} {f f' : D.Hom X Y} {g g' : D.Hom Y Z}
    (first : paths.Homotopy f f') (next : paths.Homotopy g g') : paths.Homotopy (D.thenDo f g) (D.thenDo f' g') :=
  paths.concatenate (paths.apply g first) ((paths.path Z).precompose f' next)

/-- The homotopy equivalences have one inverse witnessing both laws. -/
def Weak {X Y : D.Obj} (f : D.Hom X Y) : Prop :=
  ∃ inv : D.Hom Y X, paths.Homotopy (D.thenDo f inv) (D.id X) ∧ paths.Homotopy (D.thenDo inv f) (D.id Y)

theorem refl_weak (Y : D.Obj) : paths.Weak (paths.path Y).refl := by
  let P := paths.path Y
  exact ⟨P.source, P.refl_source ▸ (paths.path Y).reflexive (D.id Y), paths.retract Y⟩

theorem weak_of_iso {X Y : D.Obj} {f : D.Hom X Y} (iso : Inverse f) :
    paths.Weak f :=
  ⟨iso.inv, iso.forward_inv ▸ (paths.path X).reflexive (D.id X),
    iso.inv_forward ▸ (paths.path Y).reflexive (D.id Y)⟩

abbrev Hom (X Y : D.Obj) := Quotient (paths.setoid X Y)

def classOf {X Y : D.Obj} (f : D.Hom X Y) : paths.Hom X Y := Quotient.mk _ f

theorem class_eq_iff {X Y : D.Obj} {f g : D.Hom X Y} :
    paths.classOf f = paths.classOf g ↔ paths.Homotopy f g :=
  ⟨Quotient.exact, fun same => Quotient.sound (s := paths.setoid X Y) same⟩

def comp {X Y Z : D.Obj} (f : paths.Hom X Y) (g : paths.Hom Y Z) : paths.Hom X Z :=
  Quotient.liftOn f (fun first =>
    Quotient.liftOn g (fun next => paths.classOf (D.thenDo first next)) (fun _ _ same =>
      paths.class_eq_iff.mpr (paths.compose_homotopy ((paths.path Y).reflexive first) same))) (fun _ _ same =>
    Quotient.inductionOn g fun next =>
      paths.class_eq_iff.mpr (paths.compose_homotopy same ((paths.path Z).reflexive next)))

def quotient : SortCategory.{u,v} where
  Obj := D.Obj
  Hom := paths.Hom
  id X := paths.classOf (D.id X)
  thenDo := paths.comp
  id_then arrow := Quotient.inductionOn arrow fun f => congrArg paths.classOf (D.id_then f)
  then_id arrow := Quotient.inductionOn arrow fun f => congrArg paths.classOf (D.then_id f)
  assoc first next last := Quotient.inductionOn first fun f => Quotient.inductionOn next fun g =>
    Quotient.inductionOn last fun h => congrArg paths.classOf (D.assoc f g h)

def include_ : Functor D paths.quotient where
  obj := id
  map := paths.classOf
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Saturation holds in the literal homotopy quotient by exact readback
    of an inverse representative. -/
theorem weak_iff_iso {X Y : D.Obj} (f : D.Hom X Y) :
    paths.Weak f ↔ Nonempty (Inverse (E := paths.quotient) (paths.classOf f)) := by
  constructor
  · rintro ⟨g, first, next⟩
    exact ⟨⟨paths.classOf g, paths.class_eq_iff.mpr first, paths.class_eq_iff.mpr next⟩⟩
  · rintro ⟨inverse⟩
    let chosen := inverse.inv
    have lift : ∀ g : paths.Hom Y X,
        paths.comp (paths.classOf f) g = paths.classOf (D.id X) →
        paths.comp g (paths.classOf f) = paths.classOf (D.id Y) → paths.Weak f := by
      intro g
      induction g using Quotient.inductionOn with
      | _ candidate =>
        intro forward backward
        exact ⟨candidate, paths.class_eq_iff.mp forward, paths.class_eq_iff.mp backward⟩
    exact lift chosen inverse.forward_inv inverse.inv_forward

variable {E : SortCategory.{x,y}} (F : Functor D E)

/-- A functor inverting just reflexivity substitutions already identifies
    every chosen whole-context homotopy. -/
theorem identifies (invertsRefl : ∀ Y, Nonempty (Inverse (F.map (paths.path Y).refl)))
    {X Y : D.Obj} {f g : D.Hom X Y} (same : paths.Homotopy f g) : F.map f = F.map g := by
  obtain ⟨inverse⟩ := invertsRefl Y
  let P := paths.path Y
  have endpoints : F.map P.source = F.map P.target := by
    apply Inverse.cancel_left inverse
    exact ((F.map_comp P.refl P.source).symm.trans (congrArg F.map P.refl_source)).trans
      (((F.map_comp P.refl P.target).symm.trans (congrArg F.map P.refl_target)).symm)
  obtain ⟨p, first, next⟩ := same
  exact (congrArg F.map first).symm.trans ((F.map_comp _ _).trans
    ((congrArg (E.thenDo (F.map p)) endpoints).trans
      ((F.map_comp _ _).symm.trans (congrArg F.map next))))

def descend (invertsRefl : ∀ Y, Nonempty (Inverse (F.map (paths.path Y).refl))) :
    Functor paths.quotient E where
  obj := F.obj
  map arrow := Quotient.liftOn arrow F.map (fun _ _ => paths.identifies F invertsRefl)
  map_id X := F.map_id X
  map_comp first next := Quotient.inductionOn first fun f => Quotient.inductionOn next fun g => F.map_comp f g

theorem descend_agrees (invertsRefl : ∀ Y, Nonempty (Inverse (F.map (paths.path Y).refl))) :
    paths.include_.comp (paths.descend F invertsRefl) = F :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

theorem descend_unique (invertsRefl : ∀ Y, Nonempty (Inverse (F.map (paths.path Y).refl)))
    (other : Functor paths.quotient E) (agrees : paths.include_.comp other = F) :
    other = paths.descend F invertsRefl := by
  subst F
  apply Functor.ext_pointwise (first := other) (next := paths.descend (paths.include_.comp other) invertsRefl) (fun _ => rfl)
  intro X Y arrow
  induction arrow using Quotient.inductionOn with
  | _ original => rfl

/-- The ordinary universal property for all homotopy equivalences
    follows by inverting reflexivity. -/
theorem localization (inverts : ∀ {X Y : D.Obj} (f : D.Hom X Y), paths.Weak f → Nonempty (Inverse (F.map f))) :
    ∃ descended : Functor paths.quotient E, paths.include_.comp descended = F ∧
      ∀ other : Functor paths.quotient E, paths.include_.comp other = F → other = descended := by
  let chosen := fun Y => inverts (paths.path Y).refl (paths.refl_weak Y)
  exact ⟨paths.descend F chosen, paths.descend_agrees F chosen, paths.descend_unique F chosen⟩

end PathObjects
end SyntacticCwF
