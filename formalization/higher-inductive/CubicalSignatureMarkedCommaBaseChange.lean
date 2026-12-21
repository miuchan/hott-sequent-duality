import CubicalSignatureMarkedComma
import CubicalSignatureMarkedRestrictionComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Transformation Inverse)

universe u v w x y z

noncomputable section

namespace Localization

/-- Functors out of the ordinary localization are determined by their
    restrictions to genuine arrows. -/
theorem descend_ext {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}
    (marks : ∀ {X Y}, C.Hom X Y → Prop) {F G : Functor (category marks) D}
    (same : (includeMaps marks).comp F = (includeMaps marks).comp G) : F = G := by
  let H := (includeMaps marks).comp G
  let inverses : ∀ {X Y} (f : C.Hom X Y), marks f → Inverse (H.map f) :=
    fun f weak => mapInverse G (inverts marks f weak)
  exact (descend_unique marks H inverses F same).trans (descend_unique marks H inverses G rfl).symm

end Localization

namespace MarkedComma

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} (observe : Functor D C)
  {first next last : C.Obj}

/-- Precompose the entire route, retaining the model and every model arrow. -/
def precompose (along : C.Hom first next) : Functor (category observe next) (category observe first) where
  obj X := ⟨X.model, C.thenDo along X.route⟩
  map f := ⟨f.val, (C.assoc _ _ _).trans (congrArg (C.thenDo along) f.property)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private theorem functor_eq_over_models {A : SortCategory} {F G : Functor A (category observe first)}
    (objects : ∀ X, F.obj X = G.obj X)
    (arrows : ∀ {X Y} (f : A.Hom X Y), HEq (F.map f).val (G.map f).val) : F = G := by
  have maps : ∀ {X Y} (f : A.Hom X Y), HEq (F.map f) (G.map f) := by
    intro X Y f
    suffices ∀ {a b a' b' : Object observe first}, a = a' → b = b' →
        ∀ (left : Arrow a b) (right : Arrow a' b'), HEq left.val right.val → HEq left right from
      this (objects X) (objects Y) (F.map f) (G.map f) (arrows f)
    intro a b a' b' source target left right agrees
    subst a'
    subst b'
    exact heq_of_eq (Subtype.ext (eq_of_heq agrees))
  have same := funext objects
  apply Functor.ext same
  cases F
  cases G
  cases same
  exact heq_of_eq (by funext X Y f; exact eq_of_heq (maps f))

theorem precompose_id : precompose observe (C.id first) = RoofNerves.Nerve.identity (category observe first) :=
  functor_eq_over_models observe (fun X => congrArg (Object.mk X.model) (C.id_then X.route)) (fun _ => HEq.rfl)

theorem precompose_comp (lower : C.Hom first next) (upper : C.Hom next last) :
    (precompose observe upper).comp (precompose observe lower) = precompose observe (C.thenDo lower upper) :=
  functor_eq_over_models observe (fun X => congrArg (Object.mk X.model) (C.assoc lower upper X.route).symm)
    (fun _ => HEq.rfl)

variable (marks : ∀ {X Y}, D.Hom X Y → Prop)

def localizedPrecompose (along : C.Hom first next) :
    Functor (localized observe next marks) (localized observe first marks) :=
  MarkedRestrictionComparison.restriction (fun {_ _} f => mark observe first marks f)
    (fun {_ _} f => mark observe next marks f) (precompose observe along) (fun _ weak => weak)

theorem localizedPrecompose_id : localizedPrecompose observe marks (C.id first) =
    RoofNerves.Nerve.identity (localized observe first marks) := by
  apply Localization.descend_ext (C := category observe first) (fun {_ _} f => mark observe first marks f)
  exact congrArg (fun F => F.comp (Localization.includeMaps (D := category observe first)
    (fun {_ _} f => mark observe first marks f)))
    (precompose_id observe (first := first))

theorem localizedPrecompose_comp (lower : C.Hom first next) (upper : C.Hom next last) :
    (localizedPrecompose observe marks upper).comp (localizedPrecompose observe marks lower) =
      localizedPrecompose observe marks (C.thenDo lower upper) := by
  apply Localization.descend_ext (C := category observe last) (fun {_ _} f => mark observe last marks f)
  exact congrArg (fun F => F.comp (Localization.includeMaps (D := category observe first)
    (fun {_ _} f => mark observe first marks f)))
    (precompose_comp observe lower upper)

variable {E : SortCategory.{y,z}} (forget : Functor E D)
  (largeMarks : ∀ {X Y}, E.Hom X Y → Prop)
  (restricts : ∀ {X Y} (f : E.Hom X Y), largeMarks f → marks (forget.map f))

def localizedRestrict (seed : C.Obj) :
    Functor (localized (forget.comp observe) seed largeMarks) (localized observe seed marks) :=
  MarkedRestrictionComparison.restriction (fun {_ _} f => mark observe seed marks f)
    (fun {_ _} f => mark (forget.comp observe) seed largeMarks f) (restrictAlong forget observe seed)
    (fun f weak => restricts f.val weak)

/-- The two restrictions preserve the same whole route, in either order. -/
theorem restrict_precompose (along : C.Hom first next) :
    (precompose (forget.comp observe) along).comp (restrictAlong forget observe first) =
      (restrictAlong forget observe next).comp (precompose observe along) :=
  Functor.ext rfl HEq.rfl

/-- The strict restriction square persists on all localized arrows. -/
theorem localized_restrict_precompose (along : C.Hom first next) :
    (localizedPrecompose (forget.comp observe) largeMarks along).comp
        (localizedRestrict observe marks forget largeMarks restricts first) =
      (localizedRestrict observe marks forget largeMarks restricts next).comp
        (localizedPrecompose observe marks along) := by
  apply Localization.descend_ext (C := category (forget.comp observe) next)
    (fun {_ _} f => mark (forget.comp observe) next largeMarks f)
  exact Functor.ext rfl HEq.rfl

/-- Reindex a localized comma comparison along a strict identity of its
    observation functors. -/
def transportObservation {A : SortCategory} {nextObserve : Functor D C} (same : observe = nextObserve)
    (seed : C.Obj) (comparison : LocalizedEquivalence.Data A (localized observe seed marks)) :
    LocalizedEquivalence.Data A (localized nextObserve seed marks) := by
  have categories := congrArg (fun view => localized view seed marks) same
  rw [← categories]
  exact comparison

/-- Replacing the composite observation by an equal one identifies the
    same localized restriction square. -/
theorem transported_restrict_precompose {largeObserve : Functor E C} (same : forget.comp observe = largeObserve)
    (firstComparison : LocalizedEquivalence.Data (localized observe first marks)
      (localized (forget.comp observe) first largeMarks))
    (nextComparison : LocalizedEquivalence.Data (localized observe next marks)
      (localized (forget.comp observe) next largeMarks))
    (firstReads : firstComparison.backward = localizedRestrict observe marks forget largeMarks restricts first)
    (nextReads : nextComparison.backward = localizedRestrict observe marks forget largeMarks restricts next)
    (along : C.Hom first next) :
    (localizedPrecompose largeObserve largeMarks along).comp
        (transportObservation (forget.comp observe) largeMarks same first firstComparison).backward =
      (transportObservation (forget.comp observe) largeMarks same next nextComparison).backward.comp
        (localizedPrecompose observe marks along) := by
  cases same
  change (localizedPrecompose (forget.comp observe) largeMarks along).comp firstComparison.backward =
    nextComparison.backward.comp (localizedPrecompose observe marks along)
  rw [firstReads, nextReads]
  exact localized_restrict_precompose observe marks forget largeMarks restricts along

end MarkedComma

namespace LocalizedEquivalence

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}

structure FunctorIso (F G : Functor C D) where
  natural : Transformation F G
  inverse : ∀ X, Inverse (natural.component X)

def FunctorIso.postcomp {E : SortCategory.{y,z}} {F G : Functor C D} (iso : FunctorIso F G)
    (view : Functor D E) : FunctorIso (F.comp view) (G.comp view) where
  natural := LocalizedEquivalence.postcomp iso.natural view
  inverse X := mapInverse view (iso.inverse X)

section

variable {A₀ A₁ D₀ D₁ : SortCategory} (first : Data A₀ D₀) (next : Data A₁ D₁)
  (changeSmall : Functor A₁ A₀) (changeLarge : Functor D₁ D₀)
  (square : changeLarge.comp first.backward = next.backward.comp changeSmall)

private def insertCounit : FunctorIso (next.forward.comp changeLarge)
    ((next.forward.comp (changeLarge.comp first.backward)).comp first.forward) where
  natural := precomp (next.forward.comp changeLarge) (reverse first.counit first.counitInverse)
  inverse X := ⟨first.counit.component (changeLarge.obj (next.forward.obj X)),
    (first.counitInverse _).inv_forward, (first.counitInverse _).forward_inv⟩

private def removeUnit : FunctorIso ((next.forward.comp (changeLarge.comp first.backward)).comp first.forward)
    (changeSmall.comp first.forward) := by
  rw [square]
  let unitInv : FunctorIso (next.forward.comp next.backward) (RoofNerves.Nerve.identity A₁) :=
    ⟨reverse next.unit next.unitInverse,
      fun X => ⟨next.unit.component X, (next.unitInverse X).inv_forward, (next.unitInverse X).forward_inv⟩⟩
  exact unitInv.postcomp (changeSmall.comp first.forward)

/-- A commuting square of restriction functors gives a natural
    isomorphism of their chosen inverse extensions. -/
def extensionComparison : FunctorIso (next.forward.comp changeLarge) (changeSmall.comp first.forward) where
  natural := compose (insertCounit first next changeLarge).natural (removeUnit first next changeSmall changeLarge square).natural
  inverse X := composeInverse ((insertCounit first next changeLarge).inverse X)
    ((removeUnit first next changeSmall changeLarge square).inverse X)

end
end LocalizedEquivalence

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
