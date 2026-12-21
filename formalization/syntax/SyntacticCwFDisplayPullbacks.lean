import CubicalSignatureOperationalHypercovers

namespace SyntacticCwF

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

universe u v w t

/-- The substitution and comprehension fragment of a split category with families.
    Types and terms can be syntactic classes, with their judgmental equalities. -/
structure Comprehension where
  contexts : SortCategory.{u,v}
  Ty : contexts.Obj → Type w
  Tm : {Γ : contexts.Obj} → Ty Γ → Type t
  pullTy : {Γ Δ : contexts.Obj} → Ty Γ → contexts.Hom Δ Γ → Ty Δ
  pullTm : {Γ Δ : contexts.Obj} → {A : Ty Γ} →
    (f : contexts.Hom Δ Γ) → Tm A → Tm (pullTy A f)
  pullTy_identity : ∀ {Γ : contexts.Obj} (A : Ty Γ), pullTy A (contexts.id Γ) = A
  pullTy_comp : ∀ {Γ Δ X : contexts.Obj} (A : Ty Γ) (f : contexts.Hom Δ Γ) (g : contexts.Hom X Δ),
    pullTy (pullTy A f) g = pullTy A (contexts.thenDo g f)
  extend : {Γ : contexts.Obj} → Ty Γ → contexts.Obj
  project : {Γ : contexts.Obj} → (A : Ty Γ) → contexts.Hom (extend A) Γ
  member : {Γ Δ : contexts.Obj} → (A : Ty Γ) → (f : contexts.Hom Δ (extend A)) →
    Tm (pullTy A (contexts.thenDo f (project A)))
  pair : {Γ Δ : contexts.Obj} → (A : Ty Γ) → (f : contexts.Hom Δ Γ) →
    Tm (pullTy A f) → contexts.Hom Δ (extend A)
  pair_project : ∀ {Γ Δ : contexts.Obj} (A : Ty Γ) (f : contexts.Hom Δ Γ) (a : Tm (pullTy A f)),
    contexts.thenDo (pair A f a) (project A) = f
  pair_member : ∀ {Γ Δ : contexts.Obj} (A : Ty Γ) (f : contexts.Hom Δ Γ) (a : Tm (pullTy A f)),
    HEq (member A (pair A f a)) a
  member_pair : ∀ {Γ Δ : contexts.Obj} (A : Ty Γ) (f : contexts.Hom Δ (extend A)),
    pair A (contexts.thenDo f (project A)) (member A f) = f
  member_pull : ∀ {Γ Δ X : contexts.Obj} (A : Ty Γ) (f : contexts.Hom Δ (extend A)) (g : contexts.Hom X Δ),
    HEq (member A (contexts.thenDo g f)) (pullTm g (member A f))

namespace Comprehension

variable (C : Comprehension.{u,v,w,t})

private theorem cast_heq {A B : Type t} (same : A = B) (a : A) : HEq (cast same a) a := by
  cases same
  rfl

theorem pullTm_congr {Γ Δ : C.contexts.Obj} (f : C.contexts.Hom Δ Γ) {A B : C.Ty Γ}
    (same : A = B) {a : C.Tm A} {b : C.Tm B} (contents : HEq a b) : HEq (C.pullTm f a) (C.pullTm f b) := by
  cases same
  exact congrArg (C.pullTm f) (eq_of_heq contents) |> heq_of_eq

theorem member_congr {Γ X : C.contexts.Obj} (A : C.Ty Γ) {first next : C.contexts.Hom X (C.extend A)}
    (same : first = next) : HEq (C.member A first) (C.member A next) := by
  cases same
  rfl

private theorem pair_congr {Γ X : C.contexts.Obj} (A : C.Ty Γ) {f g : C.contexts.Hom X Γ}
    (base : f = g) {a : C.Tm (C.pullTy A f)} {b : C.Tm (C.pullTy A g)} (value : HEq a b) :
    C.pair A f a = C.pair A g b := by
  cases base
  exact congrArg (C.pair A f) (eq_of_heq value)

/-- The projection and the generic member detect equality of substitutions. -/
theorem extension_ext {Γ X : C.contexts.Obj} (A : C.Ty Γ) {f g : C.contexts.Hom X (C.extend A)}
    (base : C.contexts.thenDo f (C.project A) = C.contexts.thenDo g (C.project A))
    (value : HEq (C.member A f) (C.member A g)) : f = g :=
  (C.member_pair A f).symm.trans ((C.pair_congr A base value).trans (C.member_pair A g))

section BaseChange

variable {Γ Δ : C.contexts.Obj} (A : C.Ty Γ) (f : C.contexts.Hom Δ Γ)

private abbrev pulled := C.pullTy A f

private theorem generic_type :
    C.pullTy (C.pulled A f) (C.contexts.thenDo (C.contexts.id _) (C.project (C.pulled A f))) =
      C.pullTy A (C.contexts.thenDo (C.project (C.pulled A f)) f) := by
  rw [C.contexts.id_then, C.pullTy_comp]

private def lifted_member : C.Tm (C.pullTy A (C.contexts.thenDo (C.project (C.pulled A f)) f)) :=
  cast (congrArg (fun T => C.Tm T) (C.generic_type A f)) (C.member (C.pulled A f) (C.contexts.id _))

/-- Extend a substitution with one reindexed variable. -/
def lift (A : C.Ty Γ) (f : C.contexts.Hom Δ Γ) : C.contexts.Hom (C.extend (C.pullTy A f)) (C.extend A) :=
  C.pair A (C.contexts.thenDo (C.project (C.pulled A f)) f) (C.lifted_member A f)

theorem lift_project :
    C.contexts.thenDo (C.lift A f) (C.project A) = C.contexts.thenDo (C.project (C.pulled A f)) f :=
  C.pair_project A _ _

/-- The lifted substitution copies the original reindexed member. -/
theorem lift_member {X : C.contexts.Obj} (g : C.contexts.Hom X (C.extend (C.pulled A f))) :
    HEq (C.member A (C.contexts.thenDo g (C.lift A f))) (C.member (C.pulled A f) g) := by
  have same := (C.pair_member A _ (C.lifted_member A f)).trans (cast_heq _ _)
  have types := congrArg (C.pullTy A) (C.lift_project A f) |>.trans (C.generic_type A f).symm
  exact (C.member_pull A (C.lift A f) g).trans
    ((C.pullTm_congr g types same).trans
      ((C.member_pull (C.pulled A f) (C.contexts.id _) g).symm.trans
        (C.member_congr (C.pulled A f) (C.contexts.then_id g))))

variable {X : C.contexts.Obj} (left : C.contexts.Hom X Δ) (right : C.contexts.Hom X (C.extend A))
  (commutes : C.contexts.thenDo left f = C.contexts.thenDo right (C.project A))

include commutes in

private theorem corner_type :
    C.pullTy A (C.contexts.thenDo right (C.project A)) = C.pullTy (C.pulled A f) left :=
  (congrArg (C.pullTy A) commutes.symm).trans (C.pullTy_comp A f left).symm

private def corner_member : C.Tm (C.pullTy (C.pulled A f) left) :=
  cast (congrArg (fun T => C.Tm T) (C.corner_type A f left right commutes)) (C.member A right)

private def corner : C.contexts.Hom X (C.extend (C.pulled A f)) :=
  C.pair (C.pulled A f) left (C.corner_member A f left right commutes)

private theorem corner_left :
    C.contexts.thenDo (C.corner A f left right commutes) (C.project (C.pulled A f)) = left :=
  C.pair_project _ _ _

private theorem corner_right :
    C.contexts.thenDo (C.corner A f left right commutes) (C.lift A f) = right := by
  let g := C.corner A f left right commutes
  apply C.extension_ext A
  · exact (C.contexts.assoc g (C.lift A f) _).trans
      ((congrArg (C.contexts.thenDo g) (C.lift_project A f)).trans
        ((C.contexts.assoc g (C.project (C.pulled A f)) f).symm.trans
          ((congrArg (fun p => C.contexts.thenDo p f) (C.corner_left A f left right commutes)).trans commutes)))
  · exact (C.lift_member A f g).trans
      ((C.pair_member (C.pulled A f) left (C.corner_member A f left right commutes)).trans (cast_heq _ _))

/-- Pullback of a single dependent projection is the literal context
    extension by the substituted type, with the lifted substitution as its other leg. -/
def projectionPullback : Pullback (D := C.contexts) f (C.project A) where
  apex := C.extend (C.pulled A f)
  left := C.project (C.pulled A f)
  right := C.lift A f
  square := (C.lift_project A f).symm
  lift := C.corner A f
  lift_left := C.corner_left A f
  lift_right := C.corner_right A f
  unique left right commutes g first next := C.extension_ext (C.pulled A f)
    (first.trans (C.corner_left A f left right commutes).symm)
    ((C.lift_member A f g).symm.trans
      ((C.member_congr A (next.trans (C.corner_right A f left right commutes).symm)).trans
        (C.lift_member A f (C.corner A f left right commutes))))

end BaseChange
end Comprehension
end SyntacticCwF
