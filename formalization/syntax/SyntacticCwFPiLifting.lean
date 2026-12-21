import SyntacticCwFDisplayPullbacks

namespace SyntacticCwF

universe u v w t

/-- The formation, abstraction, generic application and substitution rules
    for dependent products in a split category with families. -/
structure DependentProducts (C : Comprehension.{u,v,w,t}) where
  form : ∀ {Γ : C.contexts.Obj} (A : C.Ty Γ), C.Ty (C.extend A) → C.Ty Γ
  abstract : ∀ {Γ : C.contexts.Obj} (A : C.Ty Γ) (B : C.Ty (C.extend A)),
    C.Tm B → C.Tm (form A B)
  apply : ∀ {Γ : C.contexts.Obj} (A : C.Ty Γ) (B : C.Ty (C.extend A)),
    C.Tm (form A B) → C.Tm B
  beta : ∀ {Γ : C.contexts.Obj} (A : C.Ty Γ) (B : C.Ty (C.extend A)) (term : C.Tm B),
    apply A B (abstract A B term) = term
  pull_form : ∀ {Γ Δ : C.contexts.Obj} (A : C.Ty Γ) (B : C.Ty (C.extend A)) (f : C.contexts.Hom Δ Γ),
    C.pullTy (form A B) f = form (C.pullTy A f) (C.pullTy B (C.lift A f))
  pull_apply : ∀ {Γ Δ : C.contexts.Obj} (A : C.Ty Γ) (B : C.Ty (C.extend A)) (f : C.contexts.Hom Δ Γ)
      (term : C.Tm (form A B)),
    C.pullTm (C.lift A f) (apply A B term) =
      apply (C.pullTy A f) (C.pullTy B (C.lift A f))
        (cast (congrArg (fun T => C.Tm T) (pull_form A B f)) (C.pullTm f term))

namespace Comprehension

variable (C : Comprehension.{u,v,w,t})

/-- A substitution has the left lifting property against a map of contexts. -/
def LeftLifts {Γ Δ E B : C.contexts.Obj} (i : C.contexts.Hom Δ Γ) (p : C.contexts.Hom E B) : Prop :=
  ∀ (top : C.contexts.Hom Δ E) (bottom : C.contexts.Hom Γ B),
    C.contexts.thenDo i bottom = C.contexts.thenDo top p →
    ∃ filler : C.contexts.Hom Γ E,
      C.contexts.thenDo i filler = top ∧ C.contexts.thenDo filler p = bottom

/-- Extension of every term in the pullback of a type along a substitution. -/
def ExtendsTerms {Γ Δ : C.contexts.Obj} (i : C.contexts.Hom Δ Γ) : Prop :=
  ∀ (B : C.Ty Γ) (term : C.Tm (C.pullTy B i)), ∃ extension : C.Tm B, C.pullTm i extension = term

/-- Single-declaration form of the anodyne lifting property. -/
def LiftsProjections {Γ Δ : C.contexts.Obj} (i : C.contexts.Hom Δ Γ) : Prop :=
  ∀ {B : C.contexts.Obj} (A : C.Ty B), C.LeftLifts i (C.project A)

private theorem transport_heq {A B : Type t} (same : A = B) (a : A) : HEq (cast same a) a := by
  cases same
  rfl

/-- The strict lifting problem against one dependent projection is
    equivalent to the extension of its named term. -/
theorem liftsProjections_iff {Γ Δ : C.contexts.Obj} (i : C.contexts.Hom Δ Γ) :
    C.LiftsProjections i ↔ C.ExtendsTerms i := by
  constructor
  · intro lifts B term
    let top := C.pair B i term
    have agrees := (C.contexts.then_id i).trans (C.pair_project B i term).symm
    obtain ⟨filler, readsTop, readsBase⟩ := lifts B top (C.contexts.id Γ) agrees
    have typeEq := (congrArg (C.pullTy B) readsBase).trans (C.pullTy_identity B)
    let value := cast (congrArg (fun T => C.Tm T) typeEq) (C.member B filler)
    refine ⟨value, eq_of_heq ?_⟩
    exact (C.pullTm_congr i typeEq.symm (transport_heq _ _)).trans
      ((C.member_pull B filler i).symm.trans ((C.member_congr B readsTop).trans (C.pair_member B i term)))
  · intro extendTerms B A top bottom agrees
    let fibre := C.pullTy A bottom
    have typeEq : C.pullTy A (C.contexts.thenDo top (C.project A)) = C.pullTy fibre i :=
      (congrArg (C.pullTy A) agrees.symm).trans (C.pullTy_comp A bottom i).symm
    let member := cast (congrArg (fun T => C.Tm T) typeEq) (C.member A top)
    obtain ⟨value, reads⟩ := extendTerms fibre member
    let filler := C.pair A bottom value
    have baseReads : C.contexts.thenDo filler (C.project A) = bottom := C.pair_project A bottom value
    refine ⟨filler, ?_, baseReads⟩
    apply C.extension_ext A
    · exact (C.contexts.assoc i filler (C.project A)).trans
        ((congrArg (C.contexts.thenDo i) baseReads).trans agrees)
    · exact (C.member_pull A filler i).trans
        ((C.pullTm_congr i (congrArg (C.pullTy A) baseReads) (C.pair_member A bottom value)).trans
          ((heq_of_eq reads).trans (transport_heq _ _)))

/-- Abstracting the pulled-back term and applying the extended function
    gives strict extension along the lifted substitution. -/
theorem extendsTerms_lift {Γ Δ : C.contexts.Obj} (products : DependentProducts C) (A : C.Ty Γ)
    (i : C.contexts.Hom Δ Γ) (extendTerms : C.ExtendsTerms i) : C.ExtendsTerms (C.lift A i) := by
  intro B term
  let abstract := products.abstract (C.pullTy A i) (C.pullTy B (C.lift A i)) term
  let comparison := congrArg (fun T => C.Tm T) (products.pull_form A B i)
  obtain ⟨function, reads⟩ := extendTerms (products.form A B) (cast comparison.symm abstract)
  have abstractReads : cast comparison (C.pullTm i function) = abstract :=
    (congrArg (cast comparison) reads).trans (cast_cast comparison.symm comparison abstract)
  exact ⟨products.apply A B function,
    (products.pull_apply A B i function).trans
      ((congrArg (products.apply (C.pullTy A i) (C.pullTy B (C.lift A i))) abstractReads).trans
        (products.beta (C.pullTy A i) (C.pullTy B (C.lift A i)) term))⟩

/-- Dependent products preserve left lifting against display projections
    under base change along one display projection. -/
theorem liftsProjections_lift {Γ Δ : C.contexts.Obj} (products : DependentProducts C) (A : C.Ty Γ)
    (i : C.contexts.Hom Δ Γ) (lifts : C.LiftsProjections i) : C.LiftsProjections (C.lift A i) :=
  (C.liftsProjections_iff (C.lift A i)).mpr (C.extendsTerms_lift products A i ((C.liftsProjections_iff i).mp lifts))

end Comprehension
end SyntacticCwF
