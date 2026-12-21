import SyntacticCwFHoTTProductEta
import SyntacticCwFHoTTRegularity
import SyntacticCwFHoTTDependentIdentity

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Term Ty)
open RawBinders (Substitution)

variable {n : Nat} {Γ : Context n}

/-- Comparison of the actual named sections, with the dependent lookup
    types over the first section. Older coordinates keep their identity read. -/
theorem equalTermSections {A : Ty n} {a b : Term n} (base : WellFormed Γ)
    (equation : TermEquality Γ a b A) (i : Fin (n+1)) :
    TermEquality Γ (Substitution.termSection a i) (Substitution.termSection b i)
      (((Γ.snoc A).lookup i).substitute (Substitution.termSection a)) := by
  refine Fin.cases ?_ (fun prior => ?_) i
  · change TermEquality Γ a b ((weaken A).substitute (Substitution.termSection a))
    rw [HoTTRaw.weaken_termSection]
    exact equation
  · change TermEquality Γ (.var prior) (.var prior) ((weaken (Γ.lookup prior)).substitute (Substitution.termSection a))
    rw [HoTTRaw.weaken_termSection]
    exact .refl (.var prior base)

theorem TermEquality.sectionResult {A : Ty n} {B : Ty (n+1)} {a b : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (body : Formed (Γ.snoc A) B) (equation : TermEquality Γ a b A) :
    TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b)) :=
  .congruentSubstitute body (TypedSubstitution.termSection base formed equation.endpoints.1)
    (TypedSubstitution.termSection base formed equation.endpoints.2) (equalTermSections base equation)

/-- Substitution of equal members into an arbitrary typed one-variable
    term compares its two readings at the first dependent result type. -/
theorem TermEquality.substituteSections {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {a b : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (typed : HasTerm (Γ.snoc A) body B) (equation : TermEquality Γ a b A) :
    TermEquality Γ (body.substitute (Substitution.termSection a)) (body.substitute (Substitution.termSection b))
      (B.substitute (Substitution.termSection a)) :=
  .congruentSubstitute typed.type_formed typed (TypedSubstitution.termSection base formed equation.endpoints.1)
    (TypedSubstitution.termSection base formed equation.endpoints.2) (equalTermSections base equation)

/-- The application congruence in the argument follows by cutting the
    generic application at the two actual judgmentally equal arguments. -/
theorem TermEquality.applyArgument {A : Ty n} {B : Ty (n+1)} {f a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : HasTerm Γ f (HoTTRaw.pi A B))
    (equation : TermEquality Γ a b A) :
    TermEquality Γ (HoTTRaw.apply A B f a) (HoTTRaw.apply A B f b) (B.substitute (Substitution.termSection a)) := by
  have compared := TermEquality.substituteSections base domain (HoTTProductEta.etaBody_typed domain codomain function) equation
  have read (value : Term n) : (HoTTProductEta.etaBody A B f).substitute (Substitution.termSection value) =
      HoTTRaw.apply A B f value := by
    have codomainRead : (HoTTProductEta.liftedCodomain B).substitute (Substitution.termSection value).lift = B :=
      HoTTSequent.cancel_projection_under 1 B value
    unfold HoTTProductEta.etaBody HoTTProductEta.liftedCodomain
    rw [DependentIdentity.substitute_apply, HoTTRaw.weaken_termSection, HoTTRaw.weaken_termSection, codomainRead]
    rfl
  rw [read a, read b] at compared
  exact compared

end SyntacticCwF.HoTTJudgments

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term)
open RawBinders (Substitution)

variable {n : Nat} {Γ : Context n}

/-- A local cut respects judgmental equality of the actual principal proof. -/
theorem EliminatorHead.cut_congruent {A : Ty n} {R : Ty (n+1)} (head : EliminatorHead Γ A R)
    (base : WellFormed Γ) (formed : Formed Γ A) {first next : Term n} (equation : TermEquality Γ first next A) :
    TermEquality Γ (head.term.substitute (Substitution.termSection first))
      (head.term.substitute (Substitution.termSection next)) (R.substitute (Substitution.termSection first)) :=
  TermEquality.substituteSections base formed head.checked equation

theorem sigmaElim_congruent {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {first next : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (equation : TermEquality Γ first next (HoTTRaw.sigma A B)) :
    TermEquality Γ (HoTTRaw.sigmaElim A B C branch first) (HoTTRaw.sigmaElim A B C branch next)
      (C.substitute (Substitution.termSection first)) := by
  have cut := (sigmaHead base domain codomain motive method).cut_congruent base (.sigma domain codomain) equation
  change TermEquality Γ ((sigmaHeadTerm A B C branch).substitute (Substitution.termSection first))
    ((sigmaHeadTerm A B C branch).substitute (Substitution.termSection next)) (C.substitute (Substitution.termSection first)) at cut
  rw [sigmaHead_cut_term, sigmaHead_cut_term] at cut
  exact cut

theorem j_congruent {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b first next : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : HasTerm Γ a A) (right : HasTerm Γ b A) (equation : TermEquality Γ first next (HoTTRaw.identity A a b)) :
    TermEquality Γ (HoTTRaw.j A C branch a b first) (HoTTRaw.j A C branch a b next)
      (C.substitute (identityArguments a b first)) := by
  have cut := (jHead base domain motive method left right).cut_congruent base (.identity domain left right) equation
  change TermEquality Γ ((jHeadTerm A C branch a b).substitute (Substitution.termSection first))
    ((jHeadTerm A C branch a b).substitute (Substitution.termSection next))
    ((C.substitute (HoTTRaw.identityEndpoints a b)).substitute (Substitution.termSection first)) at cut
  rw [jHead_cut_term, jHead_cut_term, jHead_cut_result] at cut
  exact cut

end SyntacticCwF.HoTTSequent
