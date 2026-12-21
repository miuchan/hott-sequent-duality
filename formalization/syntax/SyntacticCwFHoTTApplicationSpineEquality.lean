import SyntacticCwFHoTTCoreComputation

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term)
open RawBinders (Substitution)

variable {n : Nat}

/-- Keep each written application, its unchanged argument, and the
    dependent result obtained from that argument's actual section. -/
inductive ApplicationSpine (Γ : Context n) (initial : Ty n) : Ty n → Type where
  | empty : ApplicationSpine Γ initial initial
  | snoc {A : Ty n} {B : Ty (n+1)} (prior : ApplicationSpine Γ initial (HoTTRaw.pi A B))
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (term : Term n) (argument : HasTerm Γ term A) :
      ApplicationSpine Γ initial (B.substitute (Substitution.termSection term))

namespace ApplicationSpine

variable {Γ : Context n} {initial result : Ty n}

def run (term : Term n) : {result : Ty n} → ApplicationSpine Γ initial result → Term n
  | _, .empty => term
  | _, @snoc _ _ _ A B prior _ _ argument _ => HoTTRaw.apply A B (run term prior) argument

theorem run_typed (spine : ApplicationSpine Γ initial result) {term : Term n}
    (checked : HasTerm Γ term initial) : HasTerm Γ (spine.run term) result := by
  induction spine with
  | empty => exact checked
  | snoc prior domain codomain term argument earlier =>
    exact .apply domain codomain earlier argument

/-- Equality of the original functional operands propagates to the
    entire application, including dependent spines of length three. -/
theorem congruent (spine : ApplicationSpine Γ initial result) {first next : Term n}
    (equal : TermEquality Γ first next initial) :
    TermEquality Γ (spine.run first) (spine.run next) result := by
  induction spine with
  | empty => exact equal
  | snoc prior domain codomain term argument earlier =>
    exact .applyFunction domain codomain earlier argument

/-- A principal λ contraction can run under any remaining dependent
    application spine at its original result type. -/
theorem principal_beta {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {a : Term n}
    (spine : ApplicationSpine Γ (B.substitute (Substitution.termSection a)) result)
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (method : HasTerm (Γ.snoc A) body B) (argument : HasTerm Γ a A) :
    TermEquality Γ (spine.run (HoTTRaw.apply A B (HoTTRaw.lambda A B body) a))
      (spine.run (body.substitute (Substitution.termSection a))) result :=
  spine.congruent (pi_beta base domain codomain method argument).equality

end ApplicationSpine
end SyntacticCwF.HoTTJudgments
