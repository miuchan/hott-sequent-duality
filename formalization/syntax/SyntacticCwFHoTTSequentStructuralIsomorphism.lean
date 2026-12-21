import SyntacticCwFHoTTSequentStructuralEquivalence
import SyntacticCwFHoTTSequentProductExchangeReads
import SyntacticCwFHoTTSequentStructuralReverseSigma
import SyntacticCwFHoTTSequentStructuralJReverse
import SyntacticCwFHoTTSequentPrincipalReductionInverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments (Context)
open HoTTRaw (Sub Term Ty)

/-- All primitive exchanges read into the actual independent term rules. -/
theorem actualHeadExchangeReads : HeadExchangeReads :=
  ⟨piHeadExchange_reads, readSigmaHead_exchange_rule, reverseJHeadExchange⟩

namespace StructuralQuotient

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {a b : Term n} {A : Ty n} {map : Sub n m}

/-- The independently generated structural quotients of term and sequent
    proofs at a fixed written judgment have mutually inverse translations. -/
theorem compileTerm_bijective : Function.Injective (@compileTerm n Γ a A) ∧ Function.Surjective (@compileTerm n Γ a A) :=
  ⟨compileTerm_injective actualHeadExchangeReads, compileTerm_surjective⟩

theorem compileTuple_bijective : Function.Injective (@compileTuple n m Γ Δ map) ∧ Function.Surjective (@compileTuple n m Γ Δ map) :=
  ⟨compileTuple_injective actualHeadExchangeReads, compileTuple_surjective⟩

/-- A principal computation on structural classes has a witnessed
    lexical redex and its actual lexical reduct. -/
def TermBeta (first : Quotient (termSetoid Γ a A)) (next : Quotient (termSetoid Γ b A)) : Prop :=
  ∃ (source : TermDerivation Γ a A) (target : TermDerivation Γ b A),
    PrincipalTermStep source target ∧ Quotient.mk (termSetoid Γ a A) source = first ∧ Quotient.mk (termSetoid Γ b A) target = next

def ProofBeta (first : Quotient (proofSetoid Γ a A)) (next : Quotient (proofSetoid Γ b A)) : Prop :=
  ∃ (source : Proof Γ a A) (target : Proof Γ b A),
    PrincipalCut source target ∧ Quotient.mk (proofSetoid Γ a A) source = first ∧ Quotient.mk (proofSetoid Γ b A) target = next

/-- Principal beta edges correspond on the structural quotients even
    when the two classes have different written terms. -/
theorem compileTerm_beta_iff (first : Quotient (termSetoid Γ a A)) (next : Quotient (termSetoid Γ b A)) :
    ProofBeta (compileTerm first) (compileTerm next) ↔ TermBeta first next := by
  constructor
  · rintro ⟨source, target, cut, marksSource, marksTarget⟩
    obtain ⟨redex, reduct, step, sourceRead, targetRead⟩ := cut.reverse actualHeadExchangeReads
    exact ⟨redex, reduct, step,
      (Quotient.sound (s := termSetoid Γ a A) sourceRead.symm).trans
        ((congrArg (reverseTerm actualHeadExchangeReads) marksSource).trans (reverseTerm_compileTerm _ _)),
      (Quotient.sound (s := termSetoid Γ b A) targetRead.symm).trans
        ((congrArg (reverseTerm actualHeadExchangeReads) marksTarget).trans (reverseTerm_compileTerm _ _))⟩
  · rintro ⟨source, target, step, marksSource, marksTarget⟩
    exact ⟨source.compile, target.compile, step.compile, congrArg compileTerm marksSource, congrArg compileTerm marksTarget⟩

end StructuralQuotient
end SyntacticCwF.HoTTSequent
