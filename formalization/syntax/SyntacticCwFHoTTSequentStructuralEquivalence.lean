import SyntacticCwFHoTTSequentCompileCongruence
import SyntacticCwFHoTTSequentStructuralReverseCongruence

namespace SyntacticCwF.HoTTSequent.StructuralQuotient

open HoTTJudgments (Context)
open HoTTRaw (Sub Term Ty)

variable {n m k : Nat} {Γ : Context n} {Δ : Context m} {X : Context k} {a : Term n} {A : Ty n}
  {map : Sub n m} {next : Sub m k}

/-- Reverse reading on the generated structural quotient. The input
    supplies the local readback of each of the three head exchanges. -/
def reverseTerm (reads : HeadExchangeReads) : Quotient (proofSetoid Γ a A) → Quotient (termSetoid Γ a A) :=
  Quotient.lift (fun proof => Quotient.mk _ proof.toTermDerivation)
    (fun _ _ same => Quotient.sound (StructuralProofEq.reverseCongruence reads same))

def reverseTuple (reads : HeadExchangeReads) : Quotient (proofTupleSetoid Γ Δ map) → Quotient (termTupleSetoid Γ Δ map) :=
  Quotient.lift (fun proof => Quotient.mk _ proof.toTermTuple)
    (fun _ _ same => Quotient.sound (StructuralTupleEq.reverseCongruence reads same))

@[simp] theorem reverseTerm_compileTerm (reads : HeadExchangeReads) (term : Quotient (termSetoid Γ a A)) :
    reverseTerm reads (compileTerm term) = term :=
  Quotient.inductionOn term (fun written => Quotient.sound written.roundtrip)

@[simp] theorem compileTerm_reverseTerm (reads : HeadExchangeReads) (proof : Quotient (proofSetoid Γ a A)) :
    compileTerm (reverseTerm reads proof) = proof :=
  Quotient.inductionOn proof (fun written => Quotient.sound written.roundtrip)

@[simp] theorem reverseTuple_compileTuple (reads : HeadExchangeReads) (term : Quotient (termTupleSetoid Γ Δ map)) :
    reverseTuple reads (compileTuple term) = term :=
  Quotient.inductionOn term (fun written => Quotient.sound written.roundtrip)

@[simp] theorem compileTuple_reverseTuple (reads : HeadExchangeReads) (proof : Quotient (proofTupleSetoid Γ Δ map)) :
    compileTuple (reverseTuple reads proof) = proof :=
  Quotient.inductionOn proof (fun written => Quotient.sound written.roundtrip)

theorem compileTerm_injective (reads : HeadExchangeReads) : Function.Injective (@compileTerm n Γ a A) := by
  intro first next same
  exact (reverseTerm_compileTerm reads first).symm.trans
    ((congrArg (reverseTerm reads) same).trans (reverseTerm_compileTerm reads next))

theorem compileTuple_injective (reads : HeadExchangeReads) : Function.Injective (@compileTuple n m Γ Δ map) := by
  intro first next same
  exact (reverseTuple_compileTuple reads first).symm.trans
    ((congrArg (reverseTuple reads) same).trans (reverseTuple_compileTuple reads next))

theorem reverseTerm_substitute (reads : HeadExchangeReads) (proof : Quotient (proofSetoid Γ a A))
    (tuple : Quotient (proofTupleSetoid Γ Δ map)) :
    reverseTerm reads (substituteProof proof tuple) = substituteTerm (reverseTerm reads proof) (reverseTuple reads tuple) :=
  Quotient.inductionOn₂ proof tuple (fun _ _ => rfl)

theorem reverseTuple_compose (reads : HeadExchangeReads) (first : Quotient (proofTupleSetoid Γ Δ map))
    (later : Quotient (proofTupleSetoid Δ X next)) :
    reverseTuple reads (composeProofTuples first later) = composeTermTuples (reverseTuple reads first) (reverseTuple reads later) :=
  Quotient.inductionOn₂ first later (fun _ _ => rfl)

end SyntacticCwF.HoTTSequent.StructuralQuotient
