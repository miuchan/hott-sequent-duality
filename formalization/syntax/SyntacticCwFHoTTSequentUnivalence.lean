import SyntacticCwFHoTTUnivalenceType
import SyntacticCwFHoTTSequentStructuralIsomorphism

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments (Context WellFormed)
open HoTTRaw (Sub)
open HoTTUnivalence (uaType_formed uaTypeAt uaTypeAt_substitute)
open StructuralQuotient (termSetoid proofSetoid)

variable {n m : Nat} {Γ : Context n} {Δ : Context m}

def termUnivalence (base : WellFormed Γ) : TermDerivation Γ HoTTRaw.ua (uaTypeAt n) :=
  .ua base uaType_formed

def sequentUnivalence (base : WellFormed Γ) : Proof Γ HoTTRaw.ua (uaTypeAt n) :=
  .ua base uaType_formed

/-- Both presentations use the actual primitive with the same proven
    declaration type. The translations are literal on this rule. -/
@[simp] theorem compile_univalence (base : WellFormed Γ) :
    (termUnivalence base).compile = sequentUnivalence base := rfl

@[simp] theorem reverse_univalence (base : WellFormed Γ) :
    (sequentUnivalence base).toTermDerivation = termUnivalence base := rfl

theorem compile_univalence_class (base : WellFormed Γ) :
    StructuralQuotient.compileTerm (Quotient.mk (termSetoid Γ HoTTRaw.ua (uaTypeAt n)) (termUnivalence base)) =
      Quotient.mk (proofSetoid Γ HoTTRaw.ua (uaTypeAt n)) (sequentUnivalence base) := rfl

/-- The primitive remains the selected closed primitive after reindexing,
    by the local constant rule on the actual term derivation. -/
theorem termUnivalence_substitute {f : Sub n m} (base : WellFormed Γ) (target : WellFormed Δ) (map : TermTuple Γ Δ f) :
    TermStructuralEq
      (((termUnivalence base).substitute map).relabel (HoTTRaw.substitute_ua f) (uaTypeAt_substitute f))
      (termUnivalence target) :=
  .ua_substitute base target uaType_formed map

theorem sequentUnivalence_substitute {f : Sub n m} (base : WellFormed Γ) (target : WellFormed Δ) (map : SubstitutionProof Γ Δ f) :
    StructuralProofEq
      (((sequentUnivalence base).substitute map).relabel (HoTTRaw.substitute_ua f) (uaTypeAt_substitute f))
      (sequentUnivalence target) :=
  .ua_substitute base target uaType_formed map

end SyntacticCwF.HoTTSequent
