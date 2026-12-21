import SyntacticCwFHoTTPrincipalTyping
import SyntacticCwFHoTTSequentJudgmentalReadback

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Term Ty)

variable {n : Nat} {Γ : Context n} {first next : Term n} {A : Ty n}

/-- Every written principal β equation whose redex is typed has an actual
    lexical β step. Both endpoints use the principal result of the redex. -/
theorem principalStep_of_beta (rule : PrincipalBeta first next) (typed : HasTerm Γ first A) :
    ∃ redex : TermDerivation Γ first (principalType Γ first),
      ∃ reduct : TermDerivation Γ next (principalType Γ first), PrincipalTermStep redex reduct := by
  cases rule with
  | pi _ _ _ _ =>
    obtain ⟨domain, codomain, fn, argument⟩ := typed.applicationPremises
    obtain ⟨_, _, method⟩ := fn.lambdaPremises
    obtain ⟨body⟩ := termDerivation_exists method
    obtain ⟨value⟩ := termDerivation_exists argument
    exact ⟨_, _, .pi (formed_context domain) domain codomain body value⟩
  | sigma _ _ _ _ _ _ =>
    obtain ⟨domain, codomain, motive, method, principal⟩ := typed.sumEliminationPremises
    obtain ⟨_, _, left, right⟩ := principal.pairPremises
    obtain ⟨body⟩ := termDerivation_exists method
    obtain ⟨a⟩ := termDerivation_exists left
    obtain ⟨b⟩ := termDerivation_exists right
    exact ⟨_, _, .sigma (formed_context domain) domain codomain motive body a b⟩
  | j _ _ _ _ =>
    obtain ⟨domain, motive, method, point, _, _⟩ := typed.identityEliminationPremises
    obtain ⟨body⟩ := termDerivation_exists method
    obtain ⟨value⟩ := termDerivation_exists point
    exact ⟨_, _, .j (formed_context domain) domain motive body value⟩

/-- Inversion of the redex constructs the actual sequent head and cut,
    without requiring a proof tree as additional input. -/
theorem principalCut_of_beta (rule : PrincipalBeta first next) (typed : HasTerm Γ first A) :
    ∃ redex : Proof Γ first (principalType Γ first),
      ∃ reduct : Proof Γ next (principalType Γ first), PrincipalCut redex reduct := by
  obtain ⟨redex, reduct, step⟩ := principalStep_of_beta rule typed
  exact ⟨redex.compile, reduct.compile, step.compile⟩

/-- The principal cut is a computation at any checked written result
    type of the redex, with an explicit conversion at both ends. -/
theorem proofComputation_of_beta (rule : PrincipalBeta first next) (typed : HasTerm Γ first A) :
    ∃ redex : Proof Γ first A, ∃ reduct : Proof Γ next A, ProofComputation redex reduct := by
  obtain ⟨redex, reduct, cut⟩ := principalCut_of_beta rule typed
  let conversion := typed.principal.conversion
  exact ⟨.convert redex conversion, .convert reduct conversion, .convert conversion (.beta cut)⟩

/-- The matching lexical computation at the original judgmental result
    type uses the same explicit conversion. -/
theorem termComputation_of_beta (rule : PrincipalBeta first next) (typed : HasTerm Γ first A) :
    ∃ redex : TermDerivation Γ first A, ∃ reduct : TermDerivation Γ next A, TermComputation redex reduct := by
  obtain ⟨redex, reduct, step⟩ := principalStep_of_beta rule typed
  let conversion := typed.principal.conversion
  exact ⟨.convert redex conversion, .convert reduct conversion, .convert conversion (.beta step)⟩

/-- Product η applies to any intrinsic tree at a written product. The
    actual formation of its type supplies both dependent premises. -/
theorem TermDerivation.productEta {D : Ty n} {B : Ty (n+1)} (tree : TermDerivation Γ first (HoTTRaw.pi D B)) :
    ∃ expanded : TermDerivation Γ (HoTTRaw.etaExpansion D B first) (HoTTRaw.pi D B), TermComputation tree expanded := by
  obtain ⟨domain, codomain⟩ := tree.typed.type_formed.piPremises
  exact ⟨_, .eta domain codomain tree⟩

/-- The independently generated sequent eta rule applies to arbitrary
    proofs at a written product, including converted and cut proofs. -/
theorem Proof.productEta {D : Ty n} {B : Ty (n+1)} (tree : Proof Γ first (HoTTRaw.pi D B)) :
    ∃ expanded : Proof Γ (HoTTRaw.etaExpansion D B first) (HoTTRaw.pi D B), ProofComputation tree expanded := by
  obtain ⟨domain, codomain⟩ := tree.read.type_formed.piPremises
  exact ⟨_, .eta domain codomain tree⟩

end SyntacticCwF.HoTTSequent
