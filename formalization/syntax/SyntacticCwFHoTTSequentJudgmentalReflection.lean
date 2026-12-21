import SyntacticCwFHoTTSequentPrincipalCompleteness

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Term Ty)

variable {n : Nat} {Γ : Context n} {A : Ty n} {a b : Term n}

private theorem TermComputation.withWitnesses {first source : TermDerivation Γ a A} {next target : TermDerivation Γ b A}
    (step : TermComputation first next) : TermComputation source target :=
  (TermComputation.written source first).trans (step.trans (.written next target))

/-- Reflect every generator of typed judgmental equality into an
    independently generated term computation between its written judgments. -/
theorem TermComputation.ofChecked :
    ∀ {n} {Γ : Context n} {a b : Term n} {A : Ty n}, TermEquality Γ a b A →
      (source : TermDerivation Γ a A) → (target : TermDerivation Γ b A) → TermComputation source target
  | _, _, _, _, _, .refl _, source, target => .written source target
  | _, _, _, _, _, .symm step, source, target => (TermComputation.ofChecked step target source).symm
  | _, _, _, _, _, .trans left right, source, target => by
    obtain ⟨middle⟩ := termDerivation_exists left.endpoints.2
    exact (TermComputation.ofChecked left source middle).trans (TermComputation.ofChecked right middle target)
  | _, _, _, _, _, .substitute step map, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists step.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists step.endpoints.2
    obtain ⟨tuple⟩ := termTuple_exists map
    exact ((TermComputation.ofChecked step first next).substitute tuple).withWitnesses
  | _, _, _, _, _, .convert step conversion, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists step.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists step.endpoints.2
    exact ((TermComputation.ofChecked step first next).convert conversion).withWitnesses
  | _, _, _, _, _, .congruentSubstitute formed body first next coordinates, _, _ => by
    obtain ⟨tree⟩ := termDerivation_exists body
    obtain ⟨leftTuple⟩ := termTuple_exists first
    obtain ⟨rightTuple⟩ := termTuple_exists next
    let left i := Classical.choice (termDerivation_exists (coordinates i).endpoints.1)
    let right i := Classical.choice (termDerivation_exists (coordinates i).endpoints.2)
    have result := TypeEquality.congruentSubstitute formed first next coordinates
    exact (TermComputation.reindexEqual tree leftTuple rightTuple result
      (left := left) (right := right) (fun i => TermComputation.ofChecked (coordinates i) (left i) (right i))).withWitnesses
  | _, _, _, _, _, .beta rule typed _, _, _ => by
    obtain ⟨_, _, computation⟩ := termComputation_of_beta rule typed
    exact computation.withWitnesses
  | _, _, _, _, _, .eta _ _, source, _ => by
    obtain ⟨_, computation⟩ := source.productEta
    exact computation.withWitnesses
  | _, _, _, _, _, .lambdaCongr domain codomain bodies, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists bodies.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists bodies.endpoints.2
    exact (TermComputation.lambda domain codomain (TermComputation.ofChecked bodies first next)).withWitnesses
  | _, _, _, _, _, .applyFunction domain codomain functions input, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists functions.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists functions.endpoints.2
    obtain ⟨argument⟩ := termDerivation_exists input
    exact (TermComputation.applyFunction domain codomain argument (TermComputation.ofChecked functions first next)).withWitnesses
  | _, _, _, _, _, .applicationCongr domains codomains functions inputs _ _, source, target => by
    obtain ⟨firstFn⟩ := termDerivation_exists functions.endpoints.1
    obtain ⟨nextFn⟩ := termDerivation_exists functions.endpoints.2
    obtain ⟨firstArg⟩ := termDerivation_exists inputs.endpoints.1
    obtain ⟨nextArg⟩ := termDerivation_exists inputs.endpoints.2
    exact .applyAnnotations domains codomains source target
      (TermComputation.ofChecked functions firstFn nextFn) (TermComputation.ofChecked inputs firstArg nextArg)
  | _, _, _, _, _, .reflexivityCongr domains points _ _, source, target => by
    obtain ⟨first⟩ := termDerivation_exists points.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists points.endpoints.2
    exact .reflAnnotations domains source target (TermComputation.ofChecked points first next)
  | _, _, _, _, _, .piCodeCongr domains methods newBody, _, _ => by
    obtain ⟨firstDomain⟩ := termDerivation_exists domains.endpoints.1
    obtain ⟨nextDomain⟩ := termDerivation_exists domains.endpoints.2
    obtain ⟨firstMethod⟩ := termDerivation_exists methods.endpoints.1
    obtain ⟨nextMethod⟩ := termDerivation_exists methods.endpoints.2
    obtain ⟨body⟩ := termDerivation_exists newBody
    exact (TermComputation.piCodeDomain body (TermComputation.ofChecked domains firstDomain nextDomain)
      (TermComputation.ofChecked methods firstMethod nextMethod)).withWitnesses
  | _, _, _, _, _, .sigmaCodeCongr domains methods newBody, _, _ => by
    obtain ⟨firstDomain⟩ := termDerivation_exists domains.endpoints.1
    obtain ⟨nextDomain⟩ := termDerivation_exists domains.endpoints.2
    obtain ⟨firstMethod⟩ := termDerivation_exists methods.endpoints.1
    obtain ⟨nextMethod⟩ := termDerivation_exists methods.endpoints.2
    obtain ⟨body⟩ := termDerivation_exists newBody
    exact (TermComputation.sigmaCodeDomain body (TermComputation.ofChecked domains firstDomain nextDomain)
      (TermComputation.ofChecked methods firstMethod nextMethod)).withWitnesses
  | _, _, _, _, _, .sumMethodCongr domain codomain motive methods principal, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists methods.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists methods.endpoints.2
    obtain ⟨argument⟩ := termDerivation_exists principal
    exact (TermComputation.sigmaMethod domain codomain motive argument
      (TermComputation.ofChecked methods first next)).withWitnesses
  | _, _, _, _, _, .identityMethodCongr domain motive methods left right path, _, _ => by
    obtain ⟨first⟩ := termDerivation_exists methods.endpoints.1
    obtain ⟨next⟩ := termDerivation_exists methods.endpoints.2
    obtain ⟨a⟩ := termDerivation_exists left
    obtain ⟨b⟩ := termDerivation_exists right
    obtain ⟨p⟩ := termDerivation_exists path
    exact (TermComputation.identityMethod domain motive a b p
      (TermComputation.ofChecked methods first next)).withWitnesses
termination_by structural _ _ _ _ _ step _ _ => step

theorem ProofComputation.ofChecked (step : TermEquality Γ a b A) (source : Proof Γ a A) (target : Proof Γ b A) :
    ProofComputation source target :=
  (ProofComputation.written source source.toTermDerivation.compile).trans
    ((TermComputation.ofChecked step source.toTermDerivation target.toTermDerivation).compile.trans
      (.written target.toTermDerivation.compile target))

theorem TermComputation.iff_checked {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} :
    TermComputation first next ↔ TermEquality Γ a b A :=
  ⟨TermComputation.checked, fun same => TermComputation.ofChecked same first next⟩

theorem ProofComputation.iff_checked {first : Proof Γ a A} {next : Proof Γ b A} :
    ProofComputation first next ↔ TermEquality Γ a b A :=
  ⟨ProofComputation.checked, fun same => ProofComputation.ofChecked same first next⟩

namespace ConvertedQuotient

open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (judgmentClass_eq_iff)

theorem TermEquation.ofChecked {first next : TermJudgment Γ} (types : TypeEquality Γ first.1 next.1)
    (values : TermEquality Γ first.2.1 next.2.1 first.1) : TermEquation first next :=
  (TermEquation.compute (TermComputation.ofChecked values first.2.2 (.convert next.2.2 types.symm))).trans
    (.symm (.convert next.2.2 types.symm))

theorem ProofEquation.ofChecked {first next : ProofJudgment Γ} (types : TypeEquality Γ first.1 next.1)
    (values : TermEquality Γ first.2.1 next.2.1 first.1) : ProofEquation first next :=
  (ProofEquation.compute (ProofComputation.ofChecked values first.2.2 (.convert next.2.2 types.symm))).trans
    (.symm (.convert next.2.2 types.symm))

theorem TermEquation.iff_checked {first next : TermJudgment Γ} :
    TermEquation first next ↔ TypeEquality Γ first.1 next.1 ∧ TermEquality Γ first.2.1 next.2.1 first.1 :=
  ⟨fun step => ⟨step.types, step.checked⟩, fun ⟨types, values⟩ => TermEquation.ofChecked types values⟩

theorem ProofEquation.iff_checked {first next : ProofJudgment Γ} :
    ProofEquation first next ↔ TypeEquality Γ first.1 next.1 ∧ TermEquality Γ first.2.1 next.2.1 first.1 :=
  ⟨fun step => ⟨step.types, step.checked⟩, fun ⟨types, values⟩ => ProofEquation.ofChecked types values⟩

/-- Reading lexical classes into typed judgments reflects equality even
    when their original written result types differ by conversion. -/
theorem readTerm_injective (Γ : TelescopeContext) : Function.Injective (@readTerm Γ) := by
  intro first next
  refine Quotient.inductionOn₂ first next ?_
  intro first next same
  obtain ⟨types, values⟩ := judgmentClass_eq_iff.mp same
  exact Quotient.sound (TermEquation.ofChecked types values)

theorem readProof_injective (Γ : TelescopeContext) : Function.Injective (@readProof Γ) := by
  intro first next
  refine Quotient.inductionOn₂ first next ?_
  intro first next same
  obtain ⟨types, values⟩ := judgmentClass_eq_iff.mp same
  exact Quotient.sound (ProofEquation.ofChecked types values)

theorem readTerm_bijective (Γ : TelescopeContext) : Function.Injective (@readTerm Γ) ∧ Function.Surjective (@readTerm Γ) :=
  ⟨readTerm_injective Γ, readTerm_surjective Γ⟩

theorem readProof_bijective (Γ : TelescopeContext) : Function.Injective (@readProof Γ) ∧ Function.Surjective (@readProof Γ) :=
  ⟨readProof_injective Γ, readProof_surjective Γ⟩

end ConvertedQuotient
end SyntacticCwF.HoTTSequent
