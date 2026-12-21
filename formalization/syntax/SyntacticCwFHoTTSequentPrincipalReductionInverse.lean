import SyntacticCwFHoTTSequentStructuralReverseCongruence
import SyntacticCwFHoTTSequentTermReduction

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n} {A : Ty n}

private theorem sectionCongr {a : Term n} {first next : Proof Γ a A}
    (base : WellFormed Γ) (type : Formed Γ A) (same : StructuralProofEq first next) :
    StructuralTupleEq (SubstitutionProof.termSection base type first) (SubstitutionProof.termSection base type next) :=
  .pair type (.refl _) (same.relabel rfl (Expr.substitute_identity A).symm)

private theorem comparesReverse (reads : HeadExchangeReads) {a : Term n} {tree : TermDerivation Γ a A}
    {proof : Proof Γ a A} (same : StructuralProofEq tree.compile proof) :
    TermStructuralEq proof.toTermDerivation tree :=
  (same.reverseCongruence reads).symm.trans tree.roundtrip

/-- A principal sequent cut gives an actual lexical beta step between
    representatives of its two reverse-read structural classes. -/
theorem PrincipalCut.reverse (reads : HeadExchangeReads) {a b : Term n} {first : Proof Γ a A} {next : Proof Γ b A}
    (step : PrincipalCut first next) :
    ∃ before : TermDerivation Γ a A, ∃ after : TermDerivation Γ b A,
      PrincipalTermStep before after ∧ TermStructuralEq first.toTermDerivation before ∧
        TermStructuralEq next.toTermDerivation after := by
  cases step with
  | @pi domainType codomainType body a base domain codomain method argument =>
    refine ⟨_, _, PrincipalTermStep.pi base domain codomain method.toTermDerivation argument.toTermDerivation, ?_, ?_⟩
    · apply comparesReverse reads
      exact (StructuralProofEq.cut base (.pi domain codomain) (.piHead base domain codomain argument.roundtrip)
        (.lambda domain codomain method.roundtrip)).relabel
          (piHead_cut_term domainType codomainType a (HoTTRaw.lambda domainType codomainType body))
          (piHead_cut_result codomainType a (HoTTRaw.lambda domainType codomainType body))
    · apply comparesReverse reads
      change StructuralProofEq (method.toTermDerivation.compile.substitute
        (TermTuple.termSection base domain argument.toTermDerivation).compile) _
      rw [TermTuple.compile_termSection]
      exact .substitute method.roundtrip (sectionCongr base domain argument.roundtrip)
  | @sigma domainType codomainType motiveType branch a b base domain codomain motive method first next =>
    refine ⟨_, _, PrincipalTermStep.sigma base domain codomain motive method.toTermDerivation
      first.toTermDerivation next.toTermDerivation, ?_, ?_⟩
    · apply comparesReverse reads
      exact (StructuralProofEq.cut base (.sigma domain codomain) (.sigmaHead base domain codomain motive method.roundtrip)
        (.pair domain codomain first.roundtrip next.roundtrip)).relabel
          (sigmaHead_cut_term domainType codomainType motiveType branch (HoTTRaw.pair domainType codomainType a b)) rfl
    · apply comparesReverse reads
      rw [TermDerivation.compile_sumReduct]
      exact (StructuralProofEq.substitute method.roundtrip
          (.pair codomain (sectionCongr base domain first.roundtrip) next.roundtrip)).relabel rfl
        ((Expr.substitute_comp (sumBranchMap domainType codomainType) (sumArguments a b) motiveType).trans
          (congrArg (fun map => motiveType.substitute map) (sumBranchMap_arguments domainType codomainType a b)))
  | @j typeRaw motiveRaw branch pointRaw base domain motive method point =>
    refine ⟨_, _, PrincipalTermStep.j base domain motive method.toTermDerivation point.toTermDerivation, ?_, ?_⟩
    · apply comparesReverse reads
      exact (StructuralProofEq.cut base (.identity domain point.read point.read)
        (.jHead base domain motive method.roundtrip point.roundtrip point.roundtrip)
        (.reflTerm domain point.roundtrip)).relabel
          (jHead_cut_term typeRaw motiveRaw branch pointRaw pointRaw (HoTTRaw.refl typeRaw pointRaw))
          (jHead_cut_result motiveRaw pointRaw pointRaw (HoTTRaw.refl typeRaw pointRaw))
    · apply comparesReverse reads
      rw [TermDerivation.compile_identityReduct]
      exact (StructuralProofEq.substitute method.roundtrip (sectionCongr base domain point.roundtrip)).relabel rfl
        ((Expr.substitute_comp (HoTTRaw.identityDiagonal typeRaw) (Substitution.termSection pointRaw) motiveRaw).trans
          (congrArg (fun map => motiveRaw.substitute map) (identityArguments_refl typeRaw pointRaw).symm))

end SyntacticCwF.HoTTSequent
