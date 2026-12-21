import SyntacticCwFHoTTSequentConvertedQuotient
import SyntacticCwFHoTTPairCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Term Ty)

variable {n : Nat} {Γ : Context n} {A : Ty n} {a b : Term n}

theorem PrincipalTermStep.checked {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (step : PrincipalTermStep first next) : TermEquality Γ a b A := by
  refine .beta ?_ first.typed next.typed
  cases step <;> constructor

private theorem structural_checked {first next : TermDerivation Γ a A} (_ : TermStructuralEq first next) :
    TermEquality Γ a a A :=
  .refl first.typed

/-- Each generator of the independent contextual lexical computation is
    sound in the original typed judgmental relation. -/
theorem TermComputation.checked {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (step : TermComputation first next) : TermEquality Γ a b A := by
  induction step with
  | structural same => exact structural_checked same
  | symm _ same => exact .symm same
  | trans _ _ first next => exact .trans first next
  | beta rule => exact rule.checked
  | eta domain codomain function => exact HoTTProductEta.etaEquality domain codomain function.typed
  | substitute tuple _ same => exact same.substitute tuple.typed
  | convert equation _ same => exact same.convert equation
  | lambda domain codomain _ same => exact .lambdaCongr domain codomain same
  | applyFunction domain codomain argument _ same => exact .applyFunction domain codomain same argument.typed
  | pairSecond domain codomain entry _ same => exact .pairSecond domain codomain entry.typed same
  | sigmaMethod domain codomain motive principal _ same => exact .sumMethodCongr domain codomain motive same principal.typed
  | identityMethod domain motive left right path _ same =>
    exact .identityMethodCongr domain motive same left.typed right.typed path.typed
  | applyArgument domain codomain function _ _ same =>
    exact same.applyArgument (formed_context domain) domain codomain function.typed
  | pairFirst domain codomain entry _ _ same => exact .pairFirst domain codomain same entry.typed
  | sigmaPrincipal domain codomain motive method _ _ same =>
    exact sigmaElim_congruent (formed_context domain) domain codomain motive method.typed same
  | identityArguments domain motive method first second proof _ _ _ _ _ _ =>
    exact j_identityArguments_congruent (formed_context domain) domain motive method.typed first second proof
  | piCodeBody code _ same => exact .piCodeCongr (.refl code.typed) same same.endpoints.2
  | sigmaCodeBody code _ same => exact .sigmaCodeCongr (.refl code.typed) same same.endpoints.2
  | written first _ => exact .refl first.typed
  | applyAnnotations domains codomains first next _ _ functions inputs =>
    exact .applicationCongr domains codomains functions inputs first.typed next.typed
  | reflAnnotations domains first next _ points => exact .reflexivityCongr domains points first.typed next.typed
  | piCodeDomain body _ _ domains methods => exact .piCodeCongr domains methods body.typed
  | sigmaCodeDomain body _ _ domains methods => exact .sigmaCodeCongr domains methods body.typed
  | reindexEqual body first next _ _ coordinates =>
    exact .congruentSubstitute body.typed.type_formed body.typed first.typed next.typed coordinates

/-- Reversal checks each sequent reduction and compatible computation at
    its original written term and dependent result type. -/
theorem ProofComputation.checked {first : Proof Γ a A} {next : Proof Γ b A}
    (step : ProofComputation first next) : TermEquality Γ a b A :=
  step.reverse.checked

mutual

/-- Every typing judgment is witnessed by an intrinsic lexical tree with
    the original written term and type. -/
theorem termDerivation_exists : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, HasTerm Γ a A → Nonempty (TermDerivation Γ a A)
  | _, _, _, _, .var address formed => ⟨.var address formed⟩
  | _, _, _, _, .lambda domain codomain body =>
    let ⟨body⟩ := termDerivation_exists body
    ⟨.lambda domain codomain body⟩
  | _, _, _, _, .apply domain codomain function argument =>
    let ⟨function⟩ := termDerivation_exists function
    let ⟨argument⟩ := termDerivation_exists argument
    ⟨.apply domain codomain function argument⟩
  | _, _, _, _, .pair domain codomain first next =>
    let ⟨first⟩ := termDerivation_exists first
    let ⟨next⟩ := termDerivation_exists next
    ⟨.pair domain codomain first next⟩
  | _, _, _, _, .sigmaElim domain codomain motive method principal =>
    let ⟨method⟩ := termDerivation_exists method
    let ⟨principal⟩ := termDerivation_exists principal
    ⟨.sigmaElim domain codomain motive method principal⟩
  | _, _, _, _, .refl domain point =>
    let ⟨point⟩ := termDerivation_exists point
    ⟨.refl domain point⟩
  | _, _, _, _, .j domain motive method first next path =>
    let ⟨method⟩ := termDerivation_exists method
    let ⟨first⟩ := termDerivation_exists first
    let ⟨next⟩ := termDerivation_exists next
    let ⟨path⟩ := termDerivation_exists path
    ⟨.j domain motive method first next path⟩
  | _, _, _, _, .piCode domain body =>
    let ⟨domain⟩ := termDerivation_exists domain
    let ⟨body⟩ := termDerivation_exists body
    ⟨.piCode domain body⟩
  | _, _, _, _, .sigmaCode domain body =>
    let ⟨domain⟩ := termDerivation_exists domain
    let ⟨body⟩ := termDerivation_exists body
    ⟨.sigmaCode domain body⟩
  | _, _, _, _, .identityCode domain first next =>
    let ⟨domain⟩ := termDerivation_exists domain
    let ⟨first⟩ := termDerivation_exists first
    let ⟨next⟩ := termDerivation_exists next
    ⟨.identityCode domain first next⟩
  | _, _, _, _, .ua formed declaration => ⟨.ua formed declaration⟩
  | _, _, _, _, .substitute body map =>
    let ⟨body⟩ := termDerivation_exists body
    let ⟨map⟩ := termTuple_exists map
    ⟨.substitute body map⟩
  | _, _, _, _, .convert body conversion =>
    let ⟨body⟩ := termDerivation_exists body
    ⟨.convert body conversion⟩
termination_by structural _ _ _ _ term => term

/-- Every typed substitution is witnessed by an intrinsic term tuple. -/
theorem termTuple_exists : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : HoTTRaw.Sub n m},
    TypedSubstitution Γ Δ map → Nonempty (TermTuple Γ Δ map)
  | _, _, _, _, _, .identity formed => ⟨.identity formed⟩
  | _, _, _, _, _, .project domain => ⟨.project domain⟩
  | _, _, _, _, _, .empty formed => ⟨.empty formed⟩
  | _, _, _, _, _, .compose first next =>
    let ⟨first⟩ := termTuple_exists first
    let ⟨next⟩ := termTuple_exists next
    ⟨.compose first next⟩
  | _, _, _, _, _, .pair type map value =>
    let ⟨map⟩ := termTuple_exists map
    let ⟨value⟩ := termDerivation_exists value
    ⟨.pair type map value⟩
termination_by structural _ _ _ _ _ map => map

end

namespace ConvertedQuotient

theorem TermEquation.checked {first next : TermJudgment Γ} (step : TermEquation first next) :
    TermEquality Γ first.2.1 next.2.1 first.1 := by
  induction step with
  | compute same => exact same.checked
  | convert tree _ => exact .refl tree.typed
  | symm step same => exact same.symm.convert step.types
  | trans step _ first second => exact first.trans (second.convert step.types.symm)
  | substitute tuple _ same => exact same.substitute tuple.typed

theorem ProofEquation.checked {first next : ProofJudgment Γ} (step : ProofEquation first next) :
    TermEquality Γ first.2.1 next.2.1 first.1 :=
  step.reverse.checked

open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental (Judgment classOf judgmentClass judgmentClass_eq_iff pullJudgment)

/-- Read the actual term coordinate and its actual written type into the
    typed judgmental context category. -/
def readTerm {Γ : TelescopeContext} : TermClass Γ.written → Judgment Γ :=
  Quotient.lift (fun tree => judgmentClass ⟨⟨tree.1, tree.2.2.typed.type_formed⟩, ⟨tree.2.1, tree.2.2.typed⟩⟩)
    (fun _ _ step => judgmentClass_eq_iff.mpr ⟨TermEquation.types step, TermEquation.checked step⟩)

/-- The sequent quotient has the same readback at its original proof term. -/
def readProof {Γ : TelescopeContext} : ProofClass Γ.written → Judgment Γ :=
  Quotient.lift (fun tree => judgmentClass ⟨⟨tree.1, tree.2.2.read.type_formed⟩, ⟨tree.2.1, tree.2.2.read⟩⟩)
    (fun _ _ step => judgmentClass_eq_iff.mpr ⟨ProofEquation.types step, ProofEquation.checked step⟩)

theorem compile_reads {Γ : TelescopeContext} (entry : TermClass Γ.written) :
    readProof (Γ := Γ) (compile entry) = readTerm (Γ := Γ) entry :=
  Quotient.inductionOn entry (fun _ => rfl)

theorem reverse_reads {Γ : TelescopeContext} (entry : ProofClass Γ.written) :
    readTerm (Γ := Γ) (reverse entry) = readProof (Γ := Γ) entry :=
  Quotient.inductionOn entry (fun _ => rfl)

theorem readTerm_surjective (Γ : TelescopeContext) : Function.Surjective (@readTerm Γ) := by
  intro entry
  induction entry using Quotient.inductionOn with
  | _ written =>
    obtain ⟨tree⟩ := termDerivation_exists written.2.property
    exact ⟨Quotient.mk _ (writtenTerm tree), rfl⟩

theorem readProof_surjective (Γ : TelescopeContext) : Function.Surjective (@readProof Γ) := by
  intro entry
  obtain ⟨term, same⟩ := readTerm_surjective Γ entry
  exact ⟨compile term, (compile_reads term).trans same⟩

theorem readTerm_substitute {Γ Δ : TelescopeContext} {map : HoTTRaw.Sub Γ.size Δ.size}
    (entry : TermClass Γ.written) (tuple : TermTuple Γ.written Δ.written map) :
    readTerm (Γ := Δ) (substituteTerm entry (Quotient.mk _ tuple)) =
      pullJudgment (readTerm (Γ := Γ) entry) (classOf ⟨map, tuple.typed⟩) :=
  Quotient.inductionOn entry (fun _ => rfl)

theorem readProof_substitute {Γ Δ : TelescopeContext} {map : HoTTRaw.Sub Γ.size Δ.size}
    (entry : ProofClass Γ.written) (tuple : SubstitutionProof Γ.written Δ.written map) :
    readProof (Γ := Δ) (substituteProof entry (Quotient.mk _ tuple)) =
      pullJudgment (readProof (Γ := Γ) entry) (classOf ⟨map, tuple.read⟩) :=
  Quotient.inductionOn entry (fun _ => rfl)

end ConvertedQuotient
end SyntacticCwF.HoTTSequent
