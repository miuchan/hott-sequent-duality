import SyntacticCwFHoTTSequentSyntax

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Substitution)

/-- Every term equation has two derivably typed endpoints at the written common type. -/
theorem TermEquality.endpoints : ∀ {n} {Γ : Context n} {a b : Term n} {A : Ty n},
    TermEquality Γ a b A → HasTerm Γ a A ∧ HasTerm Γ b A
  | _, _, _, _, _, .refl typed => ⟨typed, typed⟩
  | _, _, _, _, _, .symm equation => ⟨equation.endpoints.2, equation.endpoints.1⟩
  | _, _, _, _, _, .trans first next => ⟨first.endpoints.1, next.endpoints.2⟩
  | _, _, _, _, _, .substitute equation map => ⟨equation.endpoints.1.substitute map, equation.endpoints.2.substitute map⟩
  | _, _, _, _, _, .convert equation same => ⟨equation.endpoints.1.convert same, equation.endpoints.2.convert same⟩
  | _, _, _, _, _, .congruentSubstitute formed typed first next coordinates =>
    ⟨typed.substitute first, (typed.substitute next).convert (.symm (.congruentSubstitute formed first next coordinates))⟩
  | _, _, _, _, _, .beta _ original contracted => ⟨original, contracted⟩
  | _, _, _, _, _, .eta original expanded => ⟨original, expanded⟩
  | _, _, _, _, _, .lambdaCongr domain codomain bodies =>
    ⟨.lambda domain codomain bodies.endpoints.1, .lambda domain codomain bodies.endpoints.2⟩
  | _, _, _, _, _, .applyFunction domain codomain functions argument =>
    ⟨.apply domain codomain functions.endpoints.1 argument, .apply domain codomain functions.endpoints.2 argument⟩
  | _, _, _, _, _, .applicationCongr _ _ _ _ first next => ⟨first, next⟩
  | _, _, _, _, _, .reflexivityCongr _ _ first next => ⟨first, next⟩
  | _, _, _, _, _, .piCodeCongr domains bodies next =>
    ⟨.piCode domains.endpoints.1 bodies.endpoints.1, .piCode domains.endpoints.2 next⟩
  | _, _, _, _, _, .sigmaCodeCongr domains bodies next =>
    ⟨.sigmaCode domains.endpoints.1 bodies.endpoints.1, .sigmaCode domains.endpoints.2 next⟩
  | _, _, _, _, _, .sumMethodCongr domain codomain motive methods principal =>
    ⟨.sigmaElim domain codomain motive methods.endpoints.1 principal,
      .sigmaElim domain codomain motive methods.endpoints.2 principal⟩
  | _, _, _, _, _, .identityMethodCongr domain motive methods first next path =>
    ⟨.j domain motive methods.endpoints.1 first next path, .j domain motive methods.endpoints.2 first next path⟩
termination_by structural _ _ _ _ _ equation => equation

/-- Both sides of conversion remain formed, including dependent identity
    types whose endpoints have computed by a typed beta equation. -/
theorem TypeEquality.endpoints : ∀ {n} {Γ : Context n} {A B : Ty n}, TypeEquality Γ A B → Formed Γ A ∧ Formed Γ B
  | _, _, _, _, .refl formed => ⟨formed, formed⟩
  | _, _, _, _, .symm equation => ⟨equation.endpoints.2, equation.endpoints.1⟩
  | _, _, _, _, .trans first next => ⟨first.endpoints.1, next.endpoints.2⟩
  | _, _, _, _, .substitute equation map => ⟨equation.endpoints.1.substitute map, equation.endpoints.2.substitute map⟩
  | _, _, _, _, .congruentSubstitute formed first next _ => ⟨formed.substitute first, formed.substitute next⟩
  | _, _, _, _, .decodePi a b => ⟨.decode (.piCode a b), .pi (.decode a) (.decode b)⟩
  | _, _, _, _, .decodeSigma a b => ⟨.decode (.sigmaCode a b), .sigma (.decode a) (.decode b)⟩
  | _, _, _, _, .decodeIdentity code a b => ⟨.decode (.identityCode code a b), .identity (.decode code) a b⟩
  | _, _, _, _, .piCongr domains bodies next => ⟨.pi domains.endpoints.1 bodies.endpoints.1, .pi domains.endpoints.2 next⟩
  | _, _, _, _, .sigmaCongr domains bodies next => ⟨.sigma domains.endpoints.1 bodies.endpoints.1, .sigma domains.endpoints.2 next⟩
  | _, _, _, _, .decodeCongr codes => ⟨.decode codes.endpoints.1, .decode codes.endpoints.2⟩
  | _, _, _, _, .identityCongr carriers first next =>
    ⟨.identity carriers.endpoints.1 first.endpoints.1 next.endpoints.1,
      .identity carriers.endpoints.2 (first.endpoints.2.convert carriers) (next.endpoints.2.convert carriers)⟩
  | _, _, _, _, .identityLeft type written b =>
    ⟨.identity type written.endpoints.1 b, .identity type written.endpoints.2 b⟩
  | _, _, _, _, .identityRight type written a =>
    ⟨.identity type a written.endpoints.1, .identity type a written.endpoints.2⟩
termination_by structural _ _ _ _ equation => equation

/-- Regularity for the full current typing derivation. The result of each
    eliminator is formed by its actual typed motive substitution. -/
theorem HasTerm.type_formed : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, HasTerm Γ a A → Formed Γ A
  | _, _, _, _, .var address base => lookup_formed base address
  | _, _, _, _, .lambda domain codomain _ => .pi domain codomain
  | _, _, _, _, .apply domain codomain _ argument =>
    codomain.substitute (TypedSubstitution.termSection (HoTTSequent.formed_context domain) domain argument)
  | _, _, _, _, .pair domain codomain _ _ => .sigma domain codomain
  | _, _, _, _, .sigmaElim domain codomain motive _ principal =>
    motive.substitute (TypedSubstitution.termSection (HoTTSequent.formed_context domain) (.sigma domain codomain) principal)
  | _, _, _, _, .refl formed value => .identity formed value value
  | _, _, _, _, .j formed motive _ first next path =>
    identityMotive_formed (HoTTSequent.formed_context formed) formed motive first next path
  | _, _, _, _, .piCode a _ => .universeForm (HoTTSequent.term_context a)
  | _, _, _, _, .sigmaCode a _ => .universeForm (HoTTSequent.term_context a)
  | _, _, _, _, .identityCode a _ _ => .universeForm (HoTTSequent.term_context a)
  | _, _, _, _, .ua base declaration => declaration.substitute (.empty base)
  | _, _, _, _, .substitute a map => a.type_formed.substitute map
  | _, _, _, _, .convert _ equality => equality.endpoints.2
termination_by structural _ _ _ _ typed => typed

end SyntacticCwF.HoTTJudgments
