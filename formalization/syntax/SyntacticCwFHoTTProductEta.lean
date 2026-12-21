import SyntacticCwFHoTTRawEquality
import SyntacticCwFHoTTSequentStructuralTranslation

namespace SyntacticCwF.HoTTProductEta

open HoTTJudgments
open HoTTSequent (Proof StructuralProofEq TermDerivation projection formed_context)
open HoTTRaw (Ty Term signature)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n}

/-- The dependent codomain in the expanded application reindexes along
    the actual lifted projection past the newest argument. -/
abbrev liftedCodomain (B : Ty (n+1)) : Ty (n+2) := B.substitute (projection n).lift

theorem product_project (A : Ty n) (B : Ty (n+1)) :
    (HoTTRaw.pi A B).substitute (projection n) = HoTTRaw.pi (weaken A) (liftedCodomain B) :=
  (HoTTRaw.substitute_pi (projection n) A B).trans
    (congrArg (fun domain => HoTTRaw.pi domain (liftedCodomain B)) (substitute_projection A))

theorem liftedCodomain_formed {A : Ty n} {B : Ty (n+1)}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
    Formed ((Γ.snoc A).snoc (weaken A)) (liftedCodomain B) := by
  have extended := WellFormed.snoc (formed_context domain) domain
  have lifted := (TypedSubstitution.project domain).lift extended domain
  rw [substitute_projection] at lifted
  exact codomain.substitute lifted

/-- Applying the weakened function to the newest variable reads literally
    in the original dependent codomain. -/
theorem etaBody_result (B : Ty (n+1)) :
    (liftedCodomain B).substitute (Substitution.termSection (newest n)) = B :=
  (Expr.substitute_comp (projection n).lift (Substitution.termSection (newest n)) B).trans
    ((congrArg (fun map => B.substitute map) Substitution.lift_projection_section).trans B.substitute_identity)

def etaBody (A : Ty n) (B : Ty (n+1)) (f : Term n) : Term (n+1) :=
  HoTTRaw.apply (weaken A) (liftedCodomain B) (weaken f) (newest n)

/-- The actual application in the fresh argument context is a term of B. -/
theorem etaBody_typed {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : HasTerm Γ f (HoTTRaw.pi A B)) : HasTerm (Γ.snoc A) (etaBody A B f) B := by
  have projected := function.substitute (.project domain)
  have functionAt : HasTerm (Γ.snoc A) (weaken f) (HoTTRaw.pi (weaken A) (liftedCodomain B)) := by
    rw [substitute_projection f, product_project] at projected
    exact projected
  have variableAt : HasTerm (Γ.snoc A) (newest n) (weaken A) := .var 0 (.snoc (formed_context domain) domain)
  have result := HasTerm.apply (domain.weaken domain) (liftedCodomain_formed domain codomain) functionAt variableAt
  rw [etaBody_result] at result
  exact result

/-- Form the written product eta expansion with the original product type. -/
theorem etaExpansion_typed {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : HasTerm Γ f (HoTTRaw.pi A B)) :
    HasTerm Γ (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) :=
  .lambda domain codomain (etaBody_typed domain codomain function)

/-- Both ends of the raw eta equation have the same explicitly checked type. -/
theorem etaEquation_checked {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : HasTerm Γ f (HoTTRaw.pi A B)) :
    HoTTRaw.Equation f (HoTTRaw.etaExpansion A B f) ∧
    HasTerm Γ f (HoTTRaw.pi A B) ∧ HasTerm Γ (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) :=
  ⟨.eta A B f, function, etaExpansion_typed domain codomain function⟩

theorem etaEquality {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : HasTerm Γ f (HoTTRaw.pi A B)) :
    TermEquality Γ f (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) :=
  .eta function (etaExpansion_typed domain codomain function)

/-- The weakened proof is the actual structural substitution of the
    function tree along the projection. -/
def weakenedFunctionProof {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (function : Proof Γ f (HoTTRaw.pi A B)) :
    Proof (Γ.snoc A) (weaken f) (HoTTRaw.pi (weaken A) (liftedCodomain B)) :=
  (function.substitute (.project domain)).relabel (substitute_projection f) (product_project A B)

/-- The expanded body is a sequent product head applied by its actual
    section cut to the existing weakened function proof. -/
def etaBodyProof {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : Proof Γ f (HoTTRaw.pi A B)) :
    Proof (Γ.snoc A) (etaBody A B f) B :=
  let extended := WellFormed.snoc (formed_context domain) domain
  (Proof.productEliminate extended (domain.weaken domain) (liftedCodomain_formed domain codomain)
    (weakenedFunctionProof domain function) (.var 0 extended)).relabel rfl (etaBody_result B)

/-- Eta expands a sequent proof by abstraction over the newest variable
    and the checked head/section cut for the body. -/
def etaSequent {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : Proof Γ f (HoTTRaw.pi A B)) :
    Proof Γ (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) :=
  .lambda domain codomain (etaBodyProof domain codomain function)

/-- The local eta construction respects the explicit structural
    congruence through projection, cut and abstraction. -/
theorem etaSequent_structural {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) {first next : Proof Γ f (HoTTRaw.pi A B)}
    (same : StructuralProofEq first next) :
    StructuralProofEq (etaSequent domain codomain first) (etaSequent domain codomain next) := by
  let extended := WellFormed.snoc (formed_context domain) domain
  let AAt := domain.weaken domain
  let BAt := liftedCodomain_formed domain codomain
  let fresh : Proof (Γ.snoc A) (newest n) (weaken A) := .var 0 extended
  have weak : StructuralProofEq (weakenedFunctionProof domain first) (weakenedFunctionProof domain next) :=
    (StructuralProofEq.substitute same (.refl (.project domain))).relabel (substitute_projection f) (product_project A B)
  have cut := StructuralProofEq.cut extended (.pi AAt BAt) (.refl (.piHead extended AAt BAt fresh)) weak
  have body : StructuralProofEq (etaBodyProof domain codomain first) (etaBodyProof domain codomain next) :=
    ((cut.relabel (HoTTSequent.piHead_cut_term (weaken A) (liftedCodomain B) (newest n) (weaken f))
      (HoTTSequent.piHead_cut_result (liftedCodomain B) (newest n) (weaken f))).relabel rfl (etaBody_result B))
  exact .lambda domain codomain body

private def relabelDerivation {a b : Term n} {A B : Ty n} (termRead : a = b) (typeRead : A = B)
    (tree : TermDerivation Γ a A) : TermDerivation Γ b B := by
  cases termRead
  cases typeRead
  exact tree

private theorem compile_relabelDerivation {a b : Term n} {A B : Ty n} (termRead : a = b) (typeRead : A = B)
    (tree : TermDerivation Γ a A) : (relabelDerivation termRead typeRead tree).compile = tree.compile.relabel termRead typeRead := by
  cases termRead
  cases typeRead
  rfl

private def weakenedFunctionDerivation {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (function : TermDerivation Γ f (HoTTRaw.pi A B)) :
    TermDerivation (Γ.snoc A) (weaken f) (HoTTRaw.pi (weaken A) (liftedCodomain B)) :=
  relabelDerivation (substitute_projection f) (product_project A B) (function.substitute (.project domain))

private theorem weakenedFunctionDerivation_compile {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (function : TermDerivation Γ f (HoTTRaw.pi A B)) :
    (weakenedFunctionDerivation domain function).compile = weakenedFunctionProof domain function.compile := by
  unfold weakenedFunctionDerivation weakenedFunctionProof
  rw [compile_relabelDerivation]
  rfl

/-- The intrinsic term rule tree of eta uses a lifted product application
    followed by the original abstraction. -/
def etaTermDerivation {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B)) :
    TermDerivation Γ (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) :=
  let extended := WellFormed.snoc (formed_context domain) domain
  let body := TermDerivation.apply (domain.weaken domain) (liftedCodomain_formed domain codomain)
    (weakenedFunctionDerivation domain function) (.var 0 extended)
  .lambda domain codomain (relabelDerivation rfl (etaBody_result B) body)

/-- The constructive compiler sends this term rule tree to the actual
    sequent expansion, including its precise lifted projection and cut. -/
theorem etaTermDerivation_compile {A : Ty n} {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B)) :
    (etaTermDerivation domain codomain function).compile = etaSequent domain codomain function.compile := by
  let extended := WellFormed.snoc (formed_context domain) domain
  let AAt := domain.weaken domain
  let BAt := liftedCodomain_formed domain codomain
  let body := TermDerivation.apply AAt BAt (weakenedFunctionDerivation domain function) (.var 0 extended)
  change Proof.lambda domain codomain (relabelDerivation rfl (etaBody_result B) body).compile = _
  rw [compile_relabelDerivation]
  change Proof.lambda domain codomain
    ((Proof.productEliminate extended AAt BAt (weakenedFunctionDerivation domain function).compile (.var 0 extended)).relabel
      rfl (etaBody_result B)) = _
  rw [weakenedFunctionDerivation_compile]
  rfl

end SyntacticCwF.HoTTProductEta
