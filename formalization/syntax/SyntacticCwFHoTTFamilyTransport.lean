import SyntacticCwFHoTTDependentIdentity

namespace SyntacticCwF.HoTTJudgments.FamilyTransport

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Kind Substitution)
open DependentIdentity (substitute_apply substitute_lambda)

variable {n m : Nat}

abbrev leftVar := DependentIdentity.leftCode
abbrev rightVar := DependentIdentity.rightCode
abbrev proofVar := DependentIdentity.codeProof

/-- The original base is the common prefix of the two endpoints. -/
def baseProjection (n : Nat) : Sub n (n+3) :=
  ((Substitution.projection n).thenDo (Substitution.projection (n+1))).thenDo (Substitution.projection (n+2))

def left (n : Nat) : Sub (n+1) (n+3) := (baseProjection n).snoc (leftVar n)
def right (n : Nat) : Sub (n+1) (n+3) := (baseProjection n).snoc (rightVar n)

def atTerm (B : Ty (n+1)) (value : Term n) : Ty n := B.substitute (Substitution.termSection value)

def motive (B : Ty (n+1)) : Ty (n+3) :=
  HoTTRaw.pi (B.substitute (left n)) (weaken (B.substitute (right n)))

def copy (B : Ty n) : Term n :=
  HoTTRaw.lambda B (weaken B) (newest n)

def transportFunction (A : Ty n) (B : Ty (n+1)) (first next proof : Term n) : Term n :=
  HoTTRaw.j A (motive B) (copy B) first next proof

def transport (A : Ty n) (B : Ty (n+1)) (first next proof value : Term n) : Term n :=
  HoTTRaw.apply (atTerm B first) (weaken (atTerm B next)) (transportFunction A B first next proof) value

private theorem left_at (first next proof : Term n) :
    (left n).thenDo (identityArguments first next proof) = Substitution.termSection first :=
  funext fun address => Fin.cases rfl (fun _ => rfl) address

private theorem right_at (first next proof : Term n) :
    (right n).thenDo (identityArguments first next proof) = Substitution.termSection next :=
  funext fun address => Fin.cases rfl (fun _ => rfl) address

private theorem left_diag (A : Ty n) : (left n).thenDo (HoTTRaw.identityDiagonal A) = Expr.var :=
  funext fun address => Fin.cases rfl (fun _ => rfl) address

private theorem right_diag (A : Ty n) : (right n).thenDo (HoTTRaw.identityDiagonal A) = Expr.var :=
  funext fun address => Fin.cases rfl (fun _ => rfl) address

theorem motive_at (B : Ty (n+1)) (first next proof : Term n) :
    (motive B).substitute (identityArguments first next proof) =
      HoTTRaw.pi (atTerm B first) (weaken (atTerm B next)) := by
  rw [motive, HoTTRaw.substitute_pi]
  rw [show (identityArguments first next proof).under 1 = (identityArguments first next proof).lift from rfl,
    HoTTRaw.weaken_lift]
  simp only [Expr.substitute_comp, left_at, right_at, atTerm]

theorem motive_diagonal (A : Ty n) (B : Ty (n+1)) :
    (motive B).substitute (HoTTRaw.identityDiagonal A) = HoTTRaw.pi B (weaken B) := by
  rw [motive, HoTTRaw.substitute_pi]
  rw [show (HoTTRaw.identityDiagonal A).under 1 = (HoTTRaw.identityDiagonal A).lift from rfl,
    HoTTRaw.weaken_lift]
  simp only [Expr.substitute_comp, left_diag, right_diag, Expr.substitute_identity]

theorem atTerm_substitute (B : Ty (n+1)) (map : Sub n m) (value : Term n) :
    (atTerm B value).substitute map = atTerm (B.substitute map.lift) (value.substitute map) := by
  unfold atTerm
  rw [Expr.substitute_comp, Expr.substitute_comp]
  apply congrArg (fun f => B.substitute f)
  funext address
  refine Fin.cases rfl ?_ address
  intro earlier
  exact (HoTTRaw.weaken_termSection (map earlier) (value.substitute map)).symm

theorem fibre_over (B : Ty (n+1)) (map : Sub n m) (value : Term m) :
    atTerm (B.substitute map.lift) value = B.substitute (map.snoc value) := by
  unfold atTerm
  rw [Expr.substitute_comp]
  apply congrArg (fun f => B.substitute f)
  funext address
  refine Fin.cases rfl ?_ address
  intro earlier
  exact HoTTRaw.weaken_termSection (map earlier) value

theorem prefix_renamed {sort : Kind} (E : Expr signature n sort) :
    E.substitute (baseProjection n) = weaken (weaken (weaken E)) := by
  unfold baseProjection
  rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection, substitute_projection]

private theorem endpoint_exchange (map : Sub n m) {e : Term (n+3)} {e' : Term (m+3)}
    (readEndpoint : e.substitute (map.under 3) = e') :
    ((baseProjection n).snoc e).thenDo (map.under 3) = map.lift.thenDo ((baseProjection m).snoc e') := by
  funext address
  refine Fin.cases readEndpoint ?_ address
  intro earlier
  change weaken (weaken (weaken (map earlier))) = (weaken (map earlier)).substitute ((baseProjection m).snoc e')
  exact (prefix_renamed (map earlier)).symm.trans (weaken_snoc (map earlier) (baseProjection m) e').symm

theorem left_exchange (map : Sub n m) :
    (left n).thenDo (map.under 3) = map.lift.thenDo (left m) :=
  endpoint_exchange map (e := leftVar n) (e' := leftVar m) rfl

theorem right_exchange (map : Sub n m) :
    (right n).thenDo (map.under 3) = map.lift.thenDo (right m) :=
  endpoint_exchange map (e := rightVar n) (e' := rightVar m) rfl

theorem motive_substitute (B : Ty (n+1)) (map : Sub n m) :
    (motive B).substitute (map.under 3) = motive (B.substitute map.lift) := by
  unfold motive
  rw [HoTTRaw.substitute_pi]
  rw [show (map.under 3).under 1 = (map.under 3).lift from rfl, HoTTRaw.weaken_lift]
  simp only [Expr.substitute_comp, left_exchange, right_exchange]

theorem copy_substitute (B : Ty n) (map : Sub n m) : (copy B).substitute map = copy (B.substitute map) := by
  rw [copy, substitute_lambda, HoTTRaw.weaken_lift]
  rfl

/-- The written transport commutes literally with arbitrary
    simultaneous substitution into its ambient parameters. -/
theorem transport_substitute (A : Ty n) (B : Ty (n+1)) (map : Sub n m) (first next proof value : Term n) :
    (transport A B first next proof value).substitute map =
      transport (A.substitute map) (B.substitute map.lift) (first.substitute map) (next.substitute map)
        (proof.substitute map) (value.substitute map) := by
  unfold transport transportFunction
  rw [substitute_apply, HoTTRaw.weaken_lift, atTerm_substitute, atTerm_substitute, HoTTRaw.substitute_j,
    motive_substitute, copy_substitute]
  rfl

section Typed

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)

include base formed in
theorem prefix_typed : TypedSubstitution Γ (identityContext Γ A) (baseProjection n) :=
  ((TypedSubstitution.project formed).compose (.project (formed.weaken formed))).compose
    (.project (identityHypothesis_formed base formed))

include base formed in
theorem endpoint_values :
    HasTerm (identityContext Γ A) (leftVar n) (A.substitute (baseProjection n)) ∧
      HasTerm (identityContext Γ A) (rightVar n) (A.substitute (baseProjection n)) ∧
      HasTerm (identityContext Γ A) (proofVar n)
        (HoTTRaw.identity (A.substitute (baseProjection n)) (leftVar n) (rightVar n)) := by
  let context := identityContext_formed base formed
  rw [prefix_renamed]
  refine ⟨.var _ context, .var _ context, ?_⟩
  have proof : HasTerm (identityContext Γ A) (proofVar n) (weaken (identityHypothesis A)) := .var _ context
  rw [identityHypothesis, weaken_identityType] at proof
  exact proof

include base formed in
theorem endpoint_tuples :
    TypedSubstitution (Γ.snoc A) (identityContext Γ A) (left n) ∧
      TypedSubstitution (Γ.snoc A) (identityContext Γ A) (right n) :=
  let values := endpoint_values base formed
  ⟨(prefix_typed base formed).pair formed values.1, (prefix_typed base formed).pair formed values.2.1⟩

include base formed family in
theorem motive_formed : Formed (identityContext Γ A) (motive B) :=
  let arguments := endpoint_tuples base formed
  let first := family.substitute arguments.1
  .pi first ((family.substitute arguments.2).weaken first)

theorem copy_typed {Δ : Context n} {C : Ty n} (ok : WellFormed Δ) (type : Formed Δ C) :
    HasTerm Δ (copy C) (HoTTRaw.pi C (weaken C)) :=
  .lambda type (type.weaken type) (.var _ (.snoc ok type))

include base formed family in
theorem method_typed :
    HasTerm (Γ.snoc A) (copy B) ((motive B).substitute (HoTTRaw.identityDiagonal A)) := by
  rw [motive_diagonal]
  exact copy_typed (.snoc base formed) family

include base formed family in
theorem atTerm_formed {value : Term n} (valueAt : HasTerm Γ value A) :
    Formed Γ (atTerm B value) :=
  family.substitute (TypedSubstitution.termSection base formed valueAt)

include base formed family in
theorem function_typed {first next proof : Term n}
    (firstAt : HasTerm Γ first A) (nextAt : HasTerm Γ next A)
    (proofAt : HasTerm Γ proof (HoTTRaw.identity A first next)) :
    HasTerm Γ (transportFunction A B first next proof)
      (HoTTRaw.pi (atTerm B first) (weaken (atTerm B next))) := by
  rw [← motive_at B first next proof]
  exact .j formed (motive_formed base formed family) (method_typed base formed family) firstAt nextAt proofAt

include base formed family in
theorem typed {first next proof value : Term n}
    (firstAt : HasTerm Γ first A) (nextAt : HasTerm Γ next A)
    (proofAt : HasTerm Γ proof (HoTTRaw.identity A first next))
    (valueAt : HasTerm Γ value (atTerm B first)) :
    HasTerm Γ (transport A B first next proof value) (atTerm B next) := by
  let domain := atTerm_formed base formed family firstAt
  rw [← HoTTRaw.weaken_termSection (atTerm B next) value]
  exact .apply domain ((atTerm_formed base formed family nextAt).weaken domain)
    (function_typed base formed family firstAt nextAt proofAt) valueAt

include base formed family in
theorem beta {a value : Term n} (atA : HasTerm Γ a A) (atValue : HasTerm Γ value (atTerm B a)) :
    TermEquality Γ (transport A B a a (HoTTRaw.refl A a) value) value (atTerm B a) := by
  let domain := atTerm_formed base formed family atA
  let codomain := domain.weaken domain
  have head := j_beta base formed (motive_formed base formed family) (method_typed base formed family) atA
  rw [motive_at, copy_substitute] at head
  have applyHead := TermEquality.applyFunction domain codomain head.equality atValue
  have last := pi_beta base domain codomain (.var 0 (.snoc base domain)) atValue
  rw [HoTTRaw.weaken_termSection] at applyHead last
  exact applyHead.trans last.equality

end Typed
end SyntacticCwF.HoTTJudgments.FamilyTransport
