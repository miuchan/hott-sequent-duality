import SyntacticCwFHoTTTypedIdentity

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m : Nat}

private theorem substitute_pair (A : Ty n) (B : Ty (n+1)) (first next : Term n) (map : Sub n m) :
    (HoTTRaw.pair A B first next).substitute map =
      HoTTRaw.pair (A.substitute map) (B.substitute map.lift) (first.substitute map) (next.substitute map) :=
  RawBinders.Arguments.substitute_node (S := signature) .pair
    (.cons A (.cons B (.cons first (.cons next .nil)))) map

/-- Substituting a pair's two components into the sum motive map gives the
    section naming the actual annotated pair. -/
theorem sumBranchMap_arguments (A : Ty n) (B : Ty (n+1)) (first next : Term n) :
    (sumBranchMap A B).thenDo (sumArguments first next) = Substitution.termSection (HoTTRaw.pair A B first next) := by
  let old : Sub n (n+2) := (Substitution.projection n).thenDo (Substitution.projection (n+1))
  let args := sumArguments first next
  have oldArgs : old.thenDo args = Expr.var := rfl
  have liftedArgs : old.lift.thenDo args.lift = Expr.var :=
    (Substitution.lift_thenDo old args).symm.trans ((congrArg Substitution.lift oldArgs).trans Substitution.lift_identity)
  funext address
  refine Fin.cases ?_ (fun _ => rfl) address
  change (HoTTRaw.pair (A.substitute old) (B.substitute old.lift) (.var (0 : Fin (n+1)).succ) (.var 0)).substitute args =
    HoTTRaw.pair A B first next
  rw [substitute_pair, Expr.substitute_comp, Expr.substitute_comp, oldArgs, liftedArgs, Expr.substitute_identity,
    Expr.substitute_identity]
  rfl

/-- A principal computation whose original and contracted terms have
    the same actual result type in the written context. -/
structure TypedPrincipalBeta (Γ : Context n) (source target : Term n) (A : Ty n) : Prop where
  step : PrincipalBeta source target
  original : HasTerm Γ source A
  contracted : HasTerm Γ target A

theorem TypedPrincipalBeta.equality {Γ : Context n} {source target : Term n} {A : Ty n}
    (computed : TypedPrincipalBeta Γ source target A) : TermEquality Γ source target A :=
  .beta computed.step computed.original computed.contracted

theorem pi_beta {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (bodyAt : HasTerm (Γ.snoc A) body B) (aAt : HasTerm Γ a A) :
    TypedPrincipalBeta Γ (HoTTRaw.apply A B (HoTTRaw.lambda A B body) a) (body.substitute (Substitution.termSection a))
      (B.substitute (Substitution.termSection a)) :=
  ⟨.pi A B body a, .apply domain codomain (.lambda domain codomain bodyAt) aAt,
    bodyAt.substitute (TypedSubstitution.termSection base domain aAt)⟩

theorem sigma_beta {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (branchAt : HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (aAt : HasTerm Γ a A) (bAt : HasTerm Γ b (B.substitute (Substitution.termSection a))) :
    TypedPrincipalBeta Γ (HoTTRaw.sigmaElim A B C branch (HoTTRaw.pair A B a b)) (branch.substitute (sumArguments a b))
      (C.substitute (Substitution.termSection (HoTTRaw.pair A B a b))) := by
  refine ⟨.sigma A B C branch a b, .sigmaElim domain codomain motive branchAt (.pair domain codomain aAt bAt), ?_⟩
  have typed : TypedSubstitution ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    (TypedSubstitution.termSection base domain aAt).pair codomain bAt
  have result := branchAt.substitute typed
  rw [Expr.substitute_comp, sumBranchMap_arguments] at result
  exact result

theorem j_beta {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (aAt : HasTerm Γ a A) :
    TypedPrincipalBeta Γ (HoTTRaw.j A C branch a a (HoTTRaw.refl A a)) (branch.substitute (Substitution.termSection a))
      (C.substitute (identityArguments a a (HoTTRaw.refl A a))) :=
  let typed := j_beta_typed base formed motive branchAt aAt
  ⟨.j A C branch a, typed.1, typed.2⟩

end SyntacticCwF.HoTTJudgments
