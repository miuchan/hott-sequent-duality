import SyntacticCwFHoTTSequentStructuralReverse

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

variable {n m k : Nat} {Γ : Context n} {Δ : Context m}

private theorem substitution_assoc (first : Sub n m) (next : Sub m k) (last : Sub k l) :
    (first.thenDo next).thenDo last = first.thenDo (next.thenDo last) :=
  funext fun i => Expr.substitute_comp next last (first i)

/-- Reindexing all the arguments of the actual identity motive is the
    lifted substitution on its original three-variable context. -/
theorem identityArguments_exchange (a b p : Term n) (map : Sub n m) :
    (identityArguments a b p).thenDo map =
      (map.under 3).thenDo (identityArguments (a.substitute map) (b.substitute map) (p.substitute map)) := by
  rw [← identityArguments_section, substitution_assoc, Substitution.section_exchange,
    ← substitution_assoc, ← HoTTRaw.identityEndpoints_exchange, substitution_assoc, identityArguments_section]

theorem identityResult_substitute (C : Ty (n+3)) (a b p : Term n) (map : Sub n m) :
    (C.substitute (identityArguments a b p)).substitute map =
    (C.substitute (map.under 3)).substitute (identityArguments (a.substitute map) (b.substitute map) (p.substitute map)) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, identityArguments_exchange]

/-- The typed lexical sum eliminator after separate reindexing of its
    actual dependent components, motive, and two-variable branch. -/
def TermDerivation.sigmaElimReindexed {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n} {map : Sub n m}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (principal : TermDerivation Γ p (HoTTRaw.sigma A B)) (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    TermDerivation Δ
      (HoTTRaw.sigmaElim (A.substitute map) (B.substitute map.lift) (C.substitute map.lift) (branch.substitute (map.under 2))
        (p.substitute map))
      ((C.substitute map.lift).substitute (Substitution.termSection (p.substitute map))) := by
  let type := Formed.sigma domain codomain
  let AAt := domain.substitute tuple.typed
  let domainLift := tuple.lift target domain
  let BAt := codomain.substitute domainLift.typed
  have moved := motive.substitute (tuple.lift target type).typed
  rw [sigmaPrincipal_substitute] at moved
  let branchTuple := domainLift.lift (.snoc target AAt) codomain
  let branchValue := method.substitute branchTuple
  have branchRead : (C.substitute (sumBranchMap A B)).substitute map.lift.lift =
      (C.substitute map.lift).substitute (sumBranchMap (A.substitute map) (B.substitute map.lift)) := by
    change (C.substitute (sumBranchMap A B)).substitute (map.under 2) = _
    rw [Expr.substitute_comp, Expr.substitute_comp, sumBranchMap_exchange]
  exact .sigmaElim AAt BAt moved (branchValue.relabel rfl branchRead)
    ((principal.substitute tuple).relabel rfl (sigmaPrincipal_substitute map A B))

/-- The typed lexical identity eliminator after separate reindexing of
    the three-variable motive and the actual one-variable diagonal branch. -/
def TermDerivation.jReindexed {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n} {map : Sub n m}
    (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b A) (path : TermDerivation Γ p (HoTTRaw.identity A a b))
    (target : WellFormed Δ) (tuple : TermTuple Γ Δ map) :
    TermDerivation Δ
      (HoTTRaw.j (A.substitute map) (C.substitute (map.under 3)) (branch.substitute map.lift)
        (a.substitute map) (b.substitute map) (p.substitute map))
      ((C.substitute (map.under 3)).substitute (identityArguments (a.substitute map) (b.substitute map) (p.substitute map))) := by
  let typeAt := type.substitute tuple.typed
  let motiveAt := motive.substitute (identityContext_lift (formed_context type) target type tuple.typed)
  let body := method.substitute (tuple.lift target type)
  have branchRead : (C.substitute (HoTTRaw.identityDiagonal A)).substitute map.lift =
      (C.substitute (map.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute map)) := by
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  exact .j typeAt motiveAt (body.relabel rfl branchRead) (first.substitute tuple) (next.substitute tuple)
    ((path.substitute tuple).relabel rfl (substitute_identityType A a b map))

end SyntacticCwF.HoTTSequent
