import SyntacticCwFHoTTRaw

namespace SyntacticCwF.HoTTRaw

open RawBinders (Expr Kind Substitution)

variable {n m : Nat}

/-- The old substitution components weaken once, and the newly bound
    variable is fixed by the lifted substitution. -/
theorem weaken_lift {sort : Kind} (expression : Expr signature n sort) (map : Sub n m) :
    (expression.rename Fin.succ).substitute map.lift = (expression.substitute map).rename Fin.succ :=
  (Expr.substitute_rename Fin.succ map.lift expression).trans
    (Expr.rename_substitute map Fin.succ expression).symm

private def triple {n : Nat} (first next path : Term (n+1)) : Sub (n+3) (n+1) :=
  Substitution.snoc (Substitution.snoc
    (Substitution.snoc (fun address : Fin n => Expr.var address.succ) first) next) path

/-- The raw telescope diagonal substitutes the new variable twice and
    uses its reflexivity term as the third component. -/
def identityDiagonal (type : Ty n) : Sub (n+3) (n+1) :=
  triple (.var 0) (.var 0) (refl (type.rename Fin.succ) (.var 0))

/-- In a context with a named identity proof, substitute the two weakened
    endpoints and the new proof variable into the identity motive. -/
def identityEndpoints (first next : Term n) : Sub (n+3) (n+1) :=
  triple (first.rename Fin.succ) (next.rename Fin.succ) (.var 0)

private theorem weaken_three (term : Term m) :
    ((term.rename Fin.succ).rename Fin.succ).rename Fin.succ =
      term.rename (fun address => address.succ.succ.succ) :=
  (congrArg (Expr.rename Fin.succ) (Expr.rename_comp Fin.succ Fin.succ term)).trans
    (Expr.rename_comp (Fin.succ ∘ Fin.succ) Fin.succ term)

private theorem triple_exchange (map : Sub n m) {first next path : Term (n+1)}
    {firstAfter nextAfter pathAfter : Term (m+1)}
    (readFirst : first.substitute map.lift = firstAfter)
    (readNext : next.substitute map.lift = nextAfter)
    (readPath : path.substitute map.lift = pathAfter) :
    (map.under 3).thenDo (triple firstAfter nextAfter pathAfter) = (triple first next path).thenDo map.lift := by
  funext address
  refine Fin.cases ?_ (fun nextAddress => ?_) address
  · exact readPath.symm
  refine Fin.cases ?_ (fun firstAddress => ?_) nextAddress
  · exact readNext.symm
  refine Fin.cases ?_ (fun earlier => ?_) firstAddress
  · exact readFirst.symm
  change (((((map earlier).rename Fin.succ).rename Fin.succ).rename Fin.succ).substitute
    (triple firstAfter nextAfter pathAfter)) = (map earlier).rename Fin.succ
  exact (congrArg (Expr.substitute (triple firstAfter nextAfter pathAfter)) (weaken_three (map earlier))).trans
    ((Expr.substitute_rename (fun address => address.succ.succ.succ) (triple firstAfter nextAfter pathAfter) (map earlier)).trans
      (Expr.substitute_variables Fin.succ (map earlier)))

/-- Raw form of the reflexivity-branch substitution square for `J`. -/
theorem identityDiagonal_exchange (type : Ty n) (map : Sub n m) :
    (map.under 3).thenDo (identityDiagonal (type.substitute map)) = (identityDiagonal type).thenDo map.lift := by
  unfold identityDiagonal
  refine triple_exchange map (first := .var 0) (next := .var 0) (path := refl (type.rename Fin.succ) (.var 0)) rfl rfl ?_
  rw [substitute_refl, weaken_lift]
  rfl


/-- Raw form of the endpoint substitution square for the motive of `J`. -/
theorem identityEndpoints_exchange (first next : Term n) (map : Sub n m) :
    (map.under 3).thenDo (identityEndpoints (first.substitute map) (next.substitute map)) =
      (identityEndpoints first next).thenDo map.lift :=
  triple_exchange map (weaken_lift first map) (weaken_lift next map) rfl

/-- Substitution by a section cancels weakening at either kind of expression. -/
theorem weaken_termSection {sort : Kind} (expression : Expr signature n sort) (value : Term n) :
    (expression.rename Fin.succ).substitute (Substitution.termSection value) = expression :=
  (Expr.substitute_rename Fin.succ (Substitution.termSection value) expression).trans expression.substitute_identity

/-- The motive's endpoint tuple with a reflexivity proof is precisely
    the diagonal tuple restricted to the supplied term. -/
theorem identityEndpoints_refl (type : Ty n) (term : Term n) :
    (identityEndpoints term term).thenDo (Substitution.termSection (refl type term)) =
      (identityDiagonal type).thenDo (Substitution.termSection term) := by
  funext address
  refine Fin.cases ?_ (fun nextAddress => ?_) address
  · change refl type term = (refl (type.rename Fin.succ) (.var 0)).substitute (Substitution.termSection term)
    rw [substitute_refl, weaken_termSection]
    rfl
  refine Fin.cases ?_ (fun firstAddress => ?_) nextAddress
  · exact weaken_termSection term (refl type term)
  refine Fin.cases ?_ (fun _ => rfl) firstAddress
  exact weaken_termSection term (refl type term)

end SyntacticCwF.HoTTRaw
