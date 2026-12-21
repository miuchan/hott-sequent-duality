import SyntacticCwFHoTTCoreComputation

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Substitution)

variable {n m : Nat}

private theorem apply_substitute (A : Ty n) (B : Ty (n+1)) (f a : Term n) (map : Sub n m) :
    (HoTTRaw.apply A B f a).substitute map =
      HoTTRaw.apply (A.substitute map) (B.substitute map.lift) (f.substitute map) (a.substitute map) :=
  Arguments.substitute_node (S := signature) .apply (.cons A (.cons B (.cons f (.cons a .nil)))) map

private theorem lambda_substitute (A : Ty n) (B : Ty (n+1)) (body : Term (n+1)) (map : Sub n m) :
    (HoTTRaw.lambda A B body).substitute map =
      HoTTRaw.lambda (A.substitute map) (B.substitute map.lift) (body.substitute map.lift) :=
  Arguments.substitute_node (S := signature) .lambda (.cons A (.cons B (.cons body .nil))) map

private theorem pair_substitute (A : Ty n) (B : Ty (n+1)) (a b : Term n) (map : Sub n m) :
    (HoTTRaw.pair A B a b).substitute map =
      HoTTRaw.pair (A.substitute map) (B.substitute map.lift) (a.substitute map) (b.substitute map) :=
  Arguments.substitute_node (S := signature) .pair (.cons A (.cons B (.cons a (.cons b .nil)))) map

theorem sumArguments_exchange (a b : Term n) (map : Sub n m) :
    (sumArguments a b).thenDo map = (map.under 2).thenDo (sumArguments (a.substitute map) (b.substitute map)) := by
  funext address
  refine Fin.cases rfl (fun earlier => ?_) address
  refine Fin.cases rfl (fun original => ?_) earlier
  change map original = (weaken (weaken (map original))).substitute (sumArguments (a.substitute map) (b.substitute map))
  rw [sumArguments, weaken_snoc, weaken_snoc, Expr.substitute_identity]

/-- Every principal beta generator is preserved by arbitrary simultaneous substitution.
    Both bound product arguments and the distinct scopes of sum and identity motives are reindexed. -/
theorem PrincipalBeta.substitute {source target : Term n} (rule : PrincipalBeta source target) (map : Sub n m) :
    PrincipalBeta (source.substitute map) (target.substitute map) := by
  cases rule with
  | pi A B body a =>
    rw [apply_substitute, lambda_substitute, Expr.substitute_comp,
      Substitution.section_exchange, ← Expr.substitute_comp]
    exact .pi (A.substitute map) (B.substitute map.lift) (body.substitute map.lift) (a.substitute map)
  | sigma A B C branch a b =>
    rw [HoTTRaw.substitute_sigmaElim, pair_substitute, Expr.substitute_comp, sumArguments_exchange, ← Expr.substitute_comp]
    exact .sigma (A.substitute map) (B.substitute map.lift) (C.substitute map.lift) (branch.substitute (map.under 2))
      (a.substitute map) (b.substitute map)
  | j A C branch a =>
    rw [HoTTRaw.substitute_j, HoTTRaw.substitute_refl, Expr.substitute_comp,
      Substitution.section_exchange, ← Expr.substitute_comp]
    exact .j (A.substitute map) (C.substitute (map.under 3)) (branch.substitute map.lift) (a.substitute map)

/-- The beta computation remains a typed principal computation in the new context,
    and both terms have the pullback of their exact common result type. -/
theorem TypedPrincipalBeta.substitute {Γ : Context n} {Δ : Context m} {source target : Term n} {A : Ty n}
    {map : Sub n m} (rule : TypedPrincipalBeta Γ source target A) (checked : TypedSubstitution Γ Δ map) :
    TypedPrincipalBeta Δ (source.substitute map) (target.substitute map) (A.substitute map) :=
  ⟨rule.step.substitute map, rule.original.substitute checked, rule.contracted.substitute checked⟩

end SyntacticCwF.HoTTJudgments
