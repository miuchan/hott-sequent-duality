import SyntacticCwFHoTTPrincipalCongruence
import SyntacticCwFHoTTCoreComputation

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n} {A : Ty n} {B : Ty (n+1)}

private abbrev pairPrefix (n : Nat) : Sub n (n+2) :=
  (Substitution.projection n).thenDo (Substitution.projection (n+1))

private abbrev pairLeft (n : Nat) : Term (n+2) := .var (0 : Fin (n+1)).succ

private abbrev genericPair (A : Ty n) (B : Ty (n+1)) : Term (n+2) := sumBranchMap A B 0

private theorem genericPair_formed (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
    HasTerm ((Γ.snoc A).snoc B) (genericPair A B) ((HoTTRaw.sigma A B).substitute (pairPrefix n)) := by
  let old := pairPrefix n
  let extended := WellFormed.snoc (.snoc base domain) codomain
  have project : TypedSubstitution Γ ((Γ.snoc A).snoc B) old :=
    (TypedSubstitution.project domain).compose (.project codomain)
  have projectLift := project.lift extended domain
  have first : HasTerm ((Γ.snoc A).snoc B) (pairLeft n) (A.substitute old) := by
    change HasTerm ((Γ.snoc A).snoc B) (pairLeft n)
      (A.substitute ((Substitution.projection n).thenDo (Substitution.projection (n+1))))
    rw [← Expr.substitute_comp, substitute_projection, substitute_projection]
    exact .var (0 : Fin (n+1)).succ extended
  have selectsLeft : old.lift.thenDo (Substitution.termSection (pairLeft n)) = Substitution.projection (n+1) := by
    funext address
    refine Fin.cases rfl (fun older => ?_) address
    change (weaken (old older)).substitute (Substitution.termSection (pairLeft n)) = .var older.succ.succ
    rw [HoTTRaw.weaken_termSection]
    rfl
  have second : HasTerm ((Γ.snoc A).snoc B) (.var 0)
      ((B.substitute old.lift).substitute (Substitution.termSection (pairLeft n))) := by
    rw [Expr.substitute_comp, selectsLeft, substitute_projection]
    exact .var 0 extended
  rw [HoTTRaw.substitute_sigma]
  exact .pair (domain.substitute project) (codomain.substitute projectLift) first second

private theorem genericPair_cut (A : Ty n) (B : Ty (n+1)) (first next : Term n) :
    (genericPair A B).substitute (sumArguments first next) = HoTTRaw.pair A B first next :=
  congrArg (fun (map : Sub (n+1) n) => map 0) (sumBranchMap_arguments A B first next)

private theorem pairResult_cut (A : Ty n) (B : Ty (n+1)) (first next : Term n) :
    ((HoTTRaw.sigma A B).substitute (pairPrefix n)).substitute (sumArguments first next) = HoTTRaw.sigma A B := by
  rw [Expr.substitute_comp]
  exact Expr.substitute_identity _

private theorem equalPairArguments (base : WellFormed Γ) {a a' b b' : Term n}
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' (B.substitute (Substitution.termSection a)))
    (address : Fin (n+2)) :
    TermEquality Γ (sumArguments a b address) (sumArguments a' b' address)
      ((((Γ.snoc A).snoc B).lookup address).substitute (sumArguments a b)) := by
  refine Fin.cases ?_ (fun earlier => ?_) address
  · change TermEquality Γ b b' ((weaken B).substitute (sumArguments a b))
    unfold sumArguments
    rw [weaken_snoc]
    exact second
  · refine Fin.cases ?_ (fun prior => ?_) earlier
    · change TermEquality Γ a a' ((weaken (weaken A)).substitute (sumArguments a b))
      unfold sumArguments
      rw [weaken_snoc, weaken_snoc, Expr.substitute_identity]
      exact first
    · change TermEquality Γ (.var prior) (.var prior) ((weaken (weaken (Γ.lookup prior))).substitute (sumArguments a b))
      unfold sumArguments
      rw [weaken_snoc, weaken_snoc, Expr.substitute_identity]
      exact .refl (.var prior base)

/-- Simultaneous congruence of dependent pairing follows by applying the generic pair
to the two checked tuples. The second component is compared in the first tuple's fibre. -/
theorem TermEquality.pairComponents (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    {a a' b b' : Term n} (first : TermEquality Γ a a' A)
    (second : TermEquality Γ b b' (B.substitute (Substitution.termSection a))) :
    TermEquality Γ (HoTTRaw.pair A B a b) (HoTTRaw.pair A B a' b') (HoTTRaw.sigma A B) := by
  let base := HoTTSequent.formed_context domain
  let generic := genericPair_formed base domain codomain
  have source : TypedSubstitution ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    (TypedSubstitution.termSection base domain first.endpoints.1).pair codomain second.endpoints.1
  have next : TypedSubstitution ((Γ.snoc A).snoc B) Γ (sumArguments a' b') :=
    (TypedSubstitution.termSection base domain first.endpoints.2).pair codomain
      (.convert second.endpoints.2 (first.sectionResult base domain codomain))
  have result := TermEquality.congruentSubstitute generic.type_formed generic source next
    (equalPairArguments base first second)
  rw [genericPair_cut, genericPair_cut, pairResult_cut] at result
  exact result

/-- Changing the first projection's input transports the unchanged second member to its new fibre. -/
theorem TermEquality.pairFirst (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    {a a' b : Term n} (first : TermEquality Γ a a' A) (second : HasTerm Γ b (B.substitute (Substitution.termSection a))) :
    TermEquality Γ (HoTTRaw.pair A B a b) (HoTTRaw.pair A B a' b) (HoTTRaw.sigma A B) :=
  TermEquality.pairComponents domain codomain first (.refl second)

/-- The second component may be compared in the fixed dependent fibre over the unchanged first. -/
theorem TermEquality.pairSecond (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    {a b b' : Term n} (first : HasTerm Γ a A) (second : TermEquality Γ b b' (B.substitute (Substitution.termSection a))) :
    TermEquality Γ (HoTTRaw.pair A B a b) (HoTTRaw.pair A B a b') (HoTTRaw.sigma A B) :=
  TermEquality.pairComponents domain codomain (.refl first) second

end SyntacticCwF.HoTTJudgments
