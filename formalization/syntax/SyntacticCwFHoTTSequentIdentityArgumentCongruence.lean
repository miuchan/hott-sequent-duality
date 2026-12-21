import SyntacticCwFHoTTPathInduction
import SyntacticCwFHoTTPrincipalCongruence
import SyntacticCwFHoTTSequentStructuralIsomorphism

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n} {A : Ty n}

theorem identityArgumentType {a a' b b' : Term n} (domain : Formed Γ A)
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A) :
    TypeEquality Γ (HoTTRaw.identity A a b) (HoTTRaw.identity A a' b') :=
  .identityCongr (.refl domain) first second

/-- All reading coordinates of the two identity-motive substitutions
    agree at the lookup types of the first substitution. -/
theorem identityArguments_coordinates {a a' b b' p p' : Term n} (base : WellFormed Γ)
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) (i : Fin (n+3)) :
    TermEquality Γ (identityArguments a b p i) (identityArguments a' b' p' i)
      (((identityContext Γ A).lookup i).substitute (identityArguments a b p)) := by
  refine Fin.cases ?_ (fun earlier => ?_) i
  · change TermEquality Γ p p' ((weaken (identityHypothesis A)).substitute (identityArguments a b p))
    unfold identityArguments
    rw [weaken_snoc, identityHypothesis_substitute, Expr.substitute_identity]
    exact proof
  · refine Fin.cases ?_ (fun prior => ?_) earlier
    · change TermEquality Γ b b' ((weaken (weaken (weaken A))).substitute (identityArguments a b p))
      unfold identityArguments
      rw [weaken_snoc, weaken_snoc, weaken_snoc, Expr.substitute_identity]
      exact second
    · refine Fin.cases ?_ (fun address => ?_) prior
      · change TermEquality Γ a a' ((weaken (weaken (weaken A))).substitute (identityArguments a b p))
        unfold identityArguments
        rw [weaken_snoc, weaken_snoc, weaken_snoc, Expr.substitute_identity]
        exact first
      · change TermEquality Γ (.var address) (.var address)
          ((weaken (weaken (weaken (Γ.lookup address)))).substitute (identityArguments a b p))
        unfold identityArguments
        rw [weaken_snoc, weaken_snoc, weaken_snoc, Expr.substitute_identity]
        exact .refl (.var address base)

private theorem identityArguments_both_typed {a a' b b' p p' : Term n} (base : WellFormed Γ) (domain : Formed Γ A)
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    TypedSubstitution (identityContext Γ A) Γ (identityArguments a b p) ∧
      TypedSubstitution (identityContext Γ A) Γ (identityArguments a' b' p') :=
  ⟨identityArguments_typed base domain first.endpoints.1 second.endpoints.1 proof.endpoints.1,
    identityArguments_typed base domain first.endpoints.2 second.endpoints.2
      (.convert proof.endpoints.2 (identityArgumentType domain first second))⟩

/-- Changing both endpoints and the proof transports the actual motive
    result. The second proof is typed using the endpoint identity equation. -/
theorem identityMotive_congruent {C : Ty (n+3)} {a a' b b' p p' : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    TypeEquality Γ (C.substitute (identityArguments a b p)) (C.substitute (identityArguments a' b' p')) :=
  let typed := identityArguments_both_typed base domain first second proof
  .congruentSubstitute motive typed.1 typed.2 (identityArguments_coordinates base first second proof)

section GenericJ

open HoTTComprehension

private def jPrefix (n : Nat) : Sub n (n+3) :=
  ((projection n).thenDo (projection (n+1))).thenDo (projection (n+2))

private abbrev jLeft (n : Nat) : Term (n+3) := .var (0 : Fin (n+1)).succ.succ
private abbrev jRight (n : Nat) : Term (n+3) := .var (0 : Fin (n+2)).succ
private abbrev jPath (n : Nat) : Term (n+3) := .var 0

private def genericJ (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) : Term (n+3) :=
  let old := jPrefix n
  HoTTRaw.j (A.substitute old) (C.substitute (old.under 3)) (branch.substitute old.lift)
    (jLeft n) (jRight n) (jPath n)

private theorem genericJ_typed {C : Ty (n+3)} {branch : Term (n+1)}
    (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) :
    HasTerm (identityContext Γ A) (genericJ A C branch) C := by
  let object : TelescopeContext := ⟨n, Γ, base⟩
  let type : TypeAt object := ⟨A, domain⟩
  let family : TypeAt (pathContext type) := ⟨C, motive⟩
  let body : TermAt (pullType family (relativePath type).refl) := ⟨branch, method⟩
  exact pathInduction_typed type family body

private theorem jPrefix_section (a b p : Term n) : (jPrefix n).thenDo (identityArguments a b p) = Expr.var := by
  funext address
  rfl

private theorem genericJ_section (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) (a b p : Term n) :
    (genericJ A C branch).substitute (identityArguments a b p) = HoTTRaw.j A C branch a b p := by
  let args := identityArguments a b p
  have motiveRead : ((jPrefix n).under 3).thenDo (args.under 3) = Expr.var := by
    rw [← Substitution.under_thenDo, jPrefix_section, Substitution.under_identity]
  have branchRead : (jPrefix n).lift.thenDo (args.under 1) = Expr.var := by
    change (jPrefix n).lift.thenDo args.lift = Expr.var
    rw [← Substitution.lift_thenDo, jPrefix_section, Substitution.lift_identity]
  unfold genericJ
  rw [HoTTRaw.substitute_j, Expr.substitute_comp, Expr.substitute_comp, Expr.substitute_comp,
    jPrefix_section, motiveRead, branchRead, Expr.substitute_identity, Expr.substitute_identity, Expr.substitute_identity]
  rfl

end GenericJ

/-- Change both endpoints and the principal proof in written J. The
    two outputs are compared at the original substituted motive. -/
theorem j_identityArguments_congruent {C : Ty (n+3)} {branch : Term (n+1)} {a a' b b' p p' : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    TermEquality Γ (HoTTRaw.j A C branch a b p) (HoTTRaw.j A C branch a' b' p')
      (C.substitute (identityArguments a b p)) := by
  have typed := identityArguments_both_typed base domain first second proof
  have same := TermEquality.congruentSubstitute motive (genericJ_typed base domain motive method)
    typed.1 typed.2 (identityArguments_coordinates base first second proof)
  rw [genericJ_section, genericJ_section] at same
  exact same

section LexicalAndSequent

variable {C : Ty (n+3)} {branch : Term (n+1)} {a a' b b' p p' : Term n}

/-- The second lexical elimination uses the new endpoints. Its path is
    converted to their identity type before converting the result back
    to the original substituted motive. -/
def TermDerivation.jChangedArguments (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : TermDerivation Γ a' A) (right : TermDerivation Γ b' A)
    (nextPath : TermDerivation Γ p' (HoTTRaw.identity A a b))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    TermDerivation Γ (HoTTRaw.j A C branch a' b' p') (C.substitute (identityArguments a b p)) :=
  .convert (.j domain motive method left right (.convert nextPath (identityArgumentType domain first second)))
    (identityMotive_congruent (formed_context domain) domain motive first second proof).symm

/-- The corresponding sequent construction cuts the actual identity
    head for the new endpoints and performs the same two conversions. -/
def Proof.jChangedArguments (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : Proof Γ a' A) (right : Proof Γ b' A) (nextPath : Proof Γ p' (HoTTRaw.identity A a b))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    Proof Γ (HoTTRaw.j A C branch a' b' p') (C.substitute (identityArguments a b p)) :=
  .convert (identityEliminate (formed_context domain) domain motive method left right
    (.convert nextPath (identityArgumentType domain first second)))
    (identityMotive_congruent (formed_context domain) domain motive first second proof).symm

/-- Compiling the changed result retains both conversions literally. -/
theorem TermDerivation.compile_jChangedArguments (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : TermDerivation Γ a' A) (right : TermDerivation Γ b' A)
    (nextPath : TermDerivation Γ p' (HoTTRaw.identity A a b))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    (jChangedArguments domain motive method left right nextPath first second proof).compile =
      Proof.jChangedArguments domain motive method.compile left.compile right.compile nextPath.compile first second proof := rfl

/-- Reversing the actual changed cut recovers the two lexical conversions
    in the generated structural relation. -/
theorem Proof.reverse_jChangedArguments (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : Proof Γ a' A) (right : Proof Γ b' A) (nextPath : Proof Γ p' (HoTTRaw.identity A a b))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
    TermStructuralEq (jChangedArguments domain motive method left right nextPath first second proof).toTermDerivation
      (TermDerivation.jChangedArguments domain motive method.toTermDerivation left.toTermDerivation
        right.toTermDerivation nextPath.toTermDerivation first second proof) := by
  let base := formed_context domain
  let changed := TermDerivation.jChangedArguments domain motive method.toTermDerivation left.toTermDerivation
    right.toTermDerivation nextPath.toTermDerivation first second proof
  have stable : StructuralProofEq changed.compile (jChangedArguments domain motive method left right nextPath first second proof) := by
    have cut := StructuralProofEq.cut base (.identity domain left.read right.read)
      (.jHead base domain motive method.roundtrip left.roundtrip right.roundtrip)
      (.convert (identityArgumentType domain first second) nextPath.roundtrip)
    exact .convert (identityMotive_congruent base domain motive first second proof).symm
      (cut.relabel (jHead_cut_term A C branch a' b' p') (jHead_cut_result C a' b' p'))
  exact (stable.reverseCongruence actualHeadExchangeReads).symm.trans changed.roundtrip

end LexicalAndSequent
end SyntacticCwF.HoTTSequent
