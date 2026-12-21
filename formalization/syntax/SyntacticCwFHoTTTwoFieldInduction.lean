import SyntacticCwFHoTTTwoFieldFirstReflexivity
import SyntacticCwFHoTTDependentCurryingBeta

namespace SyntacticCwF.HoTTJudgments.TwoFieldInduction

open HoTTComprehension (TelescopeContext TypeAt PathElimination pullType relativePath pathInductionTerm pathInduction_typed pathInduction_beta)
open HoTTRaw (Term Ty)
open RawBinders (Expr)
open TwoFieldPaths (firstFamily secondFamily proofFamily pathContext diagonal first_formed second_formed proof_formed)
open TwoFieldFirstReflexivity (firstDiagonal remainingProof first_at_diagonal second_at_diagonal firstDiagonal_typed
  remainingProof_formed remaining conversion_substitutions innerTerm innerTerm_original innerTerm_beta diagonal_fuses)
open DependentCurrying (family_substitute abstract abstract_typed consumeVariables consumeVariables_substitute consumeVariables_typed
  consumeVariables_beta consumeVariables_congruent)

variable {n : Nat} {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (first : Formed Γ A) (second : Formed (Γ.snoc A) B)
  {D : Ty (n+6)} (motive : Formed (pathContext Γ A B) D)

private def baseContext : TelescopeContext := ⟨n, Γ, base⟩

private def baseType : TypeAt (baseContext base) := ⟨A, first⟩

/-- Generalize the original motive over the two remaining members and their path. -/
private def outerMotive : TypeAt (HoTTComprehension.pathContext (baseType base first)) :=
  ⟨DependentCurrying.family (firstFamily B) (secondFamily B) (proofFamily A B) D,
    DependentCurrying.family_formed (first_formed base first second) (second_formed base first second)
      (proof_formed base first second) motive⟩

private theorem outerMotive_at_diagonal :
    (pullType (outerMotive base first second motive) (relativePath (baseType base first)).refl).val =
      DependentCurrying.family B (weaken B) (remainingProof A B) (D.substitute (firstDiagonal A)) := by
  change (DependentCurrying.family (firstFamily B) (secondFamily B) (proofFamily A B) D).substitute
    (HoTTRaw.identityDiagonal A) = _
  rw [family_substitute, first_at_diagonal, second_at_diagonal]
  rfl

/-- The branch of the first induction is the second induction abstracted
    over the three actual residual declarations. -/
def outerBranch (branch : Term (n+2)) : Term (n+1) :=
  abstract B (weaken B) (remainingProof A B) (D.substitute (firstDiagonal A))
    (innerTerm base first second motive branch)

theorem outerBranch_typed {branch : Term (n+2)}
    (method : HasTerm ((Γ.snoc A).snoc B) branch (D.substitute (diagonal A B))) :
    HasTerm (Γ.snoc A) (outerBranch base first second motive branch)
      (pullType (outerMotive base first second motive) (relativePath (baseType base first)).refl).val := by
  rw [outerMotive_at_diagonal]
  exact abstract_typed second (second.weaken second) (remainingProof_formed base first second)
    (motive.substitute (firstDiagonal_typed base first second)) (innerTerm_original base first second motive method)

def outerFunction (branch : Term (n+2)) : Term (n+3) :=
  pathInductionTerm (baseType base first) (outerMotive base first second motive) (outerBranch base first second motive branch)

theorem outerFunction_beta {branch : Term (n+2)}
    (method : HasTerm ((Γ.snoc A).snoc B) branch (D.substitute (diagonal A B))) :
    TypedPrincipalBeta (Γ.snoc A) ((outerFunction base first second motive branch).substitute (HoTTRaw.identityDiagonal A))
      (outerBranch base first second motive branch)
      (DependentCurrying.family B (weaken B) (remainingProof A B) (D.substitute (firstDiagonal A))) := by
  have computation := pathInduction_beta (baseType base first) (outerMotive base first second motive)
    ⟨outerBranch base first second motive branch, outerBranch_typed base first second motive method⟩
  exact outerMotive_at_diagonal base first second motive ▸ computation

include base first second in
/-- The second reflexivity substitution also types in the residual
    context using its original, uncontracted transport expression. -/
theorem secondDiagonal_typed :
    TypedSubstitution (remaining Γ A B) ((Γ.snoc A).snoc B) (HoTTRaw.identityDiagonal B) :=
  (conversion_substitutions base first second).1.compose (identityDiagonal_typed (.snoc base first) second)

/-- Eliminate the first path into the curried motive, then apply the
    result to the actual other two members and their actual path. -/
def term (branch : Term (n+2)) : Term (n+6) :=
  consumeVariables (firstFamily B) (secondFamily B) (proofFamily A B) D (outerFunction base first second motive branch)

/-- Reindexing the total filler along the first reflexive path specializes
    the curried function and preserves the three residual arguments. -/
theorem term_at_first_diagonal (branch : Term (n+2)) :
    (term base first second motive branch).substitute (firstDiagonal A) =
      consumeVariables B (weaken B) (remainingProof A B) (D.substitute (firstDiagonal A))
        ((outerFunction base first second motive branch).substitute (HoTTRaw.identityDiagonal A)) := by
  unfold term firstDiagonal
  rw [consumeVariables_substitute, first_at_diagonal, second_at_diagonal]
  rfl

theorem typed {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (D.substitute (diagonal A B))) :
    HasTerm (pathContext Γ A B) (term base first second motive branch) D := by
  have curried := pathInduction_typed (baseType base first) (outerMotive base first second motive)
    ⟨outerBranch base first second motive branch, outerBranch_typed base first second motive method⟩
  exact consumeVariables_typed (identityContext_formed base first) (first_formed base first second)
    (second_formed base first second) (proof_formed base first second) motive curried

theorem first_computes {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (D.substitute (diagonal A B))) :
    TermEquality (remaining Γ A B) ((term base first second motive branch).substitute (firstDiagonal A))
      (innerTerm base first second motive branch) (D.substitute (firstDiagonal A)) := by
  let formed := motive.substitute (firstDiagonal_typed base first second)
  let last := remainingProof_formed base first second
  have replaced := consumeVariables_congruent (.snoc base first) second (second.weaken second) last formed
    (outerFunction_beta base first second motive method).equality
  have contracted := consumeVariables_beta (.snoc base first) second (second.weaken second) last formed
    (innerTerm_original base first second motive method)
  rw [term_at_first_diagonal]
  exact replaced.trans contracted

/-- The full two-field induction computes at reflexivity. The outer J,
    the applications of its curried branch, and the inner J are related
    by typed computations in the original motive. -/
theorem computes {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (D.substitute (diagonal A B))) :
    TermEquality ((Γ.snoc A).snoc B) ((term base first second motive branch).substitute (diagonal A B))
      branch (D.substitute (diagonal A B)) := by
  have restricted := (first_computes base first second motive method).substitute (secondDiagonal_typed base first second)
  rw [Expr.substitute_comp, Expr.substitute_comp, diagonal_fuses] at restricted
  exact restricted.trans (innerTerm_beta base first second motive method).equality

def elimination {Γ : TelescopeContext} (A : TypeAt Γ) (B : TypeAt (HoTTComprehension.extend A)) :
    PathElimination (HoTTComprehension.TwoFieldPathObjects.relative A B) where
  fill D method := ⟨term Γ.formed A.property B.property D.property method.val,
    typed Γ.formed A.property B.property D.property method.property⟩
  computes D method := computes Γ.formed A.property B.property D.property method.property

end SyntacticCwF.HoTTJudgments.TwoFieldInduction
