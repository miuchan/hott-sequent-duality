import SyntacticCwFHoTTTwoFieldPathObjects
import SyntacticCwFHoTTPathInduction

namespace SyntacticCwF.HoTTJudgments.TwoFieldFirstReflexivity

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)
open FamilyTransport (leftVar rightVar transport atTerm fibre_over)
open DependentIdentity (baseProjection lower upper originalLine leftValue rightValue)
open TwoFieldPaths (firstFamily secondFamily beforeProof proofFamily pathContext diagonal)

variable {n : Nat}

/-- After the first path is fixed to reflexivity, the two members of
    the second field are still independent variables. -/
def remainingPrefix (Γ : Context n) (A : Ty n) (B : Ty (n+1)) : Context (n+3) :=
  ((Γ.snoc A).snoc B).snoc (weaken B)

def firstDiagonal (A : Ty n) : Sub (n+6) (n+4) := (HoTTRaw.identityDiagonal A).under 3

def remainingProof (A : Ty n) (B : Ty (n+1)) : Ty (n+3) :=
  (proofFamily A B).substitute ((HoTTRaw.identityDiagonal A).under 2)

def remaining (Γ : Context n) (A : Ty n) (B : Ty (n+1)) : Context (n+4) :=
  (remainingPrefix Γ A B).snoc (remainingProof A B)

abbrev ordinary (Γ : Context n) (A : Ty n) (B : Ty (n+1)) := identityContext (Γ.snoc A) B

/-- The first member family at the first diagonal is the original B. -/
theorem first_at_diagonal (A : Ty n) (B : Ty (n+1)) :
    (firstFamily B).substitute (HoTTRaw.identityDiagonal A) = B := by
  rw [firstFamily, Expr.substitute_comp]
  have coordinates : (FamilyTransport.left n).thenDo (HoTTRaw.identityDiagonal A) = Expr.var :=
    funext fun address => Fin.cases rfl (fun _ => rfl) address
  rw [coordinates, Expr.substitute_identity]

/-- The second member family at the first diagonal is B weakened past
    the first member. -/
theorem second_at_diagonal (A : Ty n) (B : Ty (n+1)) :
    (secondFamily B).substitute (HoTTRaw.identityDiagonal A).lift = weaken B := by
  rw [secondFamily, HoTTRaw.weaken_lift, Expr.substitute_comp]
  have coordinates : (FamilyTransport.right n).thenDo (HoTTRaw.identityDiagonal A) = Expr.var :=
    funext fun address => Fin.cases rfl (fun _ => rfl) address
  rw [coordinates, Expr.substitute_identity]

private theorem remaining_base (A : Ty n) :
    (baseProjection n).thenDo ((HoTTRaw.identityDiagonal A).under 2) = FamilyTransport.baseProjection n :=
  funext fun _ => rfl

private theorem at_old_value (B : Ty (n+1)) :
    atTerm (B.substitute (FamilyTransport.baseProjection n).lift) (leftVar n) = weaken (weaken B) := by
  have coords : ((FamilyTransport.baseProjection n).snoc (leftVar n)) =
      (Substitution.projection (n+1)).thenDo (Substitution.projection (n+2)) :=
    funext fun name => Fin.cases rfl (fun _ => rfl) name
  rw [fibre_over, coords, ← Expr.substitute_comp, substitute_projection, substitute_projection]

private theorem weaken_refl (A : Ty n) (a : Term n) :
    weaken (HoTTRaw.refl A a) = HoTTRaw.refl (weaken A) (weaken a) := by
  rw [← substitute_projection (HoTTRaw.refl A a), HoTTRaw.substitute_refl, substitute_projection, substitute_projection]

/-- This is the actual last declaration of the pulled back dependent
    context. Only its transported lower endpoint remains to compute. -/
theorem remainingProof_reads (A : Ty n) (B : Ty (n+1)) :
    remainingProof A B =
      HoTTRaw.identity (weaken (weaken B))
        (transport (A.substitute (FamilyTransport.baseProjection n))
          (B.substitute (FamilyTransport.baseProjection n).lift) (leftVar n) (leftVar n)
          (HoTTRaw.refl (A.substitute (FamilyTransport.baseProjection n)) (leftVar n)) (rightVar n))
        (newest (n+2)) := by
  let pulled := (HoTTRaw.identityDiagonal A).under 2
  have boundary :
      ((baseProjection n).snoc (upper n)).thenDo pulled =
        ((FamilyTransport.baseProjection n).snoc (leftVar n)) :=
    funext fun name => Fin.cases rfl (fun _ => rfl) name
  have liftReads : (baseProjection n).lift.thenDo pulled.lift =
      (FamilyTransport.baseProjection n).lift :=
    (Substitution.under_thenDo 1 (baseProjection n) pulled).symm.trans
      (congrArg Substitution.lift (remaining_base A))
  have proofRead : (originalLine n).substitute pulled =
      HoTTRaw.refl (A.substitute (FamilyTransport.baseProjection n)) (leftVar n) := by
    unfold originalLine
    change (weaken (weaken (FamilyTransport.proofVar n))).substitute (HoTTRaw.identityDiagonal A).lift.lift = _
    rw [HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
    change weaken (weaken (HoTTRaw.refl (weaken A) (newest n))) = _
    rw [weaken_refl, weaken_refl, FamilyTransport.prefix_renamed]
    rfl
  have resultType : B.substitute ((FamilyTransport.baseProjection n).snoc (leftVar n)) = weaken (weaken B) :=
    (fibre_over B (FamilyTransport.baseProjection n) (leftVar n)).symm.trans (at_old_value B)
  change (proofFamily A B).substitute pulled = _
  unfold proofFamily
  rw [substitute_identityType, Expr.substitute_comp, boundary, resultType, FamilyTransport.transport_substitute,
    Expr.substitute_comp (baseProjection n) pulled A, remaining_base,
    Expr.substitute_comp (baseProjection n).lift pulled.lift B, liftReads, proofRead]
  rfl

/-- A change of just the type of the newest declaration has a literal
    identity-coordinate substitution whenever its typed conversion is given. -/
private theorem convertedIdentity {Γ : Context n} {U V : Ty n} (target : Formed Γ V) (source : Formed Γ U)
    (base : WellFormed Γ) (conversion : TypeEquality Γ V U) :
    TypedSubstitution (Γ.snoc U) (Γ.snoc V) Expr.var := by
  have already : HasTerm (Γ.snoc V) (newest n) (V.substitute (Substitution.projection n)) := by
    rw [substitute_projection]
    exact .var _ (.snoc base target)
  have checked := (TypedSubstitution.project target).pair source
    (already.convert (conversion.substitute (.project target)))
  have positions : (Substitution.projection n : Sub n (n+1)).snoc (newest n) = Expr.var :=
    funext fun address => Fin.cases rfl (fun _ => rfl) address
  exact positions ▸ checked

section Typed

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)

include base formed family in
theorem remainingPrefix_formed : WellFormed (remainingPrefix Γ A B) :=
  .snoc (.snoc (.snoc base formed) family) (family.weaken family)

include base formed family in
theorem beforeProof_restrict :
    TypedSubstitution (beforeProof Γ A B) (remainingPrefix Γ A B)
      ((HoTTRaw.identityDiagonal A).under 2) := by
  have first := (identityDiagonal_typed base formed).lift (.snoc base formed)
    (TwoFieldPaths.first_formed base formed family)
  rw [first_at_diagonal] at first
  have next := first.lift (.snoc (.snoc base formed) family) (TwoFieldPaths.second_formed base formed family)
  rw [second_at_diagonal] at next
  exact next

include base formed family in
theorem remainingProof_formed : Formed (remainingPrefix Γ A B) (remainingProof A B) :=
  (TwoFieldPaths.proof_formed base formed family).substitute (beforeProof_restrict base formed family)

include base formed family in
theorem firstDiagonal_typed : TypedSubstitution (pathContext Γ A B) (remaining Γ A B) (firstDiagonal A) :=
  (beforeProof_restrict base formed family).lift (remainingPrefix_formed base formed family)
    (TwoFieldPaths.proof_formed base formed family)

include base formed family in
theorem remainingProof_converts :
    TypeEquality (remainingPrefix Γ A B) (remainingProof A B) (identityHypothesis B) := by
  let scope := remainingPrefix_formed base formed family
  let projection : TypedSubstitution Γ (remainingPrefix Γ A B) (FamilyTransport.baseProjection n) :=
    ((TypedSubstitution.project formed).compose (.project family)).compose (.project (family.weaken family))
  have first : HasTerm (remainingPrefix Γ A B) (leftVar n) (A.substitute (FamilyTransport.baseProjection n)) := by
    rw [FamilyTransport.prefix_renamed]
    exact .var _ scope
  have previous : HasTerm (remainingPrefix Γ A B) (rightVar n) (atTerm (B.substitute (FamilyTransport.baseProjection n).lift) (leftVar n)) := by
    rw [at_old_value]
    exact .var _ scope
  have final : HasTerm (remainingPrefix Γ A B) (newest (n+2)) (weaken (weaken B)) := .var _ scope
  have beta := FamilyTransport.beta scope (formed.substitute projection)
    (family.substitute (projection.lift scope formed)) first previous
  rw [at_old_value] at beta
  rw [remainingProof_reads]
  exact .identityLeft ((family.weaken family).weaken (family.weaken family)) beta final

include base formed family in
/-- Both conversions preserve the original raw coordinate in every
    position. Thus arbitrary types and terms can move in both directions. -/
theorem conversion_substitutions :
    TypedSubstitution (remaining Γ A B) (ordinary Γ A B) Expr.var ∧
      TypedSubstitution (ordinary Γ A B) (remaining Γ A B) Expr.var := by
  let equal := remainingProof_converts base formed family
  let original := identityHypothesis_formed (.snoc base formed) family
  let pulled := remainingProof_formed base formed family
  exact ⟨convertedIdentity original pulled (remainingPrefix_formed base formed family) equal.symm,
    convertedIdentity pulled original (remainingPrefix_formed base formed family) equal⟩

include base formed family in
theorem fromOrdinary : TypedSubstitution (pathContext Γ A B) (ordinary Γ A B) (firstDiagonal A) := by
  have named := (firstDiagonal_typed base formed family).compose (conversion_substitutions base formed family).1
  have same : (firstDiagonal A).thenDo Expr.var = firstDiagonal A :=
    funext fun address => Expr.substitute_identity (firstDiagonal A address)
  simpa only [same] using named

end Typed

/-- Fixing the second path as well gives the original full
    two-field reflexivity substitution exactly. -/
theorem diagonal_fuses (A : Ty n) (B : Ty (n+1)) :
    (firstDiagonal A).thenDo (HoTTRaw.identityDiagonal B) = diagonal A B := by
  funext address
  refine Fin.cases rfl ?_ address
  intro previous
  refine Fin.cases rfl ?_ previous
  intro earlier
  refine Fin.cases rfl ?_ earlier
  intro outer
  change ((weaken (weaken (weaken (HoTTRaw.identityDiagonal A outer)))).substitute (HoTTRaw.identityDiagonal B)) =
    (HoTTRaw.identityDiagonal A outer).substitute (Substitution.projection (n+1))
  change ((weaken (weaken (weaken (HoTTRaw.identityDiagonal A outer)))).substitute
    ((((Substitution.projection (n+1)).snoc (newest (n+1))).snoc (newest (n+1))).snoc
      (HoTTRaw.refl (weaken B) (newest (n+1))))) = _
  rw [weaken_snoc, weaken_snoc, weaken_snoc]

section InnerElimination

open HoTTComprehension (TelescopeContext TypeAt TermAt extend pullType relativePath pathInductionTerm
  pathInduction_typed pathInduction_beta)

variable {Γ : Context n} {A : Ty n} {B : Ty (n+1)}
  (base : WellFormed Γ) (formed : Formed Γ A) (family : Formed (Γ.snoc A) B)
  {motive : Ty (n+6)} (checked : Formed (pathContext Γ A B) motive)

private def firstEndpoint : TelescopeContext := ⟨n+1, Γ.snoc A, .snoc base formed⟩

private def fibreType : TypeAt (firstEndpoint base formed) := ⟨B, family⟩

private def innerMotive : TypeAt (HoTTComprehension.pathContext (fibreType base formed family)) :=
  ⟨motive.substitute (firstDiagonal A), checked.substitute (fromOrdinary base formed family)⟩

private theorem method_type :
    (pullType (innerMotive base formed family checked) (relativePath (fibreType base formed family)).refl).val =
      motive.substitute (diagonal A B) := by
  change (motive.substitute (firstDiagonal A)).substitute (HoTTRaw.identityDiagonal B) = _
  rw [Expr.substitute_comp, diagonal_fuses]

/-- Apply the actual one-family J to the original arbitrary motive
    with first path reflexive and the remaining path still generic. -/
def innerTerm (branch : Term (n+2)) : Term (n+4) :=
  pathInductionTerm (fibreType base formed family) (innerMotive base formed family checked) branch

theorem innerTerm_typed {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (motive.substitute (diagonal A B))) :
    HasTerm (ordinary Γ A B) (innerTerm base formed family checked branch) (motive.substitute (firstDiagonal A)) :=
  pathInduction_typed (fibreType base formed family) (innerMotive base formed family checked)
    ⟨branch, (method_type base formed family checked).symm ▸ method⟩

/-- The entire original method is recovered by a typed principal
    computation after the remaining family's actual reflexivity. -/
theorem innerTerm_beta {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (motive.substitute (diagonal A B))) :
    TypedPrincipalBeta ((Γ.snoc A).snoc B)
      ((innerTerm base formed family checked branch).substitute (HoTTRaw.identityDiagonal B))
      branch (motive.substitute (diagonal A B)) := by
  let read := method_type base formed family checked
  exact read ▸ pathInduction_beta (fibreType base formed family) (innerMotive base formed family checked)
    ⟨branch, read.symm ▸ method⟩

/-- In the literal pulled back context the same filler reads the same
    written term, by the identity-coordinate conversion. -/
theorem innerTerm_original {branch : Term (n+2)} (method : HasTerm ((Γ.snoc A).snoc B) branch (motive.substitute (diagonal A B))) :
    HasTerm (remaining Γ A B) (innerTerm base formed family checked branch) (motive.substitute (firstDiagonal A)) := by
  have reads := (innerTerm_typed base formed family checked method).substitute
    (conversion_substitutions base formed family).2
  simpa only [Expr.substitute_identity] using reads

end InnerElimination
end SyntacticCwF.HoTTJudgments.TwoFieldFirstReflexivity
