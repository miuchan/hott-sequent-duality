import SyntacticCwFHoTTCoreComputation

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Kind Substitution)

variable {n m : Nat}

/-- A sequent head with one principal hypothesis, read as a checked term
    in the extended context and at its actual dependent result family. -/
structure EliminatorHead (Γ : Context n) (principal : Ty n) (result : Ty (n+1)) where
  term : Term (n+1)
  checked : HasTerm (Γ.snoc principal) term result

/-- Cutting the head with a typed term uses its actual section. -/
theorem EliminatorHead.cut {Γ : Context n} {principal : Ty n} {result : Ty (n+1)}
    (head : EliminatorHead Γ principal result) (base : WellFormed Γ) (formed : Formed Γ principal)
    {value : Term n} (valueAt : HasTerm Γ value principal) :
    HasTerm Γ (head.term.substitute (Substitution.termSection value)) (result.substitute (Substitution.termSection value)) :=
  head.checked.substitute (TypedSubstitution.termSection base formed valueAt)

/-- Projection cancels its section through any number of intervening binders. -/
theorem cancel_projection_under {sort : Kind} (count : Nat) (expression : Expr signature (n+count) sort) (value : Term n) :
    (expression.substitute ((Substitution.projection (S := signature) n).under count)).substitute
      ((Substitution.termSection value).under count) = expression := by
  rw [Expr.substitute_comp, ← Substitution.under_thenDo, Substitution.projection_section,
    Substitution.under_identity, Expr.substitute_identity]

abbrev projection (n : Nat) : Sub n (n+1) := Substitution.projection n

@[simp] theorem cancel_projection {sort : Kind} (expression : Expr signature n sort) (value : Term n) :
    (expression.substitute (projection n)).substitute (Substitution.termSection value) = expression :=
  cancel_projection_under 0 expression value

private theorem identityHypothesis_lifted (A : Ty n) (map : Sub n m) :
    (identityHypothesis A).substitute (map.under 2) = identityHypothesis (A.substitute map) := by
  unfold identityHypothesis
  change (HoTTRaw.identity (weaken (weaken A)) _ _).substitute map.lift.lift = _
  rw [substitute_identityType, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  rfl

/-- The raw lifted substitution and the raw projection commute. -/
theorem projection_exchange (map : Sub n m) : (projection n).thenDo map.lift = map.thenDo (projection m) := by
  funext address
  exact (substitute_projection (map address)).symm

/-- Head annotations weaken and reindex in either order through their
    own binders. -/
theorem reindex_projection_under {sort : Kind} (count : Nat) (expression : Expr signature (n+count) sort) (map : Sub n m) :
    (expression.substitute ((projection n).under count)).substitute (map.lift.under count) =
      (expression.substitute (map.under count)).substitute ((projection m).under count) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, ← Substitution.under_thenDo, ← Substitution.under_thenDo,
    projection_exchange]

theorem reindex_projection {sort : Kind} (expression : Expr signature n sort) (map : Sub n m) :
    (expression.substitute (projection n)).substitute map.lift =
      (expression.substitute map).substitute (projection m) :=
  reindex_projection_under 0 expression map

/-- Lift a checked substitution through the three declarations of the
    actual identity motive context. -/
theorem identityContext_lift {Γ : Context n} {Δ : Context m} {A : Ty n} {map : Sub n m}
    (base : WellFormed Γ) (target : WellFormed Δ) (formed : Formed Γ A) (checked : TypedSubstitution Γ Δ map) :
    TypedSubstitution (identityContext Γ A) (identityContext Δ (A.substitute map)) (map.under 3) := by
  have reindexed := formed.substitute checked
  have first := checked.lift target formed
  have firstContext := target.snoc reindexed
  have second := first.lift firstContext (formed.weaken formed)
  rw [HoTTRaw.weaken_lift] at second
  have secondContext := firstContext.snoc (reindexed.weaken reindexed)
  have third := second.lift secondContext (identityHypothesis_formed base formed)
  change TypedSubstitution (identityContext Γ A)
    (((Δ.snoc (A.substitute map)).snoc (weaken (A.substitute map))).snoc ((identityHypothesis A).substitute (map.under 2)))
    (map.under 3) at third
  rw [identityHypothesis_lifted] at third
  exact third

/-- Lifting the old base through the motive and then evaluating its three
    arguments reads the base and arguments as one simultaneous tuple. -/
theorem identityArguments_lifted (map : Sub n m) (a b p : Term m) :
    (map.under 3).thenDo (identityArguments a b p) = (((map.snoc a).snoc b).snoc p) := by
  funext address
  refine Fin.cases rfl (fun ones => ?_) address
  refine Fin.cases rfl (fun twos => ?_) ones
  refine Fin.cases rfl (fun older => ?_) twos
  change ((((map older).rename Fin.succ).rename Fin.succ).rename Fin.succ).substitute (identityArguments a b p) = map older
  rw [Expr.rename_comp, Expr.rename_comp, Expr.substitute_rename]
  exact Expr.substitute_identity (map older)

theorem identityHead_arguments (a b : Term n) :
    ((projection n).under 3).thenDo (identityArguments (a.substitute (projection n)) (b.substitute (projection n)) (newest n)) =
      HoTTRaw.identityEndpoints a b := by
  rw [identityArguments_lifted, substitute_projection, substitute_projection]
  rfl

/-- The written identity eliminator in the context containing one
    principal proof variable. -/
def jHeadTerm (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) (a b : Term n) : Term (n+1) :=
  let p := projection n
  HoTTRaw.j (A.substitute p) (C.substitute (p.under 3)) (branch.substitute p.lift)
    (a.substitute p) (b.substitute p) (newest n)

/-- The dependent result of the `J` head is precisely the original motive
    read at the two weakened endpoints and the principal proof variable. -/
def jHead {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : HasTerm Γ a A) (right : HasTerm Γ b A) :
    EliminatorHead Γ (HoTTRaw.identity A a b) (C.substitute (HoTTRaw.identityEndpoints a b)) := by
  let P := HoTTRaw.identity A a b
  let p := projection n
  have principal : Formed Γ P := .identity formed left right
  have extended : WellFormed (Γ.snoc P) := .snoc base principal
  have projected : TypedSubstitution Γ (Γ.snoc P) p := .project principal
  have AAt := formed.substitute projected
  have motiveAt := motive.substitute (identityContext_lift base extended formed projected)
  have branchRead := branchAt.substitute (projected.lift extended formed)
  have newBranch : HasTerm ((Γ.snoc P).snoc (A.substitute p)) (branch.substitute p.lift)
      ((C.substitute (p.under 3)).substitute (HoTTRaw.identityDiagonal (A.substitute p))) := by
    rw [Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange, ← Expr.substitute_comp]
    exact branchRead
  have variableRead : HasTerm (Γ.snoc P) (newest n) (HoTTRaw.identity (A.substitute p) (a.substitute p) (b.substitute p)) := by
    rw [← substitute_identityType, substitute_projection]
    exact .var 0 extended
  have head := HasTerm.j AAt motiveAt newBranch (left.substitute projected) (right.substitute projected) variableRead
  rw [Expr.substitute_comp, identityHead_arguments] at head
  exact ⟨jHeadTerm A C branch a b, head⟩

/-- The cut of the translated `J` head is literally the original term
    eliminator, with the same annotations, motive and branch. -/
theorem jHead_cut_term (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) (a b p : Term n) :
    (jHeadTerm A C branch a b).substitute (Substitution.termSection p) = HoTTRaw.j A C branch a b p := by
  have branchRead : (branch.substitute (projection n).lift).substitute ((Substitution.termSection p).under 1) = branch :=
    cancel_projection_under 1 branch p
  unfold jHeadTerm
  rw [HoTTRaw.substitute_j, cancel_projection_under 3 C p, branchRead]
  simp only [cancel_projection]
  rfl

theorem jHead_cut_result (C : Ty (n+3)) (a b p : Term n) :
    (C.substitute (HoTTRaw.identityEndpoints a b)).substitute (Substitution.termSection p) =
      C.substitute (identityArguments a b p) := by
  rw [Expr.substitute_comp, identityArguments_section]

/-- Reading the actual typed section-cut in the original term calculus
    gives the original `J` judgment, by the two literal readback equations. -/
theorem jHead_cut {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (left : HasTerm Γ a A) (right : HasTerm Γ b A) (proofAt : HasTerm Γ p (HoTTRaw.identity A a b)) :
    HasTerm Γ (HoTTRaw.j A C branch a b p) (C.substitute (identityArguments a b p)) := by
  let head := jHead base formed motive branchAt left right
  have read := head.cut base (.identity formed left right) proofAt
  change HasTerm Γ ((jHeadTerm A C branch a b).substitute (Substitution.termSection p))
    ((C.substitute (HoTTRaw.identityEndpoints a b)).substitute (Substitution.termSection p)) at read
  rw [jHead_cut_term, jHead_cut_result] at read
  exact read

/-- Base substitution of the raw `J` head is its written head exchange. -/
theorem jHead_exchange (map : Sub n m) (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) (a b : Term n) :
    (jHeadTerm A C branch a b).substitute map.lift =
      jHeadTerm (A.substitute map) (C.substitute (map.under 3)) (branch.substitute map.lift) (a.substitute map) (b.substitute map) := by
  have domainRead := reindex_projection A map
  have motiveRead := reindex_projection_under 3 C map
  have branchRead : (branch.substitute (projection n).lift).substitute (map.lift.under 1) =
      (branch.substitute map.lift).substitute (projection m).lift := reindex_projection_under 1 branch map
  unfold jHeadTerm
  rw [HoTTRaw.substitute_j, domainRead, motiveRead, branchRead,
    reindex_projection a map, reindex_projection b map]
  rfl

/-- The result of the written head exchange reads the same dependent motive. -/
theorem jHead_result_exchange (map : Sub n m) (C : Ty (n+3)) (a b : Term n) :
    (C.substitute (HoTTRaw.identityEndpoints a b)).substitute map.lift =
      (C.substitute (map.under 3)).substitute (HoTTRaw.identityEndpoints (a.substitute map) (b.substitute map)) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityEndpoints_exchange]

/-- The principal cut of the actual `J` head is the checked reflexivity
    computation, at the cut's own result type. -/
theorem jHead_principalCut {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (branchAt : HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (aAt : HasTerm Γ a A) :
    TypedPrincipalBeta Γ ((jHeadTerm A C branch a a).substitute (Substitution.termSection (HoTTRaw.refl A a)))
      (branch.substitute (Substitution.termSection a))
      ((C.substitute (HoTTRaw.identityEndpoints a a)).substitute (Substitution.termSection (HoTTRaw.refl A a))) := by
  rw [jHead_cut_term, jHead_cut_result]
  exact j_beta base formed motive branchAt aAt

/-- A continuation after a checked head is the section substitution at
    that head in the actual result family. -/
theorem EliminatorHead.continue {Γ : Context n} {principal : Ty n} {result : Ty (n+1)}
    (head : EliminatorHead Γ principal result) (base : WellFormed Γ) (principalAt : Formed Γ principal)
    (resultAt : Formed (Γ.snoc principal) result) {body : Term (n+2)} {goal : Ty (n+2)}
    (checked : HasTerm ((Γ.snoc principal).snoc result) body goal) :
    HasTerm (Γ.snoc principal) (body.substitute (Substitution.termSection head.term))
      (goal.substitute (Substitution.termSection head.term)) :=
  checked.substitute (TypedSubstitution.termSection (base.snoc principalAt) resultAt head.checked)

/-- Cutting a head's continuation is the same substitution as first
    lifting the cut through the result variable and then supplying the
    already cut head. This applies to term and type continuations. -/
theorem continuation_cut {sort : Kind} (continuation : Expr signature (n+2) sort) (head : Term (n+1)) (value : Term n) :
    (continuation.substitute (Substitution.termSection head)).substitute (Substitution.termSection value) =
      (continuation.substitute (Substitution.termSection value).lift).substitute
        (Substitution.termSection (head.substitute (Substitution.termSection value))) := by
  rw [Expr.substitute_comp, Expr.substitute_comp, Substitution.section_exchange]

end SyntacticCwF.HoTTSequent
