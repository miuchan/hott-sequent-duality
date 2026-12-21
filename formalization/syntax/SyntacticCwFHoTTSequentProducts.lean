import SyntacticCwFHoTTSequentIdentity

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Arguments Expr Substitution)

variable {n m : Nat}

theorem lift_termSection (map : Sub n m) (argument : Term m) :
    (map.lift).thenDo (Substitution.termSection argument) = map.snoc argument := by
  funext address
  exact Fin.cases rfl (fun earlier => HoTTRaw.weaken_termSection (map earlier) argument) address

@[simp] private theorem substitute_apply (map : Sub n m) (A : Ty n) (B : Ty (n+1)) (function argument : Term n) :
    (HoTTRaw.apply A B function argument).substitute map =
      HoTTRaw.apply (A.substitute map) (B.substitute map.lift) (function.substitute map) (argument.substitute map) :=
  Arguments.substitute_node (S := signature) .apply (.cons A (.cons B (.cons function (.cons argument .nil)))) map

/-- The written product head uses the new function variable and the old
    argument, with the domain and dependent codomain reindexed as written. -/
def piHeadTerm (A : Ty n) (B : Ty (n+1)) (argument : Term n) : Term (n+1) :=
  let p := projection n
  HoTTRaw.apply (A.substitute p) (B.substitute p.lift) (newest n) (argument.substitute p)

def piHeadResult (B : Ty (n+1)) (argument : Term n) : Ty (n+1) :=
  B.substitute ((projection n).snoc (argument.substitute (projection n)))

/-- The product head is typed in the actual one-hypothesis extension.
    Its result family takes the supplied argument in the dependent codomain. -/
def piHead {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {argument : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argumentAt : HasTerm Γ argument A) :
    EliminatorHead Γ (HoTTRaw.pi A B) (piHeadResult B argument) := by
  let P := HoTTRaw.pi A B
  let p := projection n
  have principal : Formed Γ P := .pi domain codomain
  have extended : WellFormed (Γ.snoc P) := .snoc base principal
  have projected : TypedSubstitution Γ (Γ.snoc P) p := .project principal
  have BAt := codomain.substitute (projected.lift extended domain)
  have variableRead : HasTerm (Γ.snoc P) (newest n) (P.substitute p) := by
    rw [substitute_projection]
    exact .var 0 extended
  have functionAt : HasTerm (Γ.snoc P) (newest n) (HoTTRaw.pi (A.substitute p) (B.substitute p.lift)) := by
    have reads : P.substitute p = HoTTRaw.pi (A.substitute p) (B.substitute p.lift) := HoTTRaw.substitute_pi p A B
    rw [← reads]
    exact variableRead
  have result := HasTerm.apply (domain.substitute projected) BAt functionAt (argumentAt.substitute projected)
  rw [Expr.substitute_comp, lift_termSection] at result
  exact ⟨piHeadTerm A B argument, result⟩

theorem piHead_cut_term (A : Ty n) (B : Ty (n+1)) (argument function : Term n) :
    (piHeadTerm A B argument).substitute (Substitution.termSection function) = HoTTRaw.apply A B function argument := by
  have codomainRead : (B.substitute (projection n).lift).substitute (Substitution.termSection function).lift = B :=
    cancel_projection_under 1 B function
  unfold piHeadTerm
  rw [substitute_apply, codomainRead, cancel_projection, cancel_projection]
  rfl

theorem piHead_cut_result (B : Ty (n+1)) (argument function : Term n) :
    (piHeadResult B argument).substitute (Substitution.termSection function) = B.substitute (Substitution.termSection argument) := by
  have reads : (((projection n).snoc (argument.substitute (projection n))).thenDo (Substitution.termSection function)) =
      Substitution.termSection argument := by
    funext address
    exact Fin.cases (cancel_projection argument function) (fun _ => rfl) address
  unfold piHeadResult
  rw [Expr.substitute_comp, reads]

/-- Read the typed cut of the product head as the original dependent application. -/
theorem piHead_cut {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {argument function : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argumentAt : HasTerm Γ argument A)
    (functionAt : HasTerm Γ function (HoTTRaw.pi A B)) :
    HasTerm Γ (HoTTRaw.apply A B function argument) (B.substitute (Substitution.termSection argument)) := by
  let head := piHead base domain codomain argumentAt
  have read := head.cut base (.pi domain codomain) functionAt
  change HasTerm Γ ((piHeadTerm A B argument).substitute (Substitution.termSection function))
    ((piHeadResult B argument).substitute (Substitution.termSection function)) at read
  rw [piHead_cut_term, piHead_cut_result] at read
  exact read

private abbrev doubleProjection (n : Nat) : Sub n (n+2) := (projection n).thenDo (projection (n+1))

private theorem doubleProjection_exchange (map : Sub n m) :
    (doubleProjection n).thenDo (map.under 2) = map.thenDo (doubleProjection m) := by
  funext address
  change weaken (weaken (map address)) = (map address).substitute (doubleProjection m)
  rw [← Expr.substitute_comp, substitute_projection, substitute_projection]

private theorem substitute_pair (map : Sub n m) (A : Ty n) (B : Ty (n+1)) (a b : Term n) :
    (HoTTRaw.pair A B a b).substitute map =
      HoTTRaw.pair (A.substitute map) (B.substitute map.lift) (a.substitute map) (b.substitute map) :=
  Arguments.substitute_node (S := signature) .pair (.cons A (.cons B (.cons a (.cons b .nil)))) map

/-- The raw sum motive map commutes with substitution through the two
    component binders, keeping the actual annotated pair. -/
theorem sumBranchMap_exchange (A : Ty n) (B : Ty (n+1)) (map : Sub n m) :
    map.lift.thenDo (sumBranchMap (A.substitute map) (B.substitute map.lift)) =
      (sumBranchMap A B).thenDo (map.under 2) := by
  let old := doubleProjection n
  let later := doubleProjection m
  have outer := doubleProjection_exchange map
  have inner : old.lift.thenDo (map.under 2).lift = map.lift.thenDo later.lift :=
    (Substitution.lift_thenDo old (map.under 2)).symm.trans
      ((congrArg Substitution.lift outer).trans (Substitution.lift_thenDo map later))
  have domainRead : (A.substitute old).substitute (map.under 2) = (A.substitute map).substitute later :=
    (Expr.substitute_comp old (map.under 2) A).trans
      ((congrArg (fun sub => A.substitute sub) outer).trans (Expr.substitute_comp map later A).symm)
  have codomainRead : (B.substitute old.lift).substitute (map.under 2).lift = (B.substitute map.lift).substitute later.lift :=
    (Expr.substitute_comp old.lift (map.under 2).lift B).trans
      ((congrArg (fun sub => B.substitute sub) inner).trans (Expr.substitute_comp map.lift later.lift B).symm)
  funext address
  refine Fin.cases ?_ (fun earlier => ?_) address
  · change HoTTRaw.pair ((A.substitute map).substitute later) ((B.substitute map.lift).substitute later.lift)
        (.var (0 : Fin (m+1)).succ) (.var 0) =
      (HoTTRaw.pair (A.substitute old) (B.substitute old.lift) (.var (0 : Fin (n+1)).succ) (.var 0)).substitute (map.under 2)
    rw [substitute_pair, domainRead, codomainRead]
    rfl
  · change (weaken (map earlier)).substitute (sumBranchMap (A.substitute map) (B.substitute map.lift)) =
      (old earlier).substitute (map.under 2)
    rw [Expr.substitute_rename]
    exact congrFun outer.symm earlier

@[simp] private theorem substitute_sigmaElim (map : Sub n m) (A : Ty n) (B C : Ty (n+1)) (branch : Term (n+2)) (principal : Term n) :
    (HoTTRaw.sigmaElim A B C branch principal).substitute map =
      HoTTRaw.sigmaElim (A.substitute map) (B.substitute map.lift) (C.substitute map.lift)
        (branch.substitute (map.under 2)) (principal.substitute map) :=
  HoTTRaw.substitute_sigmaElim map A B C branch principal

/-- The translated sum head has the original motive, including the exact
    motive substitution of the original dependent branch. -/
def sigmaHead {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (branchAt : HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) :
    EliminatorHead Γ (HoTTRaw.sigma A B) C := by
  let P := HoTTRaw.sigma A B
  let p := projection n
  have principal : Formed Γ P := .sigma domain codomain
  have extended : WellFormed (Γ.snoc P) := .snoc base principal
  have projected : TypedSubstitution Γ (Γ.snoc P) p := .project principal
  have AAt := domain.substitute projected
  have domainLift := projected.lift extended domain
  have BAt := codomain.substitute domainLift
  have Preads : P.substitute p = HoTTRaw.sigma (A.substitute p) (B.substitute p.lift) := HoTTRaw.substitute_sigma p A B
  have motiveRead := motive.substitute (projected.lift extended principal)
  have CAt : Formed ((Γ.snoc P).snoc (HoTTRaw.sigma (A.substitute p) (B.substitute p.lift))) (C.substitute p.lift) := by
    rw [← Preads]
    exact motiveRead
  have branchRead := branchAt.substitute (domainLift.lift (.snoc extended AAt) codomain)
  have nextBranch : HasTerm (((Γ.snoc P).snoc (A.substitute p)).snoc (B.substitute p.lift))
      (branch.substitute (p.under 2))
      ((C.substitute p.lift).substitute (sumBranchMap (A.substitute p) (B.substitute p.lift))) := by
    rw [Expr.substitute_comp, sumBranchMap_exchange A B p, ← Expr.substitute_comp]
    exact branchRead
  have variableRead : HasTerm (Γ.snoc P) (newest n) (HoTTRaw.sigma (A.substitute p) (B.substitute p.lift)) := by
    rw [← Preads, substitute_projection]
    exact .var 0 extended
  have reads : (C.substitute p.lift).substitute (Substitution.termSection (newest n)) = C := by
    rw [Expr.substitute_comp, Substitution.lift_projection_section, Expr.substitute_identity]
  have head := HasTerm.sigmaElim AAt BAt CAt nextBranch variableRead
  rw [reads] at head
  exact ⟨sigmaHeadTerm A B C branch, head⟩

theorem sigmaHead_cut_term (A : Ty n) (B C : Ty (n+1)) (branch : Term (n+2)) (p : Term n) :
    (sigmaHeadTerm A B C branch).substitute (Substitution.termSection p) = HoTTRaw.sigmaElim A B C branch p := by
  have codomainRead : (B.substitute (projection n).lift).substitute (Substitution.termSection p).lift = B :=
    cancel_projection_under 1 B p
  have motiveRead : (C.substitute (projection n).lift).substitute (Substitution.termSection p).lift = C :=
    cancel_projection_under 1 C p
  unfold sigmaHeadTerm
  rw [substitute_sigmaElim, cancel_projection, codomainRead, motiveRead, cancel_projection_under 2 branch p]
  rfl

/-- Reading the typed section-cut recovers the original dependent sum
    eliminator at the motive evaluated on the supplied pair. -/
theorem sigmaHead_cut {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (branchAt : HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (principalAt : HasTerm Γ p (HoTTRaw.sigma A B)) :
    HasTerm Γ (HoTTRaw.sigmaElim A B C branch p) (C.substitute (Substitution.termSection p)) := by
  let head := sigmaHead base domain codomain motive branchAt
  have read := head.cut base (.sigma domain codomain) principalAt
  change HasTerm Γ ((sigmaHeadTerm A B C branch).substitute (Substitution.termSection p))
    (C.substitute (Substitution.termSection p)) at read
  rw [sigmaHead_cut_term] at read
  exact read

/-- Substitution through the principal variable reindexes each product
    head annotation in its own scope. -/
theorem piHead_exchange (map : Sub n m) (A : Ty n) (B : Ty (n+1)) (argument : Term n) :
    (piHeadTerm A B argument).substitute map.lift =
      piHeadTerm (A.substitute map) (B.substitute map.lift) (argument.substitute map) := by
  have codomainRead : (B.substitute (projection n).lift).substitute map.lift.lift =
      (B.substitute map.lift).substitute (projection m).lift := reindex_projection_under 1 B map
  unfold piHeadTerm
  rw [substitute_apply, reindex_projection A map, codomainRead, reindex_projection argument map]
  rfl

theorem piHead_result_exchange (map : Sub n m) (B : Ty (n+1)) (argument : Term n) :
    (piHeadResult B argument).substitute map.lift = piHeadResult (B.substitute map.lift) (argument.substitute map) := by
  let first := (projection n).snoc (argument.substitute (projection n))
  let next := (projection m).snoc ((argument.substitute map).substitute (projection m))
  have tupleRead : first.thenDo map.lift = map.lift.thenDo next := by
    funext address
    refine Fin.cases (reindex_projection argument map) (fun earlier => ?_) address
    change weaken (map earlier) = (weaken (map earlier)).substitute next
    exact ((Expr.substitute_rename Fin.succ next (map earlier)).trans (substitute_projection (map earlier))).symm
  unfold piHeadResult
  rw [Expr.substitute_comp, Expr.substitute_comp, tupleRead]

/-- The actual dependent sum motive and branch reindex under their
    different binders in the translated head. -/
theorem sigmaHead_exchange (map : Sub n m) (A : Ty n) (B C : Ty (n+1)) (branch : Term (n+2)) :
    (sigmaHeadTerm A B C branch).substitute map.lift =
      sigmaHeadTerm (A.substitute map) (B.substitute map.lift) (C.substitute map.lift) (branch.substitute (map.under 2)) := by
  have codomainRead : (B.substitute (projection n).lift).substitute map.lift.lift =
      (B.substitute map.lift).substitute (projection m).lift := reindex_projection_under 1 B map
  have motiveRead : (C.substitute (projection n).lift).substitute map.lift.lift =
      (C.substitute map.lift).substitute (projection m).lift := reindex_projection_under 1 C map
  unfold sigmaHeadTerm
  rw [substitute_sigmaElim, reindex_projection A map, codomainRead, motiveRead, reindex_projection_under 2 branch map]
  rfl

/-- The principal cut with an abstraction is the already typed product
    beta step, at the actual substituted result of the head. -/
theorem piHead_principalCut {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {argument : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (bodyAt : HasTerm (Γ.snoc A) body B) (argumentAt : HasTerm Γ argument A) :
    TypedPrincipalBeta Γ ((piHeadTerm A B argument).substitute (Substitution.termSection (HoTTRaw.lambda A B body)))
      (body.substitute (Substitution.termSection argument))
      ((piHeadResult B argument).substitute (Substitution.termSection (HoTTRaw.lambda A B body))) := by
  rw [piHead_cut_term, piHead_cut_result]
  exact pi_beta base domain codomain bodyAt argumentAt

/-- The principal cut with a pair substitutes its two components into the
    original checked sum branch. -/
theorem sigmaHead_principalCut {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (branchAt : HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (aAt : HasTerm Γ a A) (bAt : HasTerm Γ b (B.substitute (Substitution.termSection a))) :
    TypedPrincipalBeta Γ ((sigmaHeadTerm A B C branch).substitute (Substitution.termSection (HoTTRaw.pair A B a b)))
      (branch.substitute (sumArguments a b)) (C.substitute (Substitution.termSection (HoTTRaw.pair A B a b))) := by
  rw [sigmaHead_cut_term]
  exact sigma_beta base domain codomain motive branchAt aAt bAt

end SyntacticCwF.HoTTSequent
