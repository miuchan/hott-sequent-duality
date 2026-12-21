import SyntacticCwFHoTTSequentStructuralRoundtrip
import SyntacticCwFHoTTProductEta

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n}

def TermDerivation.sumReduct {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b (B.substitute (Substitution.termSection a))) :
    TermDerivation Γ (branch.substitute (sumArguments a b)) (C.substitute (Substitution.termSection (HoTTRaw.pair A B a b))) :=
  let tuple : TermTuple ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    .pair codomain (TermTuple.termSection base domain first) next
  (method.substitute tuple).relabel rfl
    ((Expr.substitute_comp (sumBranchMap A B) (sumArguments a b) C).trans
      (congrArg (fun map => C.substitute map) (sumBranchMap_arguments A B a b)))

def TermDerivation.identityReduct {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (point : TermDerivation Γ a A) :
    TermDerivation Γ (branch.substitute (Substitution.termSection a)) (C.substitute (identityArguments a a (HoTTRaw.refl A a))) :=
  (method.substitute (TermTuple.termSection base type point)).relabel rfl
    ((Expr.substitute_comp (HoTTRaw.identityDiagonal A) (Substitution.termSection a) C).trans
      (congrArg (fun map => C.substitute map) (identityArguments_refl A a).symm))

@[simp] theorem TermDerivation.compile_sumReduct {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (first : TermDerivation Γ a A) (next : TermDerivation Γ b (B.substitute (Substitution.termSection a))) :
    (method.sumReduct base domain codomain first next).compile = Proof.sumContract base domain codomain method.compile first.compile next.compile := by
  let tuple : TermTuple ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    .pair codomain (TermTuple.termSection base domain first) next
  let annotated : SubstitutionProof ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    .pair codomain (SubstitutionProof.termSection base domain first.compile) next.compile
  have reads : tuple.compile = annotated := by
    change SubstitutionProof.pair codomain (TermTuple.termSection base domain first).compile next.compile = _
    rw [TermTuple.compile_termSection]
    rfl
  let result := (Expr.substitute_comp (sumBranchMap A B) (sumArguments a b) C).trans
    (congrArg (fun map => C.substitute map) (sumBranchMap_arguments A B a b))
  calc
    _ = (method.compile.substitute tuple.compile).relabel rfl result :=
      TermDerivation.compile_relabel rfl result (method.substitute tuple)
    _ = _ := congrArg (fun proof => (method.compile.substitute proof).relabel rfl result) reads

@[simp] theorem TermDerivation.compile_identityReduct {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A)
    (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (point : TermDerivation Γ a A) :
    (method.identityReduct base type point).compile = Proof.identityContract base type method.compile point.compile := by
  unfold TermDerivation.identityReduct Proof.identityContract
  rw [TermDerivation.compile_relabel]
  simp only [TermDerivation.compile, TermTuple.compile_termSection]

/-- Principal computation on independently generated lexical term trees. -/
inductive PrincipalTermStep : {n : Nat} → {Γ : Context n} → {A : Ty n} → {first next : Term n} →
    TermDerivation Γ first A → TermDerivation Γ next A → Prop where
  | pi {n : Nat} {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {a : Term n}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (method : TermDerivation (Γ.snoc A) body B) (argument : TermDerivation Γ a A) :
      PrincipalTermStep (.apply domain codomain (.lambda domain codomain method) argument)
        (method.substitute (TermTuple.termSection base domain argument))
  | sigma {n : Nat} {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
      (first : TermDerivation Γ a A) (next : TermDerivation Γ b (B.substitute (Substitution.termSection a))) :
      PrincipalTermStep (.sigmaElim domain codomain motive method (.pair domain codomain first next))
        (method.sumReduct base domain codomain first next)
  | j {n : Nat} {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
      (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (point : TermDerivation Γ a A) :
      PrincipalTermStep (.j type motive method point point (.refl type point)) (method.identityReduct base type point)

/-- Compiling a principal lexical redex and its actual reduct gives the
    corresponding primitive sequent reduction, with exactly the same result type. -/
theorem PrincipalTermStep.compile {A : Ty n} {a b : Term n} {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (step : PrincipalTermStep first next) : PrincipalCut first.compile next.compile := by
  cases step with
  | pi base domain codomain method argument =>
    simpa only [TermDerivation.compile, TermTuple.compile_termSection] using
      (PrincipalCut.pi base domain codomain method.compile argument.compile)
  | sigma base domain codomain motive method first next =>
    simpa only [TermDerivation.compile, TermDerivation.compile_sumReduct] using
      (PrincipalCut.sigma base domain codomain motive method.compile first.compile next.compile)
  | j base type motive method point =>
    simpa only [TermDerivation.compile, TermDerivation.compile_identityReduct] using
      (PrincipalCut.j base type motive method.compile point.compile)

end SyntacticCwF.HoTTSequent
