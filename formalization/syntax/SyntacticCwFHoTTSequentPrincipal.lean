import SyntacticCwFHoTTSequentSyntax

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ : Context n}

/-- Supply a proof to the last variable by an actual sequent pairing. -/
def SubstitutionProof.termSection {A : Ty n} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (value : Proof Γ a A) :
    SubstitutionProof (Γ.snoc A) Γ (Substitution.termSection a) :=
  .pair type (.identity base) (value.relabel rfl (Expr.substitute_identity A).symm)

/-- The reduct of the sum cut extends the two-component branch by the
    actual typed tuple of the pair's arguments. -/
def Proof.sumContract {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (body : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (first : Proof Γ a A) (next : Proof Γ b (B.substitute (Substitution.termSection a))) :
    Proof Γ (branch.substitute (sumArguments a b)) (C.substitute (Substitution.termSection (HoTTRaw.pair A B a b))) :=
  let tuple : SubstitutionProof ((Γ.snoc A).snoc B) Γ (sumArguments a b) :=
    .pair codomain (SubstitutionProof.termSection base domain first) next
  (body.substitute tuple).relabel rfl
    ((Expr.substitute_comp (sumBranchMap A B) (sumArguments a b) C).trans
      (congrArg (fun sub => C.substitute sub) (sumBranchMap_arguments A B a b)))

/-- The reduct of the identity cut substitutes the reflexive endpoint
    into the original diagonal branch. -/
def Proof.identityContract {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
    (base : WellFormed Γ) (type : Formed Γ A)
    (body : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A))) (point : Proof Γ a A) :
    Proof Γ (branch.substitute (Substitution.termSection a)) (C.substitute (identityArguments a a (HoTTRaw.refl A a))) :=
  (body.substitute (SubstitutionProof.termSection base type point)).relabel rfl
    ((Expr.substitute_comp (HoTTRaw.identityDiagonal A) (Substitution.termSection a) C).trans
      (congrArg (fun sub => C.substitute sub) (identityArguments_refl A a).symm))

/-- A principal reduction on typed sequent proof trees. Every constructor
    starts at a cut of an actual head against its introduction. -/
inductive PrincipalCut : {n : Nat} → {Γ : Context n} → {A : Ty n} → {source target : Term n} →
    Proof Γ source A → Proof Γ target A → Prop where
  | pi {n : Nat} {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} {a : Term n}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (method : Proof (Γ.snoc A) body B) (argument : Proof Γ a A) :
      PrincipalCut
        (Proof.productEliminate base domain codomain (.lambda domain codomain method) argument)
        (method.substitute (SubstitutionProof.termSection base domain argument))
  | sigma {n : Nat} {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {a b : Term n}
      (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
      (first : Proof Γ a A) (next : Proof Γ b (B.substitute (Substitution.termSection a))) :
      PrincipalCut (Proof.sumEliminate base domain codomain motive method (.pair domain codomain first next))
        (Proof.sumContract base domain codomain method first next)
  | j {n : Nat} {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a : Term n}
      (base : WellFormed Γ) (type : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (point : Proof Γ a A) :
      PrincipalCut (Proof.identityEliminate base type motive method point point (.refl type point))
        (Proof.identityContract base type method point)

/-- Reading any principal cut gives the corresponding typed term beta step. -/
theorem PrincipalCut.read {A : Ty n} {source target : Term n} {first : Proof Γ source A} {next : Proof Γ target A}
    (step : PrincipalCut first next) : TypedPrincipalBeta Γ source target A := by
  refine ⟨?_, first.read, next.read⟩
  cases step with
  | pi => exact .pi _ _ _ _
  | sigma => exact .sigma _ _ _ _ _ _
  | j => exact .j _ _ _ _

/-- The term equation induced by an actual principal sequent cut. -/
theorem PrincipalCut.termEquality {A : Ty n} {source target : Term n} {first : Proof Γ source A} {next : Proof Γ target A}
    (step : PrincipalCut first next) : TermEquality Γ source target A :=
  let typed := step.read
  .beta typed.step typed.original typed.contracted

/-- Local structural expansions of sequent rules whose term readings are
    literally unchanged. Each expansion uses the actual section proof. -/
inductive StructuralExpansion : {n : Nat} → {Γ : Context n} → {A : Ty n} → {a : Term n} →
    Proof Γ a A → Proof Γ a A → Prop where
  | cut {n : Nat} {Γ : Context n} {P : Ty n} {R : Ty (n+1)} {head : Term (n+1)} {value : Term n}
      (base : WellFormed Γ) (type : Formed Γ P) (headProof : Proof (Γ.snoc P) head R) (valueProof : Proof Γ value P) :
      StructuralExpansion (.cut base type headProof valueProof)
        (headProof.substitute (SubstitutionProof.termSection base type valueProof))
  | continuation {n : Nat} {Γ : Context n} {R : Ty n} {K : Ty (n+1)} {head : Term n} {body : Term (n+1)}
      (base : WellFormed Γ) (type : Formed Γ R) (headProof : Proof Γ head R) (bodyProof : Proof (Γ.snoc R) body K) :
      StructuralExpansion (.continuation base type headProof bodyProof)
        (bodyProof.substitute (SubstitutionProof.termSection base type headProof))

end SyntacticCwF.HoTTSequent
