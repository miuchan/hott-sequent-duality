import SyntacticCwFHoTTSequentIdentityArgumentCongruence

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open HoTTProductEta (etaTermDerivation etaSequent etaTermDerivation_compile etaSequent_structural)
open RawBinders (Substitution)

/-- Computation generated on lexical term trees at a common written type.
    Formation and conversion in each enclosing position remain explicit. -/
inductive TermComputation : {n : Nat} → {Γ : Context n} → {A : Ty n} → {a b : Term n} →
    TermDerivation Γ a A → TermDerivation Γ b A → Prop where
  | structural {Γ : Context n} {A : Ty n} {a : Term n} {first next : TermDerivation Γ a A} :
      TermStructuralEq first next → TermComputation first next
  | symm {Γ : Context n} {A : Ty n} {a b : Term n} {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} :
      TermComputation first next → TermComputation next first
  | trans {Γ : Context n} {A : Ty n} {a b c : Term n} {first : TermDerivation Γ a A} {middle : TermDerivation Γ b A}
      {next : TermDerivation Γ c A} : TermComputation first middle → TermComputation middle next → TermComputation first next
  | beta {Γ : Context n} {A : Ty n} {a b : Term n} {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} :
      PrincipalTermStep first next → TermComputation first next
  | eta {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f : Term n}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B)) :
      TermComputation function (etaTermDerivation domain codomain function)
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a b : Term n} {map : Sub n m}
      {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} (tuple : TermTuple Γ Δ map) :
      TermComputation first next → TermComputation (first.substitute tuple) (next.substitute tuple)
  | convert {Γ : Context n} {A B : Ty n} {a b : Term n} {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
      (same : TypeEquality Γ A B) : TermComputation first next → TermComputation (.convert first same) (.convert next same)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term (n+1)}
      {first : TermDerivation (Γ.snoc A) a B} {next : TermDerivation (Γ.snoc A) b B}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
      TermComputation first next → TermComputation (.lambda domain codomain first) (.lambda domain codomain next)
  | applyFunction {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f g a : Term n}
      {first : TermDerivation Γ f (HoTTRaw.pi A B)} {next : TermDerivation Γ g (HoTTRaw.pi A B)}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argument : TermDerivation Γ a A) :
      TermComputation first next →
        TermComputation (.apply domain codomain first argument) (.apply domain codomain next argument)
  | pairSecond {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b c : Term n}
      {first : TermDerivation Γ b (B.substitute (Substitution.termSection a))}
      {next : TermDerivation Γ c (B.substitute (Substitution.termSection a))}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (entry : TermDerivation Γ a A) :
      TermComputation first next → TermComputation (.pair domain codomain entry first) (.pair domain codomain entry next)
  | sigmaMethod {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {a b : Term (n+2)} {p : Term n}
      {first : TermDerivation ((Γ.snoc A).snoc B) a (C.substitute (sumBranchMap A B))}
      {next : TermDerivation ((Γ.snoc A).snoc B) b (C.substitute (sumBranchMap A B))}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) (principal : TermDerivation Γ p (HoTTRaw.sigma A B)) :
      TermComputation first next →
        TermComputation (.sigmaElim domain codomain motive first principal) (.sigmaElim domain codomain motive next principal)
  | identityMethod {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {a b : Term (n+1)} {x y p : Term n}
      {first : TermDerivation (Γ.snoc A) a (C.substitute (HoTTRaw.identityDiagonal A))}
      {next : TermDerivation (Γ.snoc A) b (C.substitute (HoTTRaw.identityDiagonal A))}
      (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C) (left : TermDerivation Γ x A)
      (right : TermDerivation Γ y A) (path : TermDerivation Γ p (HoTTRaw.identity A x y)) :
      TermComputation first next → TermComputation (.j domain motive first left right path) (.j domain motive next left right path)
  | applyArgument {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f a b : Term n}
      {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : TermDerivation Γ f (HoTTRaw.pi A B))
      (result : TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b))) :
      TermComputation first next → TermComputation (.apply domain codomain function first)
        (.convert (.apply domain codomain function next) result.symm)
  | pairFirst {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b c : Term n}
      {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (entry : TermDerivation Γ c (B.substitute (Substitution.termSection a)))
      (fibre : TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b))) :
      TermComputation first next → TermComputation (.pair domain codomain first entry)
        (.pair domain codomain next (.convert entry fibre))
  | sigmaPrincipal {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p q : Term n}
      {first : TermDerivation Γ p (HoTTRaw.sigma A B)} {next : TermDerivation Γ q (HoTTRaw.sigma A B)}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
      (result : TypeEquality Γ (C.substitute (Substitution.termSection p)) (C.substitute (Substitution.termSection q))) :
      TermComputation first next → TermComputation (.sigmaElim domain codomain motive method first)
        (.convert (.sigmaElim domain codomain motive method next) result.symm)
  | identityArguments {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a a' b b' p p' : Term n}
      {left : TermDerivation Γ a A} {left' : TermDerivation Γ a' A}
      {right : TermDerivation Γ b A} {right' : TermDerivation Γ b' A}
      {path : TermDerivation Γ p (HoTTRaw.identity A a b)} {path' : TermDerivation Γ p' (HoTTRaw.identity A a b)}
      (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
      (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
      TermComputation left left' → TermComputation right right' → TermComputation path path' →
      TermComputation (.j domain motive method left right path)
        (TermDerivation.jChangedArguments domain motive method left' right' path' first second proof)
  | piCodeBody {Γ : Context n} {u : Term n} {a b : Term (n+1)}
      {first : TermDerivation (Γ.snoc (HoTTRaw.decode u)) a HoTTRaw.universeType}
      {next : TermDerivation (Γ.snoc (HoTTRaw.decode u)) b HoTTRaw.universeType}
      (code : TermDerivation Γ u HoTTRaw.universeType) :
      TermComputation first next → TermComputation (.piCode code first) (.piCode code next)
  | sigmaCodeBody {Γ : Context n} {u : Term n} {a b : Term (n+1)}
      {first : TermDerivation (Γ.snoc (HoTTRaw.decode u)) a HoTTRaw.universeType}
      {next : TermDerivation (Γ.snoc (HoTTRaw.decode u)) b HoTTRaw.universeType}
      (code : TermDerivation Γ u HoTTRaw.universeType) :
      TermComputation first next → TermComputation (.sigmaCode code first) (.sigmaCode code next)


  /-- Witnesses of a literal written judgment are interchangeable in the
      judgmental computation quotient. -/
  | written {Γ : Context n} {a : Term n} {A : Ty n}
      (first next : TermDerivation Γ a A) : TermComputation first next
  | applyAnnotations {Γ : Context n} {D D' R : Ty n} {B B' : Ty (n+1)} {f f' a a' : Term n}
      {leftFn : TermDerivation Γ f (HoTTRaw.pi D B)} {rightFn : TermDerivation Γ f' (HoTTRaw.pi D B)}
      {leftArg : TermDerivation Γ a D} {rightArg : TermDerivation Γ a' D}
      (domains : TypeEquality Γ D D') (codomains : TypeEquality (Γ.snoc D) B B')
      (first : TermDerivation Γ (HoTTRaw.apply D B f a) R) (next : TermDerivation Γ (HoTTRaw.apply D' B' f' a') R) :
      TermComputation leftFn rightFn → TermComputation leftArg rightArg → TermComputation first next
  | reflAnnotations {Γ : Context n} {D D' R : Ty n} {a b : Term n}
      {leftPoint : TermDerivation Γ a D} {rightPoint : TermDerivation Γ b D}
      (domains : TypeEquality Γ D D')
      (first : TermDerivation Γ (HoTTRaw.refl D a) R) (next : TermDerivation Γ (HoTTRaw.refl D' b) R) :
      TermComputation leftPoint rightPoint → TermComputation first next
  | piCodeDomain {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)}
      {leftDomain : TermDerivation Γ a HoTTRaw.universeType} {rightDomain : TermDerivation Γ a' HoTTRaw.universeType}
      {leftBody : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType}
      {rightBody : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b' HoTTRaw.universeType}
      (newBody : TermDerivation (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType) :
      TermComputation leftDomain rightDomain → TermComputation leftBody rightBody →
        TermComputation (.piCode leftDomain leftBody) (.piCode rightDomain newBody)
  | sigmaCodeDomain {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)}
      {leftDomain : TermDerivation Γ a HoTTRaw.universeType} {rightDomain : TermDerivation Γ a' HoTTRaw.universeType}
      {leftBody : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType}
      {rightBody : TermDerivation (Γ.snoc (HoTTRaw.decode a)) b' HoTTRaw.universeType}
      (newBody : TermDerivation (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType) :
      TermComputation leftDomain rightDomain → TermComputation leftBody rightBody →
        TermComputation (.sigmaCode leftDomain leftBody) (.sigmaCode rightDomain newBody)
  /-- Compare the written coordinates of the two tuples at the lookup
      types reindexed by the first tuple. -/
  | reindexEqual {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f g : Sub n m}
      (body : TermDerivation Γ a A) (first : TermTuple Γ Δ f) (next : TermTuple Γ Δ g)
      (result : TypeEquality Δ (A.substitute f) (A.substitute g))
      {left : ∀ i, TermDerivation Δ (f i) ((Γ.lookup i).substitute f)}
      {right : ∀ i, TermDerivation Δ (g i) ((Γ.lookup i).substitute f)} :
      (∀ i, TermComputation (left i) (right i)) →
        TermComputation (body.substitute first) (.convert (body.substitute next) result.symm)

/-- The sequent relation starts from the actual principal cuts and sequent
    eta expansion, and has compatible closure through the written rules. -/
inductive ProofComputation : {n : Nat} → {Γ : Context n} → {A : Ty n} → {a b : Term n} →
    Proof Γ a A → Proof Γ b A → Prop where
  | structural {Γ : Context n} {A : Ty n} {a : Term n} {first next : Proof Γ a A} :
      StructuralProofEq first next → ProofComputation first next
  | symm {Γ : Context n} {A : Ty n} {a b : Term n} {first : Proof Γ a A} {next : Proof Γ b A} :
      ProofComputation first next → ProofComputation next first
  | trans {Γ : Context n} {A : Ty n} {a b c : Term n} {first : Proof Γ a A} {middle : Proof Γ b A}
      {next : Proof Γ c A} : ProofComputation first middle → ProofComputation middle next → ProofComputation first next
  | beta {Γ : Context n} {A : Ty n} {a b : Term n} {first : Proof Γ a A} {next : Proof Γ b A} :
      PrincipalCut first next → ProofComputation first next
  | eta {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f : Term n}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : Proof Γ f (HoTTRaw.pi A B)) :
      ProofComputation function (etaSequent domain codomain function)
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a b : Term n} {map : Sub n m}
      {first : Proof Γ a A} {next : Proof Γ b A} (tuple : SubstitutionProof Γ Δ map) :
      ProofComputation first next → ProofComputation (first.substitute tuple) (next.substitute tuple)
  | convert {Γ : Context n} {A B : Ty n} {a b : Term n} {first : Proof Γ a A} {next : Proof Γ b A}
      (same : TypeEquality Γ A B) : ProofComputation first next → ProofComputation (.convert first same) (.convert next same)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term (n+1)}
      {first : Proof (Γ.snoc A) a B} {next : Proof (Γ.snoc A) b B}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) :
      ProofComputation first next → ProofComputation (.lambda domain codomain first) (.lambda domain codomain next)
  | applyFunction {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f g a : Term n}
      {first : Proof Γ f (HoTTRaw.pi A B)} {next : Proof Γ g (HoTTRaw.pi A B)}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argument : Proof Γ a A) :
      ProofComputation first next →
        ProofComputation (Proof.productEliminate (formed_context domain) domain codomain first argument)
          (Proof.productEliminate (formed_context domain) domain codomain next argument)
  | pairSecond {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b c : Term n}
      {first : Proof Γ b (B.substitute (Substitution.termSection a))}
      {next : Proof Γ c (B.substitute (Substitution.termSection a))}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (entry : Proof Γ a A) :
      ProofComputation first next → ProofComputation (.pair domain codomain entry first) (.pair domain codomain entry next)
  | sigmaMethod {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {a b : Term (n+2)} {p : Term n}
      {first : Proof ((Γ.snoc A).snoc B) a (C.substitute (sumBranchMap A B))}
      {next : Proof ((Γ.snoc A).snoc B) b (C.substitute (sumBranchMap A B))}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) (principal : Proof Γ p (HoTTRaw.sigma A B)) :
      ProofComputation first next →
        ProofComputation (Proof.sumEliminate (formed_context domain) domain codomain motive first principal)
          (Proof.sumEliminate (formed_context domain) domain codomain motive next principal)
  | identityMethod {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {a b : Term (n+1)} {x y p : Term n}
      {first : Proof (Γ.snoc A) a (C.substitute (HoTTRaw.identityDiagonal A))}
      {next : Proof (Γ.snoc A) b (C.substitute (HoTTRaw.identityDiagonal A))}
      (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C) (left : Proof Γ x A)
      (right : Proof Γ y A) (path : Proof Γ p (HoTTRaw.identity A x y)) :
      ProofComputation first next →
        ProofComputation (Proof.identityEliminate (formed_context domain) domain motive first left right path)
          (Proof.identityEliminate (formed_context domain) domain motive next left right path)
  | applyArgument {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f a b : Term n}
      {first : Proof Γ a A} {next : Proof Γ b A}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : Proof Γ f (HoTTRaw.pi A B))
      (result : TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b))) :
      ProofComputation first next → ProofComputation (Proof.productEliminate (formed_context domain) domain codomain function first)
        (.convert (Proof.productEliminate (formed_context domain) domain codomain function next) result.symm)
  | pairFirst {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b c : Term n}
      {first : Proof Γ a A} {next : Proof Γ b A}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
      (entry : Proof Γ c (B.substitute (Substitution.termSection a)))
      (fibre : TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b))) :
      ProofComputation first next → ProofComputation (.pair domain codomain first entry)
        (.pair domain codomain next (.convert entry fibre))
  | sigmaPrincipal {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p q : Term n}
      {first : Proof Γ p (HoTTRaw.sigma A B)} {next : Proof Γ q (HoTTRaw.sigma A B)}
      (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
      (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
      (result : TypeEquality Γ (C.substitute (Substitution.termSection p)) (C.substitute (Substitution.termSection q))) :
      ProofComputation first next → ProofComputation (Proof.sumEliminate (formed_context domain) domain codomain motive method first)
        (.convert (Proof.sumEliminate (formed_context domain) domain codomain motive method next) result.symm)
  | identityArguments {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a a' b b' p p' : Term n}
      {left : Proof Γ a A} {left' : Proof Γ a' A}
      {right : Proof Γ b A} {right' : Proof Γ b' A}
      {path : Proof Γ p (HoTTRaw.identity A a b)} {path' : Proof Γ p' (HoTTRaw.identity A a b)}
      (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
      (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
      (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
      (proof : TermEquality Γ p p' (HoTTRaw.identity A a b)) :
      ProofComputation left left' → ProofComputation right right' → ProofComputation path path' →
      ProofComputation (Proof.identityEliminate (formed_context domain) domain motive method left right path)
        (Proof.jChangedArguments domain motive method left' right' path' first second proof)
  | piCodeBody {Γ : Context n} {u : Term n} {a b : Term (n+1)}
      {first : Proof (Γ.snoc (HoTTRaw.decode u)) a HoTTRaw.universeType}
      {next : Proof (Γ.snoc (HoTTRaw.decode u)) b HoTTRaw.universeType}
      (code : Proof Γ u HoTTRaw.universeType) :
      ProofComputation first next → ProofComputation (.piCode code first) (.piCode code next)
  | sigmaCodeBody {Γ : Context n} {u : Term n} {a b : Term (n+1)}
      {first : Proof (Γ.snoc (HoTTRaw.decode u)) a HoTTRaw.universeType}
      {next : Proof (Γ.snoc (HoTTRaw.decode u)) b HoTTRaw.universeType}
      (code : Proof Γ u HoTTRaw.universeType) :
      ProofComputation first next → ProofComputation (.sigmaCode code first) (.sigmaCode code next)


  /-- Witnesses of a literal written judgment are interchangeable in the
      judgmental computation quotient. -/
  | written {Γ : Context n} {a : Term n} {A : Ty n}
      (first next : Proof Γ a A) : ProofComputation first next
  | applyAnnotations {Γ : Context n} {D D' R : Ty n} {B B' : Ty (n+1)} {f f' a a' : Term n}
      {leftFn : Proof Γ f (HoTTRaw.pi D B)} {rightFn : Proof Γ f' (HoTTRaw.pi D B)}
      {leftArg : Proof Γ a D} {rightArg : Proof Γ a' D}
      (domains : TypeEquality Γ D D') (codomains : TypeEquality (Γ.snoc D) B B')
      (first : Proof Γ (HoTTRaw.apply D B f a) R) (next : Proof Γ (HoTTRaw.apply D' B' f' a') R) :
      ProofComputation leftFn rightFn → ProofComputation leftArg rightArg → ProofComputation first next
  | reflAnnotations {Γ : Context n} {D D' R : Ty n} {a b : Term n}
      {leftPoint : Proof Γ a D} {rightPoint : Proof Γ b D}
      (domains : TypeEquality Γ D D')
      (first : Proof Γ (HoTTRaw.refl D a) R) (next : Proof Γ (HoTTRaw.refl D' b) R) :
      ProofComputation leftPoint rightPoint → ProofComputation first next
  | piCodeDomain {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)}
      {leftDomain : Proof Γ a HoTTRaw.universeType} {rightDomain : Proof Γ a' HoTTRaw.universeType}
      {leftBody : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType}
      {rightBody : Proof (Γ.snoc (HoTTRaw.decode a)) b' HoTTRaw.universeType}
      (newBody : Proof (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType) :
      ProofComputation leftDomain rightDomain → ProofComputation leftBody rightBody →
        ProofComputation (.piCode leftDomain leftBody) (.piCode rightDomain newBody)
  | sigmaCodeDomain {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)}
      {leftDomain : Proof Γ a HoTTRaw.universeType} {rightDomain : Proof Γ a' HoTTRaw.universeType}
      {leftBody : Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType}
      {rightBody : Proof (Γ.snoc (HoTTRaw.decode a)) b' HoTTRaw.universeType}
      (newBody : Proof (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType) :
      ProofComputation leftDomain rightDomain → ProofComputation leftBody rightBody →
        ProofComputation (.sigmaCode leftDomain leftBody) (.sigmaCode rightDomain newBody)
  /-- Compare the written coordinates of the two tuples at the lookup
      types reindexed by the first tuple. -/
  | reindexEqual {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f g : Sub n m}
      (body : Proof Γ a A) (first : SubstitutionProof Γ Δ f) (next : SubstitutionProof Γ Δ g)
      (result : TypeEquality Δ (A.substitute f) (A.substitute g))
      {left : ∀ i, Proof Δ (f i) ((Γ.lookup i).substitute f)}
      {right : ∀ i, Proof Δ (g i) ((Γ.lookup i).substitute f)} :
      (∀ i, ProofComputation (left i) (right i)) →
        ProofComputation (body.substitute first) (.convert (body.substitute next) result.symm)

variable {n : Nat} {Γ : Context n} {A : Ty n} {a b : Term n}

/-- Contextual computation is preserved by the constructive compiler. -/
theorem TermComputation.compile {first : TermDerivation Γ a A} {next : TermDerivation Γ b A}
    (step : TermComputation first next) : ProofComputation first.compile next.compile := by
  induction step with
  | structural same => exact .structural same.compile_congruence
  | symm _ same => exact .symm same
  | trans _ _ first next => exact .trans first next
  | beta redex => exact .beta redex.compile
  | eta domain codomain function =>
    rw [etaTermDerivation_compile]
    exact .eta domain codomain function.compile
  | substitute tuple _ same => exact .substitute tuple.compile same
  | convert equation _ same => exact .convert equation same
  | lambda domain codomain _ same => exact .lambda domain codomain same
  | applyFunction domain codomain argument _ same => exact .applyFunction domain codomain argument.compile same
  | pairSecond domain codomain entry _ same => exact .pairSecond domain codomain entry.compile same
  | sigmaMethod domain codomain motive principal _ same => exact .sigmaMethod domain codomain motive principal.compile same
  | identityMethod domain motive left right path _ same => exact .identityMethod domain motive left.compile right.compile path.compile same
  | applyArgument domain codomain function result _ same => exact .applyArgument domain codomain function.compile result same
  | pairFirst domain codomain entry fibre _ same => exact .pairFirst domain codomain entry.compile fibre same
  | sigmaPrincipal domain codomain motive method result _ same =>
    exact .sigmaPrincipal domain codomain motive method.compile result same
  | identityArguments domain motive method first second proof _ _ _ left right path =>
    rw [TermDerivation.compile_jChangedArguments]
    exact .identityArguments domain motive method.compile first second proof left right path
  | piCodeBody code _ same => exact .piCodeBody code.compile same
  | sigmaCodeBody code _ same => exact .sigmaCodeBody code.compile same
  | written first next => exact .written first.compile next.compile
  | applyAnnotations domains codomains first next _ _ functions inputs =>
    exact .applyAnnotations domains codomains first.compile next.compile functions inputs
  | reflAnnotations domains first next _ points => exact .reflAnnotations domains first.compile next.compile points
  | piCodeDomain body _ _ domains methods => exact .piCodeDomain body.compile domains methods
  | sigmaCodeDomain body _ _ domains methods => exact .sigmaCodeDomain body.compile domains methods
  | reindexEqual body first next result _ coordinates =>
    exact .reindexEqual body.compile first.compile next.compile result coordinates

private theorem reverse_compiled {term : TermDerivation Γ a A} {proof : Proof Γ a A}
    (same : StructuralProofEq term.compile proof) : TermStructuralEq proof.toTermDerivation term :=
  (same.reverseCongruence actualHeadExchangeReads).symm.trans term.roundtrip

private theorem reverse_context {firstTerm : TermDerivation Γ a A} {nextTerm : TermDerivation Γ b A}
    {first : Proof Γ a A} {next : Proof Γ b A} (step : TermComputation firstTerm nextTerm)
    (start : StructuralProofEq firstTerm.compile first) (stop : StructuralProofEq nextTerm.compile next) :
    TermComputation first.toTermDerivation next.toTermDerivation :=
  (TermComputation.structural (reverse_compiled start)).trans (step.trans (.structural (reverse_compiled stop).symm))

private theorem application_frame {B : Ty (n+1)} {f x : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : Proof Γ f (HoTTRaw.pi A B)) (argument : Proof Γ x A) :
    StructuralProofEq (TermDerivation.apply domain codomain function.toTermDerivation argument.toTermDerivation).compile
      (Proof.productEliminate (formed_context domain) domain codomain function argument) :=
  let base := formed_context domain
  (StructuralProofEq.cut base (.pi domain codomain) (.piHead base domain codomain argument.roundtrip)
    function.roundtrip).relabel (piHead_cut_term A B x f) (piHead_cut_result B x f)

private theorem reverse_application {B : Ty (n+1)} {f g x : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (argument : Proof Γ x A)
    {first : Proof Γ f (HoTTRaw.pi A B)} {next : Proof Γ g (HoTTRaw.pi A B)}
    (step : TermComputation first.toTermDerivation next.toTermDerivation) :
    TermComputation (Proof.productEliminate (formed_context domain) domain codomain first argument).toTermDerivation
      (Proof.productEliminate (formed_context domain) domain codomain next argument).toTermDerivation :=
  reverse_context (.applyFunction domain codomain argument.toTermDerivation step)
    (application_frame domain codomain first argument) (application_frame domain codomain next argument)

private theorem reverse_application_argument {B : Ty (n+1)} {f : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (function : Proof Γ f (HoTTRaw.pi A B))
    (result : TypeEquality Γ (B.substitute (Substitution.termSection a)) (B.substitute (Substitution.termSection b)))
    {first : Proof Γ a A} {next : Proof Γ b A} (step : TermComputation first.toTermDerivation next.toTermDerivation) :
    TermComputation (Proof.productEliminate (formed_context domain) domain codomain function first).toTermDerivation
      ((Proof.productEliminate (formed_context domain) domain codomain function next).convert result.symm).toTermDerivation :=
  reverse_context (.applyArgument domain codomain function.toTermDerivation result step)
    (application_frame domain codomain function first) (.convert result.symm (application_frame domain codomain function next))

private theorem sum_frame {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B))) (principal : Proof Γ p (HoTTRaw.sigma A B)) :
    StructuralProofEq
      (TermDerivation.sigmaElim domain codomain motive method.toTermDerivation principal.toTermDerivation).compile
      (Proof.sumEliminate (formed_context domain) domain codomain motive method principal) :=
  let base := formed_context domain
  (StructuralProofEq.cut base (.sigma domain codomain) (.sigmaHead base domain codomain motive method.roundtrip)
    principal.roundtrip).relabel (sigmaHead_cut_term A B C branch p) rfl

private theorem reverse_sum {B C : Ty (n+1)} {left right : Term (n+2)} {p : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C) (principal : Proof Γ p (HoTTRaw.sigma A B))
    {first : Proof ((Γ.snoc A).snoc B) left (C.substitute (sumBranchMap A B))}
    {next : Proof ((Γ.snoc A).snoc B) right (C.substitute (sumBranchMap A B))}
    (step : TermComputation first.toTermDerivation next.toTermDerivation) :
    TermComputation (Proof.sumEliminate (formed_context domain) domain codomain motive first principal).toTermDerivation
      (Proof.sumEliminate (formed_context domain) domain codomain motive next principal).toTermDerivation :=
  reverse_context (.sigmaMethod domain codomain motive principal.toTermDerivation step)
    (sum_frame domain codomain motive first principal) (sum_frame domain codomain motive next principal)

private theorem reverse_sum_principal {B C : Ty (n+1)} {branch : Term (n+2)} {p q : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (method : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (result : TypeEquality Γ (C.substitute (Substitution.termSection p)) (C.substitute (Substitution.termSection q)))
    {first : Proof Γ p (HoTTRaw.sigma A B)} {next : Proof Γ q (HoTTRaw.sigma A B)}
    (step : TermComputation first.toTermDerivation next.toTermDerivation) :
    TermComputation (Proof.sumEliminate (formed_context domain) domain codomain motive method first).toTermDerivation
      ((Proof.sumEliminate (formed_context domain) domain codomain motive method next).convert result.symm).toTermDerivation :=
  reverse_context (.sigmaPrincipal domain codomain motive method.toTermDerivation result step)
    (sum_frame domain codomain motive method first) (.convert result.symm (sum_frame domain codomain motive method next))

private theorem identity_frame {C : Ty (n+3)} {branch : Term (n+1)} {x y p : Term n}
    (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (source : Proof Γ x A) (target : Proof Γ y A) (path : Proof Γ p (HoTTRaw.identity A x y)) :
    StructuralProofEq (TermDerivation.j domain motive method.toTermDerivation
      source.toTermDerivation target.toTermDerivation path.toTermDerivation).compile
      (Proof.identityEliminate (formed_context domain) domain motive method source target path) :=
  let base := formed_context domain
  (StructuralProofEq.cut base (.identity domain source.read target.read)
    (.jHead base domain motive method.roundtrip source.roundtrip target.roundtrip) path.roundtrip).relabel
      (jHead_cut_term A C branch x y p) (jHead_cut_result C x y p)

private theorem reverse_identity {C : Ty (n+3)} {left right : Term (n+1)} {x y p : Term n}
    (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C) (source : Proof Γ x A)
    (target : Proof Γ y A) (path : Proof Γ p (HoTTRaw.identity A x y))
    {first : Proof (Γ.snoc A) left (C.substitute (HoTTRaw.identityDiagonal A))}
    {next : Proof (Γ.snoc A) right (C.substitute (HoTTRaw.identityDiagonal A))}
    (step : TermComputation first.toTermDerivation next.toTermDerivation) :
    TermComputation (Proof.identityEliminate (formed_context domain) domain motive first source target path).toTermDerivation
      (Proof.identityEliminate (formed_context domain) domain motive next source target path).toTermDerivation :=
  reverse_context (.identityMethod domain motive source.toTermDerivation target.toTermDerivation path.toTermDerivation step)
    (identity_frame domain motive first source target path) (identity_frame domain motive next source target path)

private theorem reverse_identity_arguments {C : Ty (n+3)} {branch : Term (n+1)} {a a' b b' p p' : Term n}
    (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (method : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : TermEquality Γ a a' A) (second : TermEquality Γ b b' A)
    (proof : TermEquality Γ p p' (HoTTRaw.identity A a b))
    {left : Proof Γ a A} {left' : Proof Γ a' A} {right : Proof Γ b A} {right' : Proof Γ b' A}
    {path : Proof Γ p (HoTTRaw.identity A a b)} {path' : Proof Γ p' (HoTTRaw.identity A a b)}
    (leftStep : TermComputation left.toTermDerivation left'.toTermDerivation)
    (rightStep : TermComputation right.toTermDerivation right'.toTermDerivation)
    (pathStep : TermComputation path.toTermDerivation path'.toTermDerivation) :
    TermComputation (Proof.identityEliminate (formed_context domain) domain motive method left right path).toTermDerivation
      (Proof.jChangedArguments domain motive method left' right' path' first second proof).toTermDerivation :=
  let start := reverse_compiled (identity_frame domain motive method left right path)
  let stop := Proof.reverse_jChangedArguments domain motive method left' right' path' first second proof
  (TermComputation.structural start).trans
    ((TermComputation.identityArguments domain motive method.toTermDerivation first second proof leftStep rightStep pathStep).trans
      (.structural stop.symm))

/-- Reverse reading preserves every generated contextual computation, using
    structural expansion only at the boundaries of actual sequent rules. -/
theorem ProofComputation.reverse {first : Proof Γ a A} {next : Proof Γ b A}
    (step : ProofComputation first next) : TermComputation first.toTermDerivation next.toTermDerivation := by
  induction step with
  | structural same => exact .structural (same.reverseCongruence actualHeadExchangeReads)
  | symm _ same => exact .symm same
  | trans _ _ first next => exact .trans first next
  | beta cut =>
    obtain ⟨_, _, reduction, start, stop⟩ := cut.reverse actualHeadExchangeReads
    exact (TermComputation.structural start).trans ((TermComputation.beta reduction).trans (.structural stop.symm))
  | eta domain codomain function =>
    have step := TermComputation.eta domain codomain function.toTermDerivation
    have final := etaSequent_structural domain codomain function.roundtrip
    have final : StructuralProofEq (etaTermDerivation domain codomain function.toTermDerivation).compile
        (etaSequent domain codomain function) := (etaTermDerivation_compile domain codomain function.toTermDerivation).symm ▸ final
    exact step.trans (.structural (reverse_compiled final).symm)
  | substitute tuple _ same => exact .substitute tuple.toTermTuple same
  | convert equation _ same => exact .convert equation same
  | lambda domain codomain _ same => exact .lambda domain codomain same
  | applyFunction domain codomain argument _ same => exact reverse_application domain codomain argument same
  | pairSecond domain codomain entry _ same => exact .pairSecond domain codomain entry.toTermDerivation same
  | sigmaMethod domain codomain motive principal _ same => exact reverse_sum domain codomain motive principal same
  | identityMethod domain motive left right path _ same => exact reverse_identity domain motive left right path same
  | applyArgument domain codomain function result _ same =>
    exact reverse_application_argument domain codomain function result same
  | pairFirst domain codomain entry fibre _ same => exact .pairFirst domain codomain entry.toTermDerivation fibre same
  | sigmaPrincipal domain codomain motive method result _ same =>
    exact reverse_sum_principal domain codomain motive method result same
  | identityArguments domain motive method first second proof _ _ _ left right path =>
    exact reverse_identity_arguments domain motive method first second proof left right path
  | piCodeBody code _ same => exact .piCodeBody code.toTermDerivation same
  | sigmaCodeBody code _ same => exact .sigmaCodeBody code.toTermDerivation same
  | written first next => exact .written first.toTermDerivation next.toTermDerivation
  | applyAnnotations domains codomains first next _ _ functions inputs =>
    exact .applyAnnotations domains codomains first.toTermDerivation next.toTermDerivation functions inputs
  | reflAnnotations domains first next _ points =>
    exact .reflAnnotations domains first.toTermDerivation next.toTermDerivation points
  | piCodeDomain body _ _ domains methods => exact .piCodeDomain body.toTermDerivation domains methods
  | sigmaCodeDomain body _ _ domains methods => exact .sigmaCodeDomain body.toTermDerivation domains methods
  | reindexEqual body first next result _ coordinates =>
    exact .reindexEqual body.toTermDerivation first.toTermTuple next.toTermTuple result coordinates

/-- A computation in the principal premise lifts through the actual cut
    with a fixed proof of its principal type. -/
theorem ProofComputation.cutHead {R : Ty (n+1)} {a b : Term (n+1)} {value : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (argument : Proof Γ value A)
    {first : Proof (Γ.snoc A) a R} {next : Proof (Γ.snoc A) b R}
    (same : ProofComputation first next) :
    ProofComputation (.cut base type first argument) (.cut base type next argument) :=
  (ProofComputation.structural (.expand (.cut base type first argument))).trans
    ((same.substitute (SubstitutionProof.termSection base type argument)).trans
      (.structural (StructuralProofEq.expand (.cut base type next argument)).symm))

/-- A computation in the continuation body lifts through the fixed
    incoming proof by its actual typed section. -/
theorem ProofComputation.continuationBody {R : Ty (n+1)} {a b : Term (n+1)} {value : Term n}
    (base : WellFormed Γ) (type : Formed Γ A) (argument : Proof Γ value A)
    {first : Proof (Γ.snoc A) a R} {next : Proof (Γ.snoc A) b R}
    (same : ProofComputation first next) :
    ProofComputation (.continuation base type argument first) (.continuation base type argument next) :=
  (ProofComputation.structural (.expand (.continuation base type argument first))).trans
    ((same.substitute (SubstitutionProof.termSection base type argument)).trans
      (.structural (StructuralProofEq.expand (.continuation base type argument next)).symm))

/-- Compilation reflects the generated contextual relation on terms. -/
theorem TermComputation.compile_iff {first : TermDerivation Γ a A} {next : TermDerivation Γ b A} :
    ProofComputation first.compile next.compile ↔ TermComputation first next :=
  ⟨fun same => (TermComputation.structural first.roundtrip.symm).trans (same.reverse.trans (.structural next.roundtrip)), compile⟩

namespace StructuralQuotient

/-- A computation between term classes witnessed by a derivation in the
    independent lexical contextual relation. -/
def TermComputes (first : Quotient (termSetoid Γ a A)) (next : Quotient (termSetoid Γ b A)) : Prop :=
  ∃ (start : TermDerivation Γ a A) (stop : TermDerivation Γ b A),
    TermComputation start stop ∧ Quotient.mk _ start = first ∧ Quotient.mk _ stop = next

/-- A computation between proof classes witnessed by the actual
    sequent contextual relation. -/
def ProofComputes (first : Quotient (proofSetoid Γ a A)) (next : Quotient (proofSetoid Γ b A)) : Prop :=
  ∃ (start : Proof Γ a A) (stop : Proof Γ b A),
    ProofComputation start stop ∧ Quotient.mk _ start = first ∧ Quotient.mk _ stop = next

/-- The structural isomorphism preserves and reflects the independent
    computations at any nesting depth, including typed substitution. -/
theorem compileTerm_computes_iff (first : Quotient (termSetoid Γ a A)) (next : Quotient (termSetoid Γ b A)) :
    ProofComputes (compileTerm first) (compileTerm next) ↔ TermComputes first next := by
  constructor
  · rintro ⟨start, stop, step, source, target⟩
    exact ⟨start.toTermDerivation, stop.toTermDerivation, step.reverse,
      (congrArg (reverseTerm actualHeadExchangeReads) source).trans (reverseTerm_compileTerm _ _),
      (congrArg (reverseTerm actualHeadExchangeReads) target).trans (reverseTerm_compileTerm _ _)⟩
  · rintro ⟨start, stop, step, source, target⟩
    exact ⟨start.compile, stop.compile, step.compile, congrArg compileTerm source, congrArg compileTerm target⟩

end StructuralQuotient
end SyntacticCwF.HoTTSequent
