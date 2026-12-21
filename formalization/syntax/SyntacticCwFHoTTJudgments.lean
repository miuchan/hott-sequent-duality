import SyntacticCwFHoTTRawUnivalence

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Kind Substitution)

/-- Context declarations store their type in the original prefix scope. -/
inductive Context : Nat → Type where
  | empty : Context 0
  | snoc : Context n → Ty n → Context (n+1)

section RawOperations

variable {n : Nat}

namespace Context

def lookup : {n : Nat} → Context n → Fin n → Ty n
  | _, .empty => Fin.elim0
  | _, .snoc prior A => Fin.cases (weaken A) (fun i => weaken (lookup prior i))

end Context

def identityContext (Γ : Context n) (A : Ty n) : Context (n+3) :=
  ((Γ.snoc A).snoc (weaken A)).snoc (identityHypothesis A)

/-- Substitute both endpoints and a proof into the identity motive. -/
def identityArguments (a b p : Term n) : Sub (n+3) n :=
  Substitution.snoc (Substitution.snoc (Substitution.snoc (Expr.var : Sub n n) a) b) p

/-- Read the last two variables as the annotated pair in a sum motive. -/
def sumBranchMap (A : Ty n) (B : Ty (n+1)) : Sub (n+1) (n+2) :=
  let old : Sub n (n+2) := (Substitution.projection n).thenDo (Substitution.projection (n+1))
  old.snoc (HoTTRaw.pair (A.substitute old) (B.substitute old.lift) (.var (0 : Fin (n+1)).succ) (.var 0))

/-- Substitute the actual two components into a dependent sum branch. -/
def sumArguments (first next : Term n) : Sub (n+2) n :=
  (Substitution.snoc Expr.var first).snoc next

/-- The three primitive computations on the written scoped expressions. -/
inductive PrincipalBeta : {n : Nat} → Term n → Term n → Prop where
  | pi {n : Nat} (A : Ty n) (B : Ty (n+1)) (body : Term (n+1)) (argument : Term n) :
      PrincipalBeta (HoTTRaw.apply A B (HoTTRaw.lambda A B body) argument) (body.substitute (Substitution.termSection argument))
  | sigma {n : Nat} (A : Ty n) (B C : Ty (n+1)) (branch : Term (n+2)) (a b : Term n) :
      PrincipalBeta (HoTTRaw.sigmaElim A B C branch (HoTTRaw.pair A B a b)) (branch.substitute (sumArguments a b))
  | j {n : Nat} (A : Ty n) (C : Ty (n+3)) (branch : Term (n+1)) (a : Term n) :
      PrincipalBeta (HoTTRaw.j A C branch a a (HoTTRaw.refl A a)) (branch.substitute (Substitution.termSection a))

end RawOperations

mutual

/-- Formation of a telescope in declaration order. -/
inductive WellFormed : {n : Nat} → Context n → Prop where
  | empty : WellFormed .empty
  | snoc {Γ : Context n} {A : Ty n} : WellFormed Γ → Formed Γ A → WellFormed (Γ.snoc A)

/-- Formation includes the source structural substitution rule. -/
inductive Formed : {n : Nat} → Context n → Ty n → Prop where
  | universeForm {Γ : Context n} : WellFormed Γ → Formed Γ HoTTRaw.universeType
  | pi {Γ : Context n} {A : Ty n} {B : Ty (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed Γ (HoTTRaw.pi A B)
  | sigma {Γ : Context n} {A : Ty n} {B : Ty (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed Γ (HoTTRaw.sigma A B)
  | identity {Γ : Context n} {A : Ty n} {a b : Term n} :
      Formed Γ A → HasTerm Γ a A → HasTerm Γ b A → Formed Γ (HoTTRaw.identity A a b)
  | decode {Γ : Context n} {code : Term n} : HasTerm Γ code HoTTRaw.universeType → Formed Γ (HoTTRaw.decode code)
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {map : Sub n m} :
      Formed Γ A → TypedSubstitution Γ Δ map → Formed Δ (A.substitute map)

/-- Term membership with written annotations and motive substitutions. -/
inductive HasTerm : {n : Nat} → Context n → Term n → Ty n → Prop where
  | var {Γ : Context n} (address : Fin n) : WellFormed Γ → HasTerm Γ (.var address) (Γ.lookup address)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm (Γ.snoc A) body B →
        HasTerm Γ (HoTTRaw.lambda A B body) (HoTTRaw.pi A B)
  | apply {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f a : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm Γ f (HoTTRaw.pi A B) → HasTerm Γ a A →
        HasTerm Γ (HoTTRaw.apply A B f a) (B.substitute (Substitution.termSection a))
  | pair {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → HasTerm Γ a A → HasTerm Γ b (B.substitute (Substitution.termSection a)) →
        HasTerm Γ (HoTTRaw.pair A B a b) (HoTTRaw.sigma A B)
  | sigmaElim {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed (Γ.snoc (HoTTRaw.sigma A B)) C →
      HasTerm ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)) → HasTerm Γ p (HoTTRaw.sigma A B) →
        HasTerm Γ (HoTTRaw.sigmaElim A B C branch p) (C.substitute (Substitution.termSection p))
  | refl {Γ : Context n} {A : Ty n} {a : Term n} :
      Formed Γ A → HasTerm Γ a A → HasTerm Γ (HoTTRaw.refl A a) (HoTTRaw.identity A a a)
  | j {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n} :
      Formed Γ A → Formed (identityContext Γ A) C →
      HasTerm (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)) →
      HasTerm Γ a A → HasTerm Γ b A → HasTerm Γ p (HoTTRaw.identity A a b) →
        HasTerm Γ (HoTTRaw.j A C branch a b p) (C.substitute (identityArguments a b p))
  | piCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
        HasTerm Γ (HoTTRaw.piCode a b) HoTTRaw.universeType
  | sigmaCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
        HasTerm Γ (HoTTRaw.sigmaCode a b) HoTTRaw.universeType
  | identityCode {Γ : Context n} {code a b : Term n} :
      HasTerm Γ code HoTTRaw.universeType → HasTerm Γ a (HoTTRaw.decode code) → HasTerm Γ b (HoTTRaw.decode code) →
        HasTerm Γ (HoTTRaw.identityCode code a b) HoTTRaw.universeType
  | ua {Γ : Context n} : WellFormed Γ → Formed Context.empty HoTTUnivalence.uaType →
      HasTerm Γ HoTTRaw.ua (HoTTUnivalence.uaTypeAt n)
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {map : Sub n m} :
      HasTerm Γ a A → TypedSubstitution Γ Δ map → HasTerm Δ (a.substitute map) (A.substitute map)
  | convert {Γ : Context n} {A B : Ty n} {a : Term n} : HasTerm Γ a A → TypeEquality Γ A B → HasTerm Γ a B

/-- Conversion includes decoding and congruence at each identity endpoint. -/
inductive TypeEquality : {n : Nat} → Context n → Ty n → Ty n → Prop where
  | refl {Γ : Context n} {A : Ty n} : Formed Γ A → TypeEquality Γ A A
  | symm {Γ : Context n} {A B : Ty n} : TypeEquality Γ A B → TypeEquality Γ B A
  | trans {Γ : Context n} {A B C : Ty n} : TypeEquality Γ A B → TypeEquality Γ B C → TypeEquality Γ A C
  | substitute {Γ : Context n} {Δ : Context m} {A B : Ty n} {map : Sub n m} :
      TypeEquality Γ A B → TypedSubstitution Γ Δ map → TypeEquality Δ (A.substitute map) (B.substitute map)
  | congruentSubstitute {Γ : Context n} {Δ : Context m} {A : Ty n} {f g : Sub n m} :
      Formed Γ A → TypedSubstitution Γ Δ f → TypedSubstitution Γ Δ g →
      (∀ i, TermEquality Δ (f i) (g i) ((Γ.lookup i).substitute f)) → TypeEquality Δ (A.substitute f) (A.substitute g)
  | decodePi {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      TypeEquality Γ (HoTTRaw.decode (HoTTRaw.piCode a b)) (HoTTRaw.pi (HoTTRaw.decode a) (HoTTRaw.decode b))
  | decodeSigma {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      HasTerm Γ a HoTTRaw.universeType → HasTerm (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      TypeEquality Γ (HoTTRaw.decode (HoTTRaw.sigmaCode a b)) (HoTTRaw.sigma (HoTTRaw.decode a) (HoTTRaw.decode b))
  | decodeIdentity {Γ : Context n} {code a b : Term n} :
      HasTerm Γ code HoTTRaw.universeType → HasTerm Γ a (HoTTRaw.decode code) → HasTerm Γ b (HoTTRaw.decode code) →
      TypeEquality Γ (HoTTRaw.decode (HoTTRaw.identityCode code a b)) (HoTTRaw.identity (HoTTRaw.decode code) a b)
  | piCongr {Γ : Context n} {A A' : Ty n} {B B' : Ty (n+1)} :
      TypeEquality Γ A A' → TypeEquality (Γ.snoc A) B B' → Formed (Γ.snoc A') B' →
        TypeEquality Γ (HoTTRaw.pi A B) (HoTTRaw.pi A' B')
  | sigmaCongr {Γ : Context n} {A A' : Ty n} {B B' : Ty (n+1)} :
      TypeEquality Γ A A' → TypeEquality (Γ.snoc A) B B' → Formed (Γ.snoc A') B' →
        TypeEquality Γ (HoTTRaw.sigma A B) (HoTTRaw.sigma A' B')
  | decodeCongr {Γ : Context n} {a b : Term n} : TermEquality Γ a b HoTTRaw.universeType →
      TypeEquality Γ (HoTTRaw.decode a) (HoTTRaw.decode b)
  | identityCongr {Γ : Context n} {A B : Ty n} {a a' b b' : Term n} :
      TypeEquality Γ A B → TermEquality Γ a a' A → TermEquality Γ b b' A →
        TypeEquality Γ (HoTTRaw.identity A a b) (HoTTRaw.identity B a' b')
  | identityLeft {Γ : Context n} {A : Ty n} {a a' b : Term n} :
      Formed Γ A → TermEquality Γ a a' A → HasTerm Γ b A →
        TypeEquality Γ (HoTTRaw.identity A a b) (HoTTRaw.identity A a' b)
  | identityRight {Γ : Context n} {A : Ty n} {a b b' : Term n} :
      Formed Γ A → TermEquality Γ b b' A → HasTerm Γ a A →
        TypeEquality Γ (HoTTRaw.identity A a b) (HoTTRaw.identity A a b')

/-- Equations in one common type, with explicit conversion and congruence
    under simultaneous substitution of judgmentally equal arguments. -/
inductive TermEquality : {n : Nat} → Context n → Term n → Term n → Ty n → Prop where
  | refl {Γ : Context n} {A : Ty n} {a : Term n} : HasTerm Γ a A → TermEquality Γ a a A
  | symm {Γ : Context n} {A : Ty n} {a b : Term n} : TermEquality Γ a b A → TermEquality Γ b a A
  | trans {Γ : Context n} {A : Ty n} {a b c : Term n} : TermEquality Γ a b A → TermEquality Γ b c A → TermEquality Γ a c A
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a b : Term n} {map : Sub n m} :
      TermEquality Γ a b A → TypedSubstitution Γ Δ map →
        TermEquality Δ (a.substitute map) (b.substitute map) (A.substitute map)
  | convert {Γ : Context n} {A B : Ty n} {a b : Term n} : TermEquality Γ a b A → TypeEquality Γ A B → TermEquality Γ a b B
  | congruentSubstitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {f g : Sub n m} :
      Formed Γ A → HasTerm Γ a A → TypedSubstitution Γ Δ f → TypedSubstitution Γ Δ g →
      (∀ i, TermEquality Δ (f i) (g i) ((Γ.lookup i).substitute f)) →
        TermEquality Δ (a.substitute f) (a.substitute g) (A.substitute f)
  | beta {Γ : Context n} {A : Ty n} {a b : Term n} :
      PrincipalBeta a b → HasTerm Γ a A → HasTerm Γ b A → TermEquality Γ a b A
  | eta {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f : Term n} :
      HasTerm Γ f (HoTTRaw.pi A B) → HasTerm Γ (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B) →
        TermEquality Γ f (HoTTRaw.etaExpansion A B f) (HoTTRaw.pi A B)
  | lambdaCongr {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body next : Term (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → TermEquality (Γ.snoc A) body next B →
        TermEquality Γ (HoTTRaw.lambda A B body) (HoTTRaw.lambda A B next) (HoTTRaw.pi A B)
  | applyFunction {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f g a : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → TermEquality Γ f g (HoTTRaw.pi A B) → HasTerm Γ a A →
        TermEquality Γ (HoTTRaw.apply A B f a) (HoTTRaw.apply A B g a) (B.substitute (Substitution.termSection a))
  | applicationCongr {Γ : Context n} {A A' : Ty n} {B B' : Ty (n+1)} {f f' a a' : Term n} {R : Ty n} :
      TypeEquality Γ A A' → TypeEquality (Γ.snoc A) B B' →
      TermEquality Γ f f' (HoTTRaw.pi A B) → TermEquality Γ a a' A →
      HasTerm Γ (HoTTRaw.apply A B f a) R → HasTerm Γ (HoTTRaw.apply A' B' f' a') R →
        TermEquality Γ (HoTTRaw.apply A B f a) (HoTTRaw.apply A' B' f' a') R
  | reflexivityCongr {Γ : Context n} {A B : Ty n} {first next : Term n} {R : Ty n} :
      TypeEquality Γ A B → TermEquality Γ first next A →
      HasTerm Γ (HoTTRaw.refl A first) R → HasTerm Γ (HoTTRaw.refl B next) R →
        TermEquality Γ (HoTTRaw.refl A first) (HoTTRaw.refl B next) R
  | piCodeCongr {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)} :
      TermEquality Γ a a' HoTTRaw.universeType →
      TermEquality (Γ.snoc (HoTTRaw.decode a)) b b' HoTTRaw.universeType →
      HasTerm (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType →
        TermEquality Γ (HoTTRaw.piCode a b) (HoTTRaw.piCode a' b') HoTTRaw.universeType
  | sigmaCodeCongr {Γ : Context n} {a a' : Term n} {b b' : Term (n+1)} :
      TermEquality Γ a a' HoTTRaw.universeType →
      TermEquality (Γ.snoc (HoTTRaw.decode a)) b b' HoTTRaw.universeType →
      HasTerm (Γ.snoc (HoTTRaw.decode a')) b' HoTTRaw.universeType →
        TermEquality Γ (HoTTRaw.sigmaCode a b) (HoTTRaw.sigmaCode a' b') HoTTRaw.universeType
  | sumMethodCongr {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {first next : Term (n+2)} {p : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed (Γ.snoc (HoTTRaw.sigma A B)) C →
      TermEquality ((Γ.snoc A).snoc B) first next (C.substitute (sumBranchMap A B)) →
      HasTerm Γ p (HoTTRaw.sigma A B) →
        TermEquality Γ (HoTTRaw.sigmaElim A B C first p) (HoTTRaw.sigmaElim A B C next p)
          (C.substitute (Substitution.termSection p))
  | identityMethodCongr {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {first next : Term (n+1)} {a b p : Term n} :
      Formed Γ A → Formed (identityContext Γ A) C →
      TermEquality (Γ.snoc A) first next (C.substitute (HoTTRaw.identityDiagonal A)) →
      HasTerm Γ a A → HasTerm Γ b A → HasTerm Γ p (HoTTRaw.identity A a b) →
        TermEquality Γ (HoTTRaw.j A C first a b p) (HoTTRaw.j A C next a b p)
          (C.substitute (identityArguments a b p))

/-- `TypedSubstitution Γ Δ map` gives the written substitution into Γ
    with terms in Δ. The pair rule checks its last component after
    substituting the complete earlier tuple into its declaration. -/
inductive TypedSubstitution : {n m : Nat} → Context n → Context m → Sub n m → Prop where
  | identity {Γ : Context n} : WellFormed Γ → TypedSubstitution Γ Γ Expr.var
  | project {Γ : Context n} {A : Ty n} : Formed Γ A → TypedSubstitution Γ (Γ.snoc A) (Substitution.projection n)
  | empty {Δ : Context m} : WellFormed Δ → TypedSubstitution .empty Δ Fin.elim0
  | compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k} :
      TypedSubstitution Γ Δ f → TypedSubstitution Δ X g → TypedSubstitution Γ X (f.thenDo g)
  | pair {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {map : Sub n m} :
      Formed Γ A → TypedSubstitution Γ Δ map → HasTerm Δ a (A.substitute map) →
        TypedSubstitution (Γ.snoc A) Δ (map.snoc a)

end

variable {n m : Nat}

theorem substitute_projection {sort : Kind} (expression : Expr signature n sort) :
    expression.substitute (Substitution.projection n) = weaken expression :=
  Expr.substitute_variables Fin.succ expression

/-- Weakening a formed type is the actual projected substitution. -/
theorem Formed.weaken {Γ : Context n} {A B : Ty n} (formed : Formed Γ A) (binder : Formed Γ B) :
    Formed (Γ.snoc B) (weaken A) := by
  have after := formed.substitute (.project binder)
  rw [substitute_projection] at after
  exact after

theorem HasTerm.weaken {Γ : Context n} {A B : Ty n} {term : Term n}
    (checked : HasTerm Γ term A) (binder : Formed Γ B) : HasTerm (Γ.snoc B) (weaken term) (weaken A) := by
  have after := checked.substitute (.project binder)
  rw [substitute_projection, substitute_projection] at after
  exact after

/-- The type of a variable in a well-formed context is formed in that
    context. Older variable types weaken across each later declaration. -/
theorem lookup_formed : ∀ {scope : Nat} {Γ : Context scope}, WellFormed Γ →
    (address : Fin scope) → Formed Γ (Γ.lookup address)
  | _, _, .empty, address => Fin.elim0 address
  | _, _, .snoc prior formed, address => Fin.cases (formed.weaken formed)
      (fun older => (lookup_formed prior older).weaken formed) address
termination_by structural _ _ prior _ => prior

/-- A typed section names the new variable in a one-declaration extension. -/
theorem TypedSubstitution.termSection {Γ : Context n} {A : Ty n} {value : Term n}
    (base : WellFormed Γ) (formed : Formed Γ A) (checked : HasTerm Γ value A) :
    TypedSubstitution (Γ.snoc A) Γ (Substitution.termSection value) := by
  apply TypedSubstitution.pair formed (.identity base)
  simpa using checked

/-- The lifted substitution is derived by pairing the reindexed earlier
    tuple with the actual newest variable of the target extension. -/
theorem TypedSubstitution.lift {Γ : Context n} {Δ : Context m} {A : Ty n} {f : Sub n m}
    (checked : TypedSubstitution Γ Δ f) (target : WellFormed Δ) (formed : Formed Γ A) :
    TypedSubstitution (Γ.snoc A) (Δ.snoc (A.substitute f)) f.lift := by
  let type := A.substitute f
  have reindexed := formed.substitute checked
  have earlier := checked.compose (.project reindexed)
  have latest : HasTerm (Δ.snoc type) (newest m) (weaken type) := .var 0 (.snoc target reindexed)
  have fits : HasTerm (Δ.snoc type) (newest m) (A.substitute (f.thenDo (Substitution.projection m))) := by
    rw [← Expr.substitute_comp, substitute_projection]
    exact latest
  have lifted : f.lift = (f.thenDo (Substitution.projection m)).snoc (newest m) := by
    funext address
    exact Fin.cases rfl (fun earlier => (substitute_projection (f earlier)).symm) address
  rw [lifted]
  exact TypedSubstitution.pair formed earlier fits

end SyntacticCwF.HoTTJudgments
