import SyntacticCwFHoTTSequentStructural

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub)
open RawBinders (Expr Substitution)

mutual

/-- The intrinsic term-side rule tree. Its three eliminators are term
    constructors with their own motive premises and supplied arguments. -/
inductive TermDerivation : {n : Nat} → Context n → Term n → Ty n → Type where
  | var {Γ : Context n} (address : Fin n) : WellFormed Γ → TermDerivation Γ (.var address) (Γ.lookup address)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → TermDerivation (Γ.snoc A) body B →
      TermDerivation Γ (HoTTRaw.lambda A B body) (HoTTRaw.pi A B)
  | apply {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {f a : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → TermDerivation Γ f (HoTTRaw.pi A B) → TermDerivation Γ a A →
      TermDerivation Γ (HoTTRaw.apply A B f a) (B.substitute (Substitution.termSection a))
  | pair {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → TermDerivation Γ a A → TermDerivation Γ b (B.substitute (Substitution.termSection a)) →
      TermDerivation Γ (HoTTRaw.pair A B a b) (HoTTRaw.sigma A B)
  | sigmaElim {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {p : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → Formed (Γ.snoc (HoTTRaw.sigma A B)) C →
      TermDerivation ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)) → TermDerivation Γ p (HoTTRaw.sigma A B) →
      TermDerivation Γ (HoTTRaw.sigmaElim A B C branch p) (C.substitute (Substitution.termSection p))
  | refl {Γ : Context n} {A : Ty n} {a : Term n} :
      Formed Γ A → TermDerivation Γ a A → TermDerivation Γ (HoTTRaw.refl A a) (HoTTRaw.identity A a a)
  | j {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n} :
      Formed Γ A → Formed (identityContext Γ A) C →
      TermDerivation (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)) →
      TermDerivation Γ a A → TermDerivation Γ b A → TermDerivation Γ p (HoTTRaw.identity A a b) →
      TermDerivation Γ (HoTTRaw.j A C branch a b p) (C.substitute (identityArguments a b p))
  | piCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      TermDerivation Γ a HoTTRaw.universeType → TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      TermDerivation Γ (HoTTRaw.piCode a b) HoTTRaw.universeType
  | sigmaCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      TermDerivation Γ a HoTTRaw.universeType → TermDerivation (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      TermDerivation Γ (HoTTRaw.sigmaCode a b) HoTTRaw.universeType
  | identityCode {Γ : Context n} {code a b : Term n} :
      TermDerivation Γ code HoTTRaw.universeType → TermDerivation Γ a (HoTTRaw.decode code) → TermDerivation Γ b (HoTTRaw.decode code) →
      TermDerivation Γ (HoTTRaw.identityCode code a b) HoTTRaw.universeType
  | ua {Γ : Context n} : WellFormed Γ → Formed Context.empty HoTTUnivalence.uaType →
      TermDerivation Γ HoTTRaw.ua (HoTTUnivalence.uaTypeAt n)
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {map : Sub n m} :
      TermDerivation Γ a A → TermTuple Γ Δ map → TermDerivation Δ (a.substitute map) (A.substitute map)
  | convert {Γ : Context n} {A B : Ty n} {a : Term n} :
      TermDerivation Γ a A → TypeEquality Γ A B → TermDerivation Γ a B

/-- An intrinsic term tuple records its actual component derivations,
    including the dependent type of every appended component. -/
inductive TermTuple : {n m : Nat} → Context n → Context m → Sub n m → Type where
  | identity {Γ : Context n} : WellFormed Γ → TermTuple Γ Γ Expr.var
  | project {Γ : Context n} {A : Ty n} : Formed Γ A → TermTuple Γ (Γ.snoc A) (Substitution.projection n)
  | empty {Δ : Context m} : WellFormed Δ → TermTuple .empty Δ Fin.elim0
  | compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k} :
      TermTuple Γ Δ f → TermTuple Δ X g → TermTuple Γ X (f.thenDo g)
  | pair {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {map : Sub n m} :
      Formed Γ A → TermTuple Γ Δ map → TermDerivation Δ a (A.substitute map) → TermTuple (Γ.snoc A) Δ (map.snoc a)

end

mutual

/-- A constructive compiler on actual term rule trees. Introductions
    remain introductions, while checked eliminators become sequent
    heads cut against the recursively compiled principal operand. -/
def TermDerivation.compile : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, TermDerivation Γ a A → Proof Γ a A
  | _, _, _, _, .var address base => .var address base
  | _, _, _, _, .lambda domain codomain body => .lambda domain codomain (TermDerivation.compile body)
  | _, _, _, _, .apply domain codomain function argument =>
    Proof.productEliminate (formed_context domain) domain codomain (TermDerivation.compile function) (TermDerivation.compile argument)
  | _, _, _, _, .pair domain codomain first next =>
    .pair domain codomain (TermDerivation.compile first) (TermDerivation.compile next)
  | _, _, _, _, .sigmaElim domain codomain motive branch principal =>
    Proof.sumEliminate (formed_context domain) domain codomain motive (TermDerivation.compile branch) (TermDerivation.compile principal)
  | _, _, _, _, .refl type term => .refl type (TermDerivation.compile term)
  | _, _, _, _, .j type motive branch first next path =>
    Proof.identityEliminate (formed_context type) type motive (TermDerivation.compile branch)
      (TermDerivation.compile first) (TermDerivation.compile next) (TermDerivation.compile path)
  | _, _, _, _, .piCode domain codomain => .piCode (TermDerivation.compile domain) (TermDerivation.compile codomain)
  | _, _, _, _, .sigmaCode domain codomain => .sigmaCode (TermDerivation.compile domain) (TermDerivation.compile codomain)
  | _, _, _, _, .identityCode type first next =>
    .identityCode (TermDerivation.compile type) (TermDerivation.compile first) (TermDerivation.compile next)
  | _, _, _, _, .ua base declaration => .ua base declaration
  | _, _, _, _, .substitute body map => .substitute (TermDerivation.compile body) (TermTuple.compile map)
  | _, _, _, _, .convert body conversion => .convert (TermDerivation.compile body) conversion
termination_by structural _ _ _ _ term => term

/-- Compilation of simultaneous substitutions recurses through all
    their typed term premises. -/
def TermTuple.compile : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m}, TermTuple Γ Δ map → SubstitutionProof Γ Δ map
  | _, _, _, _, _, .identity base => .identity base
  | _, _, _, _, _, .project type => .project type
  | _, _, _, _, _, .empty base => .empty base
  | _, _, _, _, _, .compose first next => .compose (TermTuple.compile first) (TermTuple.compile next)
  | _, _, _, _, _, .pair type earlier value => .pair type (TermTuple.compile earlier) (TermDerivation.compile value)
termination_by structural _ _ _ _ _ tuple => tuple

end

/-- The compiled tree gives the original typed term at its exact
    written expression and family, in every derivation depth. -/
theorem TermDerivation.typed {Γ : Context n} {a : Term n} {A : Ty n} (tree : TermDerivation Γ a A) : HasTerm Γ a A :=
  tree.compile.read

theorem TermTuple.typed {Γ : Context n} {Δ : Context m} {map : Sub n m} (tree : TermTuple Γ Δ map) :
    TypedSubstitution Γ Δ map := tree.compile.read

end SyntacticCwF.HoTTSequent
