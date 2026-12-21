import SyntacticCwFHoTTSequentProducts

namespace SyntacticCwF.HoTTSequent

open HoTTJudgments
open HoTTRaw (Ty Term Sub signature)
open RawBinders (Expr Substitution)

section ContextRegularity

mutual

/-- A formed type supplies a well-formed context. -/
theorem formed_context : ∀ {n} {Γ : Context n} {A : Ty n}, Formed Γ A → WellFormed Γ
  | _, _, _, .universeForm base => base
  | _, _, _, .pi first _ => formed_context first
  | _, _, _, .sigma first _ => formed_context first
  | _, _, _, .identity first _ _ => formed_context first
  | _, _, _, .decode code => term_context code
  | _, _, _, .substitute _ map => substitution_context map
termination_by structural _ _ _ derived => derived

/-- The context of a term derivation is well formed. -/
theorem term_context : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, HasTerm Γ a A → WellFormed Γ
  | _, _, _, _, .var _ base => base
  | _, _, _, _, .lambda domain _ _ => formed_context domain
  | _, _, _, _, .apply domain _ _ _ => formed_context domain
  | _, _, _, _, .pair domain _ _ _ => formed_context domain
  | _, _, _, _, .sigmaElim domain _ _ _ _ => formed_context domain
  | _, _, _, _, .refl type _ => formed_context type
  | _, _, _, _, .j type _ _ _ _ _ => formed_context type
  | _, _, _, _, .piCode domain _ => term_context domain
  | _, _, _, _, .sigmaCode domain _ => term_context domain
  | _, _, _, _, .identityCode type _ _ => term_context type
  | _, _, _, _, .ua base _ => base
  | _, _, _, _, .substitute _ map => substitution_context map
  | _, _, _, _, .convert earlier _ => term_context earlier
termination_by structural _ _ _ _ derived => derived

/-- A typed substitution supplies the well-formed context in which its
    component terms are checked. -/
theorem substitution_context : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m},
    TypedSubstitution Γ Δ map → WellFormed Δ
  | _, _, _, _, _, .identity base => base
  | _, _, _, _, _, .project type => .snoc (formed_context type) type
  | _, _, _, _, _, .empty base => base
  | _, _, _, _, _, .compose _ later => substitution_context later
  | _, _, _, _, _, .pair _ earlier _ => substitution_context earlier
termination_by structural _ _ _ _ _ derived => derived

end
end ContextRegularity

mutual

/-- A sequent derivation retains its written rule tree. Its indices record
    the raw term reading and result family. Heads, cuts and continuations
    are separate constructors even when two trees read the same term. -/
inductive Proof : {n : Nat} → Context n → Term n → Ty n → Type where
  | var {Γ : Context n} (address : Fin n) : WellFormed Γ → Proof Γ (.var address) (Γ.lookup address)
  | lambda {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)} :
      Formed Γ A → Formed (Γ.snoc A) B → Proof (Γ.snoc A) body B →
      Proof Γ (HoTTRaw.lambda A B body) (HoTTRaw.pi A B)
  | pair {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {a b : Term n} :
      Formed Γ A → Formed (Γ.snoc A) B → Proof Γ a A → Proof Γ b (B.substitute (Substitution.termSection a)) →
      Proof Γ (HoTTRaw.pair A B a b) (HoTTRaw.sigma A B)
  | refl {Γ : Context n} {A : Ty n} {a : Term n} :
      Formed Γ A → Proof Γ a A → Proof Γ (HoTTRaw.refl A a) (HoTTRaw.identity A a a)
  | piCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      Proof Γ a HoTTRaw.universeType → Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      Proof Γ (HoTTRaw.piCode a b) HoTTRaw.universeType
  | sigmaCode {Γ : Context n} {a : Term n} {b : Term (n+1)} :
      Proof Γ a HoTTRaw.universeType → Proof (Γ.snoc (HoTTRaw.decode a)) b HoTTRaw.universeType →
      Proof Γ (HoTTRaw.sigmaCode a b) HoTTRaw.universeType
  | identityCode {Γ : Context n} {code a b : Term n} :
      Proof Γ code HoTTRaw.universeType → Proof Γ a (HoTTRaw.decode code) → Proof Γ b (HoTTRaw.decode code) →
      Proof Γ (HoTTRaw.identityCode code a b) HoTTRaw.universeType
  | ua {Γ : Context n} : WellFormed Γ → Formed Context.empty HoTTUnivalence.uaType →
      Proof Γ HoTTRaw.ua (HoTTUnivalence.uaTypeAt n)
  | piHead {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {argument : Term n} :
      WellFormed Γ → Formed Γ A → Formed (Γ.snoc A) B → Proof Γ argument A →
      Proof (Γ.snoc (HoTTRaw.pi A B)) (piHeadTerm A B argument) (piHeadResult B argument)
  | sigmaHead {Γ : Context n} {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} :
      WellFormed Γ → Formed Γ A → Formed (Γ.snoc A) B → Formed (Γ.snoc (HoTTRaw.sigma A B)) C →
      Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)) →
      Proof (Γ.snoc (HoTTRaw.sigma A B)) (sigmaHeadTerm A B C branch) C
  | jHead {Γ : Context n} {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b : Term n} :
      WellFormed Γ → Formed Γ A → Formed (identityContext Γ A) C →
      Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)) → Proof Γ a A → Proof Γ b A →
      Proof (Γ.snoc (HoTTRaw.identity A a b)) (jHeadTerm A C branch a b) (C.substitute (HoTTRaw.identityEndpoints a b))
  | substitute {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term n} {map : Sub n m} :
      Proof Γ a A → SubstitutionProof Γ Δ map → Proof Δ (a.substitute map) (A.substitute map)
  | convert {Γ : Context n} {A B : Ty n} {a : Term n} : Proof Γ a A → TypeEquality Γ A B → Proof Γ a B
  | cut {Γ : Context n} {A : Ty n} {B : Ty (n+1)} {head : Term (n+1)} {value : Term n} :
      WellFormed Γ → Formed Γ A → Proof (Γ.snoc A) head B → Proof Γ value A →
      Proof Γ (head.substitute (Substitution.termSection value)) (B.substitute (Substitution.termSection value))
  | continuation {Γ : Context n} {R : Ty n} {K : Ty (n+1)} {head : Term n} {body : Term (n+1)} :
      WellFormed Γ → Formed Γ R → Proof Γ head R → Proof (Γ.snoc R) body K →
      Proof Γ (body.substitute (Substitution.termSection head)) (K.substitute (Substitution.termSection head))

/-- Structural sequent substitutions retain their cut composition and
    recursively checked proof at each extended declaration. -/
inductive SubstitutionProof : {n m : Nat} → Context n → Context m → Sub n m → Type where
  | identity {Γ : Context n} : WellFormed Γ → SubstitutionProof Γ Γ Expr.var
  | project {Γ : Context n} {A : Ty n} : Formed Γ A → SubstitutionProof Γ (Γ.snoc A) (Substitution.projection n)
  | empty {Δ : Context m} : WellFormed Δ → SubstitutionProof .empty Δ Fin.elim0
  | compose {Γ : Context n} {Δ : Context m} {X : Context k} {f : Sub n m} {g : Sub m k} :
      SubstitutionProof Γ Δ f → SubstitutionProof Δ X g → SubstitutionProof Γ X (f.thenDo g)
  | pair {Γ : Context n} {Δ : Context m} {A : Ty n} {a : Term m} {map : Sub n m} :
      Formed Γ A → SubstitutionProof Γ Δ map → Proof Δ a (A.substitute map) →
      SubstitutionProof (Γ.snoc A) Δ (map.snoc a)

end

mutual


/-- Read an entire sequent tree in the term formalism. Every head is the
    checked term in its principal context, and both cut forms use sections. -/
theorem Proof.read : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, Proof Γ a A → HasTerm Γ a A
  | _, _, _, _, .var address base => .var address base
  | _, _, _, _, .lambda domain codomain body => .lambda domain codomain (Proof.read body)
  | _, _, _, _, .pair domain codomain first next => .pair domain codomain (Proof.read first) (Proof.read next)
  | _, _, _, _, .refl type a => .refl type (Proof.read a)
  | _, _, _, _, .piCode domain codomain => .piCode (Proof.read domain) (Proof.read codomain)
  | _, _, _, _, .sigmaCode domain codomain => .sigmaCode (Proof.read domain) (Proof.read codomain)
  | _, _, _, _, .identityCode type first next => .identityCode (Proof.read type) (Proof.read first) (Proof.read next)
  | _, _, _, _, .ua base declaration => .ua base declaration
  | _, _, _, _, .piHead base domain codomain argument =>
    (HoTTSequent.piHead base domain codomain (Proof.read argument)).checked
  | _, _, _, _, .sigmaHead base domain codomain motive branch =>
    (HoTTSequent.sigmaHead base domain codomain motive (Proof.read branch)).checked
  | _, _, _, _, .jHead base type motive branch first next =>
    (HoTTSequent.jHead base type motive (Proof.read branch) (Proof.read first) (Proof.read next)).checked
  | _, _, _, _, .substitute original map => .substitute (Proof.read original) (SubstitutionProof.read map)
  | _, _, _, _, .convert original conversion => .convert (Proof.read original) conversion
  | _, _, _, _, .cut base type head value =>
    (Proof.read head).substitute (TypedSubstitution.termSection base type (Proof.read value))
  | _, _, _, _, .continuation base type head body =>
    (Proof.read body).substitute (TypedSubstitution.termSection base type (Proof.read head))
termination_by structural _ _ _ _ proof => proof

/-- Read the entire structural substitution, including all of the proofs
    which give its written component terms. -/
theorem SubstitutionProof.read : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m},
    SubstitutionProof Γ Δ map → TypedSubstitution Γ Δ map
  | _, _, _, _, _, .identity base => .identity base
  | _, _, _, _, _, .project type => .project type
  | _, _, _, _, _, .empty base => .empty base
  | _, _, _, _, _, .compose first next => .compose (SubstitutionProof.read first) (SubstitutionProof.read next)
  | _, _, _, _, _, .pair type earlier value => .pair type (SubstitutionProof.read earlier) (Proof.read value)
termination_by structural _ _ _ _ _ proof => proof

end

namespace Proof

variable {n : Nat} {Γ : Context n}

/-- Transport a proof along literal equalities of its reading and result. -/
def relabel {a b : Term n} {A B : Ty n} (term : a = b) (type : A = B) (tree : Proof Γ a A) : Proof Γ b B := by
  cases term
  cases type
  exact tree

/-- Translate one product elimination to a head and a section cut. -/
def productEliminate {A : Ty n} {B : Ty (n+1)} {f a : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (function : Proof Γ f (HoTTRaw.pi A B)) (argument : Proof Γ a A) :
    Proof Γ (HoTTRaw.apply A B f a) (B.substitute (Substitution.termSection a)) :=
  relabel (piHead_cut_term A B a f) (piHead_cut_result B a f)
    (.cut base (.pi domain codomain) (.piHead base domain codomain argument) function)

/-- Translate one sum elimination to the actual dependent branch head and a cut. -/
def sumEliminate {A : Ty n} {B C : Ty (n+1)} {branch : Term (n+2)} {principal : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B)
    (motive : Formed (Γ.snoc (HoTTRaw.sigma A B)) C)
    (body : Proof ((Γ.snoc A).snoc B) branch (C.substitute (sumBranchMap A B)))
    (pairProof : Proof Γ principal (HoTTRaw.sigma A B)) :
    Proof Γ (HoTTRaw.sigmaElim A B C branch principal) (C.substitute (Substitution.termSection principal)) :=
  relabel (sigmaHead_cut_term A B C branch principal) rfl
    (.cut base (.sigma domain codomain) (.sigmaHead base domain codomain motive body) pairProof)

/-- Translate one identity elimination to its actual motive, branch, and proof cut. -/
def identityEliminate {A : Ty n} {C : Ty (n+3)} {branch : Term (n+1)} {a b p : Term n}
    (base : WellFormed Γ) (domain : Formed Γ A) (motive : Formed (identityContext Γ A) C)
    (body : Proof (Γ.snoc A) branch (C.substitute (HoTTRaw.identityDiagonal A)))
    (first : Proof Γ a A) (next : Proof Γ b A) (path : Proof Γ p (HoTTRaw.identity A a b)) :
    Proof Γ (HoTTRaw.j A C branch a b p) (C.substitute (identityArguments a b p)) :=
  relabel (jHead_cut_term A C branch a b p) (jHead_cut_result C a b p)
    (.cut base (.identity domain first.read next.read) (.jHead base domain motive body first next) path)

end Proof

mutual

/-- Translate a term derivation of arbitrary depth. Eliminations become
    typed cuts of their translated heads. The exact source term and type
    are restored using the head readbacks. -/
theorem Proof.ofTerm : ∀ {n} {Γ : Context n} {a : Term n} {A : Ty n}, HasTerm Γ a A → Nonempty (Proof Γ a A)
  | _, _, _, _, .var address base => ⟨.var address base⟩
  | _, _, _, _, .lambda domain codomain body => by
    obtain ⟨bodyProof⟩ := Proof.ofTerm body
    exact ⟨.lambda domain codomain bodyProof⟩
  | _, _, _, _, .apply domain codomain function argument => by
    obtain ⟨functionProof⟩ := Proof.ofTerm function
    obtain ⟨argumentProof⟩ := Proof.ofTerm argument
    exact ⟨Proof.productEliminate (formed_context domain) domain codomain functionProof argumentProof⟩
  | _, _, _, _, .pair domain codomain first next => by
    obtain ⟨firstProof⟩ := Proof.ofTerm first
    obtain ⟨nextProof⟩ := Proof.ofTerm next
    exact ⟨.pair domain codomain firstProof nextProof⟩
  | _, _, _, _, .sigmaElim domain codomain motive branch principal => by
    obtain ⟨branchProof⟩ := Proof.ofTerm branch
    obtain ⟨principalProof⟩ := Proof.ofTerm principal
    exact ⟨Proof.sumEliminate (formed_context domain) domain codomain motive branchProof principalProof⟩
  | _, _, _, _, .refl type a => by
    obtain ⟨value⟩ := Proof.ofTerm a
    exact ⟨.refl type value⟩
  | _, _, _, _, .j type motive branch first next path => by
    obtain ⟨branchProof⟩ := Proof.ofTerm branch
    obtain ⟨firstProof⟩ := Proof.ofTerm first
    obtain ⟨nextProof⟩ := Proof.ofTerm next
    obtain ⟨pathProof⟩ := Proof.ofTerm path
    exact ⟨Proof.identityEliminate (formed_context type) type motive branchProof firstProof nextProof pathProof⟩
  | _, _, _, _, .piCode domain codomain => by
    obtain ⟨domainProof⟩ := Proof.ofTerm domain
    obtain ⟨codomainProof⟩ := Proof.ofTerm codomain
    exact ⟨.piCode domainProof codomainProof⟩
  | _, _, _, _, .sigmaCode domain codomain => by
    obtain ⟨domainProof⟩ := Proof.ofTerm domain
    obtain ⟨codomainProof⟩ := Proof.ofTerm codomain
    exact ⟨.sigmaCode domainProof codomainProof⟩
  | _, _, _, _, .identityCode type first next => by
    obtain ⟨typeProof⟩ := Proof.ofTerm type
    obtain ⟨firstProof⟩ := Proof.ofTerm first
    obtain ⟨nextProof⟩ := Proof.ofTerm next
    exact ⟨.identityCode typeProof firstProof nextProof⟩
  | _, _, _, _, .ua base declaration => ⟨.ua base declaration⟩
  | _, _, _, _, .substitute earlier map => by
    obtain ⟨earlierProof⟩ := Proof.ofTerm earlier
    obtain ⟨mapProof⟩ := SubstitutionProof.ofTerm map
    exact ⟨.substitute earlierProof mapProof⟩
  | _, _, _, _, .convert earlier conversion => by
    obtain ⟨earlierProof⟩ := Proof.ofTerm earlier
    exact ⟨.convert earlierProof conversion⟩
termination_by structural _ _ _ _ derived => derived

/-- Translate the written structural substitution and every term premise,
    at its original dependent declaration. -/
theorem SubstitutionProof.ofTerm : ∀ {n m} {Γ : Context n} {Δ : Context m} {map : Sub n m},
    TypedSubstitution Γ Δ map → Nonempty (SubstitutionProof Γ Δ map)
  | _, _, _, _, _, .identity base => ⟨.identity base⟩
  | _, _, _, _, _, .project type => ⟨.project type⟩
  | _, _, _, _, _, .empty base => ⟨.empty base⟩
  | _, _, _, _, _, .compose first next => by
    obtain ⟨firstProof⟩ := SubstitutionProof.ofTerm first
    obtain ⟨nextProof⟩ := SubstitutionProof.ofTerm next
    exact ⟨.compose firstProof nextProof⟩
  | _, _, _, _, _, .pair type earlier term => by
    obtain ⟨earlierProof⟩ := SubstitutionProof.ofTerm earlier
    obtain ⟨termProof⟩ := Proof.ofTerm term
    exact ⟨.pair type earlierProof termProof⟩
termination_by structural _ _ _ _ _ derived => derived

end

variable {n m : Nat} {Γ : Context n} {Δ : Context m} {A : Ty n}

abbrev CheckedTerm (Γ : Context n) (A : Ty n) := { expression : Term n // HasTerm Γ expression A }
abbrev SequentTerm (Γ : Context n) (A : Ty n) := Σ expression : Term n, Proof Γ expression A

/-- Read the original expression and its term derivation from a sequent. -/
def readTerm (term : SequentTerm Γ A) : CheckedTerm Γ A := ⟨term.1, term.2.read⟩

/-- Choose the structurally produced sequent witness of a term judgment. -/
noncomputable def compileTerm (term : CheckedTerm Γ A) : SequentTerm Γ A :=
  ⟨term.val, Classical.choice (Proof.ofTerm term.property)⟩

/-- Reading an arbitrary-depth translated term returns the same checked term. -/
@[simp] theorem readTerm_compileTerm (term : CheckedTerm Γ A) : readTerm (compileTerm term) = term :=
  Subtype.ext rfl

/-- Reading and recompiling preserves the exact expression of the sequent. -/
@[simp] theorem compileTerm_readTerm_expression (term : SequentTerm Γ A) : (compileTerm (readTerm term)).1 = term.1 := rfl

abbrev CheckedTuple (Γ : Context n) (Δ : Context m) := { map : Sub n m // TypedSubstitution Γ Δ map }
abbrev SequentTuple (Γ : Context n) (Δ : Context m) := Σ map : Sub n m, SubstitutionProof Γ Δ map

def readTuple (tuple : SequentTuple Γ Δ) : CheckedTuple Γ Δ := ⟨tuple.1, tuple.2.read⟩

noncomputable def compileTuple (tuple : CheckedTuple Γ Δ) : SequentTuple Γ Δ :=
  ⟨tuple.val, Classical.choice (SubstitutionProof.ofTerm tuple.property)⟩

@[simp] theorem readTuple_compileTuple (tuple : CheckedTuple Γ Δ) : readTuple (compileTuple tuple) = tuple :=
  Subtype.ext rfl

@[simp] theorem compileTuple_readTuple_map (tuple : SequentTuple Γ Δ) : (compileTuple (readTuple tuple)).1 = tuple.1 := rfl

end SyntacticCwF.HoTTSequent
