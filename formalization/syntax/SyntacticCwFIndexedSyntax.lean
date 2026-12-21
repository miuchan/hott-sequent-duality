import SyntacticCwFTelescopePullbacks
import SyntacticCwFIndexedRaw

namespace SyntacticCwF.IndexedSyntax

open IndexedRaw (Expr Ty Sub)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

/-- Contexts and their formation proofs, with no underlying semantic space. -/
structure Context (L : Type := Nat) where
  size : Nat
  written : IndexedRaw.Context L size
  formed : written.Valid

variable {L : Type}

abbrev TypeAt (Γ : Context L) := { A : Ty Γ.size L // Γ.written.Forms A }

abbrev TermAt {Γ : Context L} (A : TypeAt Γ) := { a : Expr Γ.size L // Γ.written.infer a = A.val }

abbrev Substitution (Δ Γ : Context L) := { f : Sub Δ.size Γ.size L // Δ.written.Checks Γ.written f }

variable {Γ Δ X Y : Context L}

def id (Γ : Context L) : Substitution Γ Γ := ⟨Sub.id Γ.size, Γ.written.checks_id⟩

def thenDo (f : Substitution X Δ) (g : Substitution Δ Γ) : Substitution X Γ :=
  ⟨Sub.thenDo f.val g.val, IndexedRaw.Context.checks_then f.property g.property⟩

/-- Substitutions are strictly associative and unital by their raw equations. -/
def contexts (L : Type := Nat) : SortCategory where
  Obj := Context L
  Hom := Substitution
  id := id
  thenDo := thenDo
  id_then f := Subtype.ext (Sub.id_then f.val)
  then_id f := Subtype.ext (Sub.then_id f.val)
  assoc f g h := Subtype.ext (Sub.assoc f.val g.val h.val)

def pullType (A : TypeAt Γ) (f : Substitution Δ Γ) : TypeAt Δ :=
  ⟨A.val.pull f.val, IndexedRaw.Context.forms_pull f.property A.property⟩

def pullTerm (f : Substitution Δ Γ) {A : TypeAt Γ} (a : TermAt A) : TermAt (pullType A f) :=
  ⟨a.val.pull f.val, (IndexedRaw.Context.infer_pull f.property a.val).trans (congrArg (Ty.pull f.val) a.property)⟩

theorem pullType_identity (A : TypeAt Γ) : pullType A (id Γ) = A :=
  Subtype.ext A.val.pull_identity

theorem pullType_comp (A : TypeAt Γ) (f : Substitution Δ Γ) (g : Substitution X Δ) :
    pullType (pullType A f) g = pullType A (thenDo g f) :=
  Subtype.ext (Ty.pull_comp g.val f.val A.val)

def extend (A : TypeAt Γ) : Context L := ⟨Γ.size+1, Γ.written.snoc A.val, .snoc Γ.formed A.property⟩

def project (A : TypeAt Γ) : Substitution (extend A) Γ :=
  ⟨Sub.weakening Γ.size, Γ.written.checks_weakening A.val⟩

def pair (A : TypeAt Γ) (f : Substitution Δ Γ) (a : TermAt (pullType A f)) : Substitution Δ (extend A) :=
  ⟨f.val.snoc a.val, IndexedRaw.Context.checks_snoc f.property a.property⟩

/-- Its last column names the actual newly added variable of the substitution. -/
def member (A : TypeAt Γ) (f : Substitution Δ (extend A)) : TermAt (pullType A (thenDo f (project A))) :=
  ⟨f.val (0 : Fin (Γ.size+1)), (f.property (0 : Fin (Γ.size+1))).trans (Ty.pull_comp f.val (Sub.weakening Γ.size) A.val)⟩

private theorem term_heq {Γ : Context L} {A B : TypeAt Γ} (same : A = B)
    {first : TermAt A} {next : TermAt B} (raw : first.val = next.val) : HEq first next := by
  cases same
  exact heq_of_eq (Subtype.ext raw)

theorem pair_project (A : TypeAt Γ) (f : Substitution Δ Γ) (a : TermAt (pullType A f)) :
    thenDo (pair A f a) (project A) = f :=
  Subtype.ext (Sub.snoc_weakening f.val a.val)

theorem pair_member (A : TypeAt Γ) (f : Substitution Δ Γ) (a : TermAt (pullType A f)) :
    HEq (member A (pair A f a)) a :=
  term_heq (congrArg (pullType A) (pair_project A f a)) rfl

theorem member_pair (A : TypeAt Γ) (f : Substitution Δ (extend A)) :
    pair A (thenDo f (project A)) (member A f) = f := by
  apply Subtype.ext
  funext address
  refine Fin.cases ?_ (fun earlier => ?_) address
  · rfl
  · rfl

theorem member_pull (A : TypeAt Γ) (f : Substitution Δ (extend A)) (g : Substitution X Δ) :
    HEq (member A (thenDo g f)) (pullTerm g (member A f)) :=
  term_heq ((congrArg (pullType A) ((contexts L).assoc g f (project A))).trans
    (pullType_comp A (thenDo f (project A)) g).symm) rfl

/-- The freely generated indexed syntax has split comprehension. All of
    the fields are witnessed by operations on written terms and substitutions. -/
def comprehension (L : Type := Nat) : Comprehension where
  contexts := contexts L
  Ty := TypeAt
  Tm := TermAt
  pullTy := pullType
  pullTm := fun f a => pullTerm f a
  pullTy_identity := pullType_identity
  pullTy_comp := pullType_comp
  extend := extend
  project := project
  member := member
  pair := pair
  pair_project := pair_project
  pair_member := pair_member
  member_pair := member_pair
  member_pull := member_pull

/-- The empty context has exactly the empty simultaneous substitution from any context. -/
def emptyContext : Context L := ⟨0, .empty, .empty⟩

def forgetAll (Γ : Context L) : Substitution Γ (emptyContext (L := L)) := ⟨Fin.elim0, fun impossible => Fin.elim0 impossible⟩

theorem to_empty_unique (f : Substitution Γ (emptyContext (L := L))) : f = forgetAll Γ :=
  Subtype.ext (funext fun impossible => Fin.elim0 impossible)

private theorem valid_prior {n : Nat} {prior : IndexedRaw.Context L n} {added : Ty n L}
    (valid : (prior.snoc added).Valid) : prior.Valid := by
  cases valid with
  | snoc previous _ => exact previous

private theorem valid_added {n : Nat} {prior : IndexedRaw.Context L n} {added : Ty n L}
    (valid : (prior.snoc added).Valid) : prior.Forms added := by
  cases valid with
  | snoc _ formed => exact formed

/-- Read each well-formed raw context as its sequence of literal
    context extensions, keeping every dependent declaration in its original scope. -/
def declarations : {n : Nat} → (written : IndexedRaw.Context L n) → (valid : written.Valid) →
    Telescope (comprehension L) (emptyContext (L := L)) ⟨n, written, valid⟩
  | _, .empty, _ => .empty
  | _, .snoc prior added, valid => .snoc (declarations prior (valid_prior valid)) ⟨added, valid_added valid⟩

section Example

/-- The context `i : index`. -/
def indexContext : Context := extend (Γ := emptyContext) ⟨.index, trivial⟩

/-- In that context, the family `F(i)` depends on the actual variable. -/
def indexedFamily (name : Nat) : TypeAt indexContext := ⟨.fibre name (.var (0 : Fin 1)), rfl⟩

/-- Specialization from the empty telescope sends the index to a numeral. -/
def specialize (value : Nat) : Substitution emptyContext indexContext :=
  pair (Γ := emptyContext) ⟨.index, trivial⟩ (id _) ⟨.numeral value, rfl⟩

@[simp] theorem specialization_reads (name value : Nat) :
    (pullType (indexedFamily name) (specialize value)).val = .fibre name (.numeral value) := rfl

/-- Different substitutions for `i` give different written types in this family. -/
theorem specialization_injective (name : Nat) {first next : Nat}
    (same : pullType (indexedFamily name) (specialize first) = pullType (indexedFamily name) (specialize next)) :
    first = next :=
  Expr.numeral.inj (Ty.fibre.inj (congrArg Subtype.val same)).2

/-- The newest variable of `(i : index, x : F(i))` is typed over `i`. -/
def dependentVariable (name : Nat) : TermAt (pullType (indexedFamily name) (project (indexedFamily name))) :=
  ⟨.var (0 : Fin 2), rfl⟩

theorem dependentVariable_index (name : Nat) :
    (pullType (indexedFamily name) (project (indexedFamily name))).val = .fibre name (.var (0 : Fin 1).succ) := rfl

/-- The pullback of `(i : index, x : F(i)) → (i : index)` along a numeral
    is the actual one-variable telescope at that numeral. -/
abbrev specializedPullback (name value : Nat) := (comprehension Nat).projectionPullback (indexedFamily name) (specialize value)

theorem specializedPullback_reads (name value : Nat) :
    (specializedPullback name value).apex.written = (.empty : IndexedRaw.Context Nat 0).snoc (.fibre name (.numeral value)) := rfl

end Example
end SyntacticCwF.IndexedSyntax
