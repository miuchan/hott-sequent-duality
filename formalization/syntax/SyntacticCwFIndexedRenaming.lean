import SyntacticCwFIndexedSyntax

namespace SyntacticCwF.IndexedRaw

variable {L M : Type} (rename : L → M) {m n : Nat}

/-- Change only the literal symbols. Variables and binder positions are literal syntax. -/
def Expr.mapLiterals : Expr n L → Expr n M
  | .var i => .var i
  | .numeral k => .numeral (rename k)

def Ty.mapLiterals : Ty n L → Ty n M
  | .index => .index
  | .fibre name arg => .fibre name (arg.mapLiterals rename)

def Sub.mapLiterals (σ : Sub n m L) : Sub n m M := fun i => (σ i).mapLiterals rename

theorem Expr.mapLiterals_pull (a : Expr m L) (σ : Sub n m L) :
    (a.pull σ).mapLiterals rename = (a.mapLiterals rename).pull (Sub.mapLiterals rename σ) := by
  cases a <;> rfl

theorem Ty.mapLiterals_pull (A : Ty m L) (σ : Sub n m L) :
    (A.pull σ).mapLiterals rename = (A.mapLiterals rename).pull (Sub.mapLiterals rename σ) := by
  cases A with
  | index => rfl
  | fibre name a => exact congrArg (Ty.fibre name) (a.mapLiterals_pull rename σ)

theorem Sub.mapLiterals_snoc (σ : Sub n m L) (a : Expr n L) :
    mapLiterals rename (snoc σ a) = snoc (mapLiterals rename σ) (a.mapLiterals rename) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

def Context.mapLiterals {n : Nat} : Context L n → Context M n
  | .empty => .empty
  | .snoc Γ A => .snoc (mapLiterals Γ) (A.mapLiterals rename)

theorem Context.mapLiterals_lookup {n : Nat} (Γ : Context L n) (i : Fin n) :
    (Γ.lookup i).mapLiterals rename = (Γ.mapLiterals rename).lookup i := by
  induction Γ with
  | empty => exact Fin.elim0 i
  | snoc Γ A earlier =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact A.mapLiterals_pull rename (Sub.weakening _)
    · exact ((Γ.lookup j).mapLiterals_pull rename (Sub.weakening _)).trans
        (congrArg (fun type => type.pull (Sub.weakening _)) (earlier j))

theorem Context.mapLiterals_infer (Γ : Context L n) (a : Expr n L) :
    (Γ.infer a).mapLiterals rename = (Γ.mapLiterals rename).infer (a.mapLiterals rename) := by
  cases a with
  | numeral _ => rfl
  | var i => exact Γ.mapLiterals_lookup rename i

/-- Literal renaming reflects formation since it preserves the index constructor. -/
theorem Context.mapLiterals_forms_iff (Γ : Context L n) (A : Ty n L) :
    (Γ.mapLiterals rename).Forms (A.mapLiterals rename) ↔ Γ.Forms A := by
  cases A with
  | index => rfl
  | fibre _ a =>
    change (Γ.mapLiterals rename).infer (a.mapLiterals rename) = .index ↔ Γ.infer a = .index
    rw [← Γ.mapLiterals_infer rename a]
    cases Γ.infer a <;> simp [Ty.mapLiterals]

theorem Context.mapLiterals_valid_iff {n : Nat} (Γ : Context L n) :
    (Γ.mapLiterals rename).Valid ↔ Γ.Valid := by
  induction Γ with
  | empty => exact ⟨fun _ => .empty, fun _ => .empty⟩
  | snoc Γ A earlier =>
    constructor
    · intro valid
      cases valid with
      | snoc prior added =>
        exact .snoc (earlier.mp prior) ((Γ.mapLiterals_forms_iff rename A).mp added)
    · intro valid
      cases valid with
      | snoc prior added =>
        exact .snoc (earlier.mpr prior) ((Γ.mapLiterals_forms_iff rename A).mpr added)

theorem Context.mapLiterals_checks {Δ : Context L n} {Γ : Context L m} {σ : Sub n m L}
    (checked : Δ.Checks Γ σ) : (Δ.mapLiterals rename).Checks (Γ.mapLiterals rename) (Sub.mapLiterals rename σ) := by
  intro i
  exact (Δ.mapLiterals_infer rename (σ i)).symm.trans
    ((congrArg (Ty.mapLiterals rename) (checked i)).trans
      (((Γ.lookup i).mapLiterals_pull rename σ).trans
        (congrArg (fun type => type.pull (Sub.mapLiterals rename σ)) (Γ.mapLiterals_lookup rename i))))

end SyntacticCwF.IndexedRaw

namespace SyntacticCwF.IndexedSyntax

open IndexedRaw (Ty Expr Sub)

variable {L M : Type} (rename : L → M) {Γ Δ : Context L}

def mapContext (Γ : Context L) : Context M :=
  ⟨Γ.size, Γ.written.mapLiterals rename, (Γ.written.mapLiterals_valid_iff rename).mpr Γ.formed⟩

def mapType (A : TypeAt Γ) : TypeAt (mapContext rename Γ) :=
  ⟨A.val.mapLiterals rename, (Γ.written.mapLiterals_forms_iff rename A.val).mpr A.property⟩

def mapTerm {A : TypeAt Γ} (a : TermAt A) : TermAt (mapType rename A) :=
  ⟨a.val.mapLiterals rename, (Γ.written.mapLiterals_infer rename a.val).symm.trans
    (congrArg (Ty.mapLiterals rename) a.property)⟩

def mapSubstitution (f : Substitution Δ Γ) : Substitution (mapContext rename Δ) (mapContext rename Γ) :=
  ⟨Sub.mapLiterals rename f.val, IndexedRaw.Context.mapLiterals_checks rename f.property⟩

theorem mapSubstitution_id (Γ : Context L) : mapSubstitution rename (id Γ) = id (mapContext rename Γ) := rfl

theorem mapSubstitution_then {Ξ : Context L} (f : Substitution Ξ Δ) (g : Substitution Δ Γ) :
    mapSubstitution rename (thenDo f g) = thenDo (mapSubstitution rename f) (mapSubstitution rename g) :=
  Subtype.ext (funext fun i => (g.val i).mapLiterals_pull rename f.val)

theorem mapType_pull (A : TypeAt Γ) (f : Substitution Δ Γ) :
    mapType rename (pullType A f) = pullType (mapType rename A) (mapSubstitution rename f) :=
  Subtype.ext (A.val.mapLiterals_pull rename f.val)

private theorem term_heq {Γ : Context M} {A B : TypeAt Γ} (same : A = B)
    {a : TermAt A} {b : TermAt B} (raw : a.val = b.val) : HEq a b := by
  cases same
  exact heq_of_eq (Subtype.ext raw)

theorem mapTerm_pull {A : TypeAt Γ} (f : Substitution Δ Γ) (a : TermAt A) :
    HEq (mapTerm rename (pullTerm f a)) (pullTerm (mapSubstitution rename f) (mapTerm rename a)) :=
  term_heq (mapType_pull rename A f) (a.val.mapLiterals_pull rename f.val)

theorem mapContext_extend (A : TypeAt Γ) : mapContext rename (extend A) = extend (mapType rename A) := rfl

theorem mapSubstitution_project (A : TypeAt Γ) : mapSubstitution rename (project A) = project (mapType rename A) := rfl

private theorem transport_reads {X : Context M} {A B : TypeAt X} (same : A = B) (value : TermAt A) :
    (show TermAt B from same ▸ value).val = value.val := by
  cases same
  rfl

theorem mapSubstitution_pair (A : TypeAt Γ) (f : Substitution Δ Γ) (a : TermAt (pullType A f)) :
    mapSubstitution rename (pair A f a) =
      pair (mapType rename A) (mapSubstitution rename f)
        ((mapType_pull rename A f) ▸ mapTerm rename a) := by
  apply Subtype.ext
  have reads := transport_reads (mapType_pull rename A f) (mapTerm rename a)
  exact (Sub.mapLiterals_snoc rename f.val a.val).trans
    (congrArg (Sub.snoc (Sub.mapLiterals rename f.val)) reads.symm)

end SyntacticCwF.IndexedSyntax
