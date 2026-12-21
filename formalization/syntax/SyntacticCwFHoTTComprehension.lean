import SyntacticCwFTelescopePullbacks
import SyntacticCwFHoTTTypedIdentity

namespace SyntacticCwF.HoTTComprehension

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open HoTTJudgments (Context Formed HasTerm TypedSubstitution WellFormed)
open HoTTRaw (Sub Term Ty)
open RawBinders (Expr Substitution)

/-- A formed telescope of the written dependent calculus. -/
structure TelescopeContext where
  size : Nat
  written : Context size
  formed : WellFormed written

abbrev TypeAt (Γ : TelescopeContext) := { A : Ty Γ.size // Formed Γ.written A }
abbrev TermAt {Γ : TelescopeContext} (A : TypeAt Γ) := { a : Term Γ.size // HasTerm Γ.written a A.val }
abbrev Hom (Δ Γ : TelescopeContext) := { f : Sub Γ.size Δ.size // TypedSubstitution Γ.written Δ.written f }

variable {Γ Δ X : TelescopeContext}

def identity (Γ : TelescopeContext) : Hom Γ Γ := ⟨Expr.var, .identity Γ.formed⟩

def thenDo (f : Hom X Δ) (g : Hom Δ Γ) : Hom X Γ := ⟨g.val.thenDo f.val, g.property.compose f.property⟩

abbrev contexts : SortCategory where
  Obj := TelescopeContext
  Hom := Hom
  id := identity
  thenDo := thenDo
  id_then f := Subtype.ext (funext fun i => Expr.substitute_identity (f.val i))
  then_id _ := rfl
  assoc f g h := Subtype.ext (funext fun i => (Expr.substitute_comp g.val f.val (h.val i)).symm)

def pullType (A : TypeAt Γ) (f : Hom Δ Γ) : TypeAt Δ :=
  ⟨A.val.substitute f.val, A.property.substitute f.property⟩

def pullTerm (f : Hom Δ Γ) {A : TypeAt Γ} (a : TermAt A) : TermAt (pullType A f) :=
  ⟨a.val.substitute f.val, a.property.substitute f.property⟩

theorem pullType_identity (A : TypeAt Γ) : pullType A (identity Γ) = A :=
  Subtype.ext (Expr.substitute_identity A.val)

theorem pullType_comp (A : TypeAt Γ) (f : Hom Δ Γ) (g : Hom X Δ) :
    pullType (pullType A f) g = pullType A (thenDo g f) :=
  Subtype.ext (Expr.substitute_comp f.val g.val A.val)

abbrev extend (A : TypeAt Γ) : TelescopeContext := ⟨Γ.size+1, Γ.written.snoc A.val, .snoc Γ.formed A.property⟩

def project (A : TypeAt Γ) : Hom (extend A) Γ := ⟨Substitution.projection Γ.size, .project A.property⟩

def pair (A : TypeAt Γ) (f : Hom Δ Γ) (a : TermAt (pullType A f)) : Hom Δ (extend A) :=
  ⟨f.val.snoc a.val, .pair A.property f.property a.property⟩

/-- The last coordinate is typed by substituting into the actual last variable. -/
def member (A : TypeAt Γ) (f : Hom Δ (extend A)) : TermAt (pullType A (thenDo f (project A))) := by
  let last : Fin (Γ.size+1) := 0
  let map : Sub (Γ.size+1) Δ.size := f.val
  refine ⟨map last, ?_⟩
  have variableAt : HasTerm (Γ.written.snoc A.val) (.var last) (HoTTJudgments.weaken A.val) :=
    .var last (.snoc Γ.formed A.property)
  have specialized := variableAt.substitute f.property
  have result : (HoTTJudgments.weaken A.val).substitute map =
      A.val.substitute ((Substitution.projection Γ.size).thenDo map) :=
    (congrArg (fun ty => ty.substitute map) (HoTTJudgments.substitute_projection A.val).symm).trans
      (Expr.substitute_comp (Substitution.projection Γ.size) map A.val)
  change HasTerm Δ.written (map last) (A.val.substitute ((Substitution.projection Γ.size).thenDo map))
  rw [← result]
  exact specialized

private theorem term_heq {A B : TypeAt Γ} (same : A = B) {a : TermAt A} {b : TermAt B}
    (expression : a.val = b.val) : HEq a b := by
  cases same
  exact heq_of_eq (Subtype.ext expression)

theorem pair_project (A : TypeAt Γ) (f : Hom Δ Γ) (a : TermAt (pullType A f)) :
    thenDo (pair A f a) (project A) = f := rfl

theorem pair_member (A : TypeAt Γ) (f : Hom Δ Γ) (a : TermAt (pullType A f)) : HEq (member A (pair A f a)) a :=
  term_heq (congrArg (pullType A) (pair_project A f a)) rfl

theorem member_pair (A : TypeAt Γ) (f : Hom Δ (extend A)) : pair A (thenDo f (project A)) (member A f) = f :=
  Subtype.ext (Substitution.tuple_eta f.val)

theorem member_pull (A : TypeAt Γ) (f : Hom Δ (extend A)) (g : Hom X Δ) :
    HEq (member A (thenDo g f)) (pullTerm g (member A f)) :=
  term_heq ((congrArg (pullType A) (contexts.assoc g f (project A))).trans
    (pullType_comp A (thenDo f (project A)) g).symm) rfl

/-- Formation and substitution of the present HoTT core realize split comprehension.
    The structural laws here are strict equalities of written substitutions. -/
abbrev comprehension : Comprehension where
  contexts := contexts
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

def emptyContext : TelescopeContext := ⟨0, .empty, .empty⟩

def forgetAll (Γ : TelescopeContext) : Hom Γ emptyContext := ⟨Fin.elim0, .empty Γ.formed⟩

theorem forget_unique (f : Hom Γ emptyContext) : f = forgetAll Γ :=
  Subtype.ext (funext fun i => Fin.elim0 i)

private theorem previous_formed {n : Nat} {prior : Context n} {added : Ty n} (checked : WellFormed (prior.snoc added)) :
    WellFormed prior := by
  cases checked with
  | snoc checked _ => exact checked

private theorem added_formed {n : Nat} {prior : Context n} {added : Ty n} (checked : WellFormed (prior.snoc added)) :
    Formed prior added := by
  cases checked with
  | snoc _ checked => exact checked

/-- Every written context is generated from the empty context by actual formed extensions. -/
def declarations : {n : Nat} → (Γ : Context n) → (formed : WellFormed Γ) →
    Telescope comprehension emptyContext ⟨n, Γ, formed⟩
  | _, .empty, _ => .empty
  | _, .snoc prior added, formed => .snoc (declarations prior (previous_formed formed)) ⟨added, added_formed formed⟩

end SyntacticCwF.HoTTComprehension
