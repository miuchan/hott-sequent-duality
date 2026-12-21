import SyntacticCwFHoTTRegularity
import SyntacticCwFHoTTJudgmentalComprehension

namespace SyntacticCwF.HoTTJudgments

open HoTTRaw (Term Ty Sub)
open RawBinders (Expr Substitution)

variable {n : Nat} {Γ Δ : Context n}

theorem TypedSubstitution.convertType (identity : TypedSubstitution Γ Δ Expr.var) {A : Ty n} (type : Formed Γ A) :
    Formed Δ A := by
  have read := type.substitute identity
  rw [Expr.substitute_identity] at read
  exact read

theorem TypedSubstitution.convertTerm (identity : TypedSubstitution Γ Δ Expr.var) {A : Ty n} {a : Term n}
    (term : HasTerm Γ a A) : HasTerm Δ a A := by
  have read := term.substitute identity
  rw [Expr.substitute_identity, Expr.substitute_identity] at read
  exact read

theorem TypedSubstitution.convertTypeEquality (identity : TypedSubstitution Γ Δ Expr.var) {A B : Ty n}
    (equality : TypeEquality Γ A B) : TypeEquality Δ A B := by
  have read := equality.substitute identity
  rw [Expr.substitute_identity, Expr.substitute_identity] at read
  exact read

theorem TypedSubstitution.convertTermEquality (identity : TypedSubstitution Γ Δ Expr.var) {A : Ty n} {a b : Term n}
    (equality : TermEquality Γ a b A) : TermEquality Δ a b A := by
  have read := equality.substitute identity
  rw [Expr.substitute_identity, Expr.substitute_identity, Expr.substitute_identity] at read
  exact read

/-- Convert the newest declaration using an actual typed substitution with
    identity coordinates on the earlier context. -/
theorem TypedSubstitution.convertExtension (identity : TypedSubstitution Γ Δ Expr.var) (target : WellFormed Δ)
    {A B : Ty n} (sourceType : Formed Γ A) (equality : TypeEquality Δ A B) :
    TypedSubstitution (Γ.snoc A) (Δ.snoc B) Expr.var := by
  have targetType := equality.endpoints.2
  let projection : Sub n (n+1) := Substitution.projection n
  have earlier : TypedSubstitution Γ (Δ.snoc B) projection := identity.compose (.project targetType)
  have bound : HasTerm (Δ.snoc B) (newest n) (B.substitute projection) := by
    rw [substitute_projection]
    exact .var 0 (.snoc target targetType)
  have atSource := bound.convert (equality.symm.substitute (.project targetType))
  have paired := earlier.pair sourceType atSource
  have all : projection.snoc (newest n) = Expr.var := funext fun position => Fin.cases rfl (fun _ => rfl) position
  exact all ▸ paired

/-- Pointwise judgmental conversion of successive declarations. The later
    type equality is checked in the converted prefix. -/
inductive ContextEquality : {n : Nat} → Context n → Context n → Prop where
  | empty : ContextEquality .empty .empty
  | snoc {n : Nat} {Γ Δ : Context n} {A B : Ty n} : ContextEquality Γ Δ → Formed Γ A → TypeEquality Δ A B →
      ContextEquality (Γ.snoc A) (Δ.snoc B)

/-- Both directions of context conversion have literal identity coordinates. -/
structure ContextConversion (Γ Δ : Context n) : Prop where
  sourceFormed : WellFormed Γ
  targetFormed : WellFormed Δ
  forward : TypedSubstitution Γ Δ Expr.var
  backward : TypedSubstitution Δ Γ Expr.var

theorem ContextEquality.conversion : ∀ {n : Nat} {Γ Δ : Context n}, ContextEquality Γ Δ → ContextConversion Γ Δ
  | _, _, _, .empty => ⟨.empty, .empty, .identity .empty, .identity .empty⟩
  | _, _, _, .snoc earlier sourceType head =>
    let before := earlier.conversion
    let targetType := head.endpoints.2
    ⟨.snoc before.sourceFormed sourceType, .snoc before.targetFormed targetType,
      before.forward.convertExtension before.targetFormed sourceType head,
      before.backward.convertExtension before.sourceFormed targetType (before.backward.convertTypeEquality head.symm)⟩
termination_by structural _ _ _ eq => eq

theorem ContextEquality.refl : ∀ {n : Nat} {Γ : Context n}, WellFormed Γ → ContextEquality Γ Γ
  | _, _, .empty => .empty
  | _, _, .snoc earlier type => .snoc (ContextEquality.refl earlier) type (.refl type)
termination_by structural _ _ formed => formed

theorem ContextEquality.symm : ∀ {n : Nat} {Γ Δ : Context n}, ContextEquality Γ Δ → ContextEquality Δ Γ
  | _, _, _, .empty => .empty
  | _, _, _, .snoc earlier _ head =>
    .snoc earlier.symm head.endpoints.2 (earlier.conversion.backward.convertTypeEquality head.symm)
termination_by structural _ _ _ eq => eq

theorem ContextEquality.trans : ∀ {n : Nat} {Γ Δ Θ : Context n}, ContextEquality Γ Δ → ContextEquality Δ Θ → ContextEquality Γ Θ
  | _, _, _, _, .empty, .empty => .empty
  | _, _, _, _, .snoc before source head, .snoc later _ next =>
    .snoc (before.trans later) source ((later.conversion.forward.convertTypeEquality head).trans next)
termination_by structural _ _ _ _ first _ => first

end SyntacticCwF.HoTTJudgments

namespace SyntacticCwF.HoTTComprehension

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open HoTTJudgments (Context TypeEquality TypedSubstitution)
open RawBinders (Expr)

variable {Γ : TelescopeContext} {A B : TypeAt Γ}

/-- Two judgmentally equal declarations give a context conversion whose
    underlying substitution is the literal identity tuple. -/
def convertExtension (same : TypeEquality Γ.written A.val B.val) : Hom (extend A) (extend B) :=
  ⟨Expr.var, (TypedSubstitution.identity Γ.formed).convertExtension Γ.formed B.property same.symm⟩

def convertExtension_inverse (same : TypeEquality Γ.written A.val B.val) : Inverse (E := contexts) (convertExtension same) where
  inv := convertExtension same.symm
  forward_inv := rfl
  inv_forward := rfl

theorem convertExtension_projection (same : TypeEquality Γ.written A.val B.val) :
    thenDo (convertExtension same) (project B) = project A := rfl

end SyntacticCwF.HoTTComprehension
