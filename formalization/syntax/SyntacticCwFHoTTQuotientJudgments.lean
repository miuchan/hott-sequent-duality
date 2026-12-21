import SyntacticCwFHoTTQuotientArrows
import SyntacticCwFHoTTRegularity

namespace SyntacticCwF.HoTTComprehension.Conversion

open HoTTJudgments (Formed HasTerm)
open HoTTRaw (ExpressionClass expressionClass pullClass pullClass_comp pullClass_congr)
open RawBinders (Expr)

variable {Γ Δ X : TelescopeContext}

/-- A type class represented by a formed type of the written context. -/
def TypeClasses (Γ : TelescopeContext) :=
  { A : ExpressionClass Γ.size .type // ∃ raw, Formed Γ.written raw ∧ expressionClass raw = A }

def typeClass (A : TypeAt Γ) : TypeClasses Γ := ⟨expressionClass A.val, ⟨A.val, A.property, rfl⟩⟩

/-- The recorded class of the written type accompanies the recorded term.
    The two have a single common typing derivation among their representatives. -/
def Judgments (Γ : TelescopeContext) :=
  { j : TypeClasses Γ × ExpressionClass Γ.size .term // ∃ A a, HasTerm Γ.written a A ∧
      expressionClass A = j.1.val ∧ expressionClass a = j.2 }

def judgmentClass {A : TypeAt Γ} (a : TermAt A) : Judgments Γ :=
  ⟨⟨typeClass A, expressionClass a.val⟩, ⟨A.val, a.val, a.property, rfl, rfl⟩⟩

private def pullTypeAlong (f : Hom Δ Γ) (A : TypeClasses Γ) : TypeClasses Δ := by
  refine ⟨pullClass f.val A.val, ?_⟩
  obtain ⟨raw, formed, reads⟩ := A.property
  exact ⟨raw.substitute f.val, formed.substitute f.property, congrArg (pullClass f.val) reads⟩

def pullTypeClass (f : Arrow Δ Γ) (A : TypeClasses Γ) : TypeClasses Δ :=
  Quotient.liftOn f (fun written => pullTypeAlong written A)
    (fun _ _ equation => Subtype.ext (pullClass_congr equation A.val))

private def pullJudgmentAlong (f : Hom Δ Γ) (j : Judgments Γ) : Judgments Δ := by
  refine ⟨⟨pullTypeAlong f j.val.1, pullClass f.val j.val.2⟩, ?_⟩
  obtain ⟨A, a, typed, typeRead, termRead⟩ := j.property
  exact ⟨A.substitute f.val, a.substitute f.val, typed.substitute f.property,
    congrArg (pullClass f.val) typeRead, congrArg (pullClass f.val) termRead⟩

def pullJudgment (f : Arrow Δ Γ) (j : Judgments Γ) : Judgments Δ :=
  Quotient.liftOn f (fun written => pullJudgmentAlong written j) (fun _ _ equation => Subtype.ext
    (Prod.ext (Subtype.ext (pullClass_congr equation j.val.1.val)) (pullClass_congr equation j.val.2)))

/-- A quotient term always reindexes to the quotient of its original type's reindexing. -/
theorem pullJudgment_type (f : Arrow Δ Γ) (j : Judgments Γ) :
    (pullJudgment f j).val.1 = pullTypeClass f j.val.1 :=
  Quotient.inductionOn f (fun _ => rfl)

@[simp] theorem pullTypeClass_classOf (f : Hom Δ Γ) (A : TypeAt Γ) :
    pullTypeClass (classOf f) (typeClass A) = typeClass (pullType A f) := rfl

@[simp] theorem pullJudgment_classOf (f : Hom Δ Γ) {A : TypeAt Γ} (a : TermAt A) :
    pullJudgment (classOf f) (judgmentClass a) = judgmentClass (pullTerm f a) := rfl

private theorem pullClass_identity {scope : Nat} {kind : RawBinders.Kind} (expression : ExpressionClass scope kind) :
    pullClass Expr.var expression = expression :=
  Quotient.inductionOn expression (fun raw => congrArg expressionClass (Expr.substitute_identity raw))

theorem pullTypeClass_identity (A : TypeClasses Γ) : pullTypeClass (classOf (identity Γ)) A = A :=
  Subtype.ext (pullClass_identity A.val)

theorem pullJudgment_identity (j : Judgments Γ) : pullJudgment (classOf (identity Γ)) j = j :=
  Subtype.ext (Prod.ext (pullTypeClass_identity j.val.1) (pullClass_identity j.val.2))

theorem pullTypeClass_comp (f : Arrow Δ Γ) (g : Arrow X Δ) (A : TypeClasses Γ) :
    pullTypeClass g (pullTypeClass f A) = pullTypeClass (comp g f) A :=
  Quotient.inductionOn₂ f g fun first second => Subtype.ext (pullClass_comp first.val second.val A.val)

theorem pullJudgment_comp (f : Arrow Δ Γ) (g : Arrow X Δ) (j : Judgments Γ) :
    pullJudgment g (pullJudgment f j) = pullJudgment (comp g f) j :=
  Quotient.inductionOn₂ f g fun first second => Subtype.ext (Prod.ext
    (pullTypeClass_comp (classOf first) (classOf second) j.val.1) (pullClass_comp first.val second.val j.val.2))

end SyntacticCwF.HoTTComprehension.Conversion
