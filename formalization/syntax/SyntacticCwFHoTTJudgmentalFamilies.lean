import SyntacticCwFHoTTJudgmentalArrows

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTJudgments (TermEquality TypeEquality)

variable {Γ Δ X : TelescopeContext}

def typeSetoid (Γ : TelescopeContext) : Setoid (TypeAt Γ) where
  r A B := TypeEquality Γ.written A.val B.val
  iseqv := ⟨fun A => .refl A.property, TypeEquality.symm, TypeEquality.trans⟩

abbrev Family (Γ : TelescopeContext) := Quotient (typeSetoid Γ)

def familyClass (A : TypeAt Γ) : Family Γ := Quotient.mk _ A

theorem familyClass_eq_iff {A B : TypeAt Γ} : familyClass A = familyClass B ↔ TypeEquality Γ.written A.val B.val :=
  ⟨fun same => Quotient.exact (s := typeSetoid Γ) same, fun eq => Quotient.sound (s := typeSetoid Γ) eq⟩

abbrev WrittenJudgment (Γ : TelescopeContext) := (A : TypeAt Γ) × TermAt A

def judgmentSetoid (Γ : TelescopeContext) : Setoid (WrittenJudgment Γ) where
  r a b := TypeEquality Γ.written a.1.val b.1.val ∧ TermEquality Γ.written a.2.val b.2.val a.1.val
  iseqv := ⟨fun a => ⟨.refl a.1.property, .refl a.2.property⟩,
    fun same => ⟨same.1.symm, same.2.symm.convert same.1⟩,
    fun first next => ⟨first.1.trans next.1, first.2.trans (next.2.convert first.1.symm)⟩⟩

abbrev Judgment (Γ : TelescopeContext) := Quotient (judgmentSetoid Γ)

def judgmentClass (written : WrittenJudgment Γ) : Judgment Γ := Quotient.mk _ written

theorem judgmentClass_eq_iff {first next : WrittenJudgment Γ} :
    judgmentClass first = judgmentClass next ↔
      TypeEquality Γ.written first.1.val next.1.val ∧ TermEquality Γ.written first.2.val next.2.val first.1.val :=
  ⟨fun same => Quotient.exact (s := judgmentSetoid Γ) same, fun eq => Quotient.sound (s := judgmentSetoid Γ) eq⟩

def familyOf (j : Judgment Γ) : Family Γ :=
  Quotient.liftOn j (fun raw => familyClass raw.1) fun _ _ equation => familyClass_eq_iff.mpr equation.1

abbrev Member {Γ : TelescopeContext} (A : Family Γ) := { j : Judgment Γ // familyOf j = A }

def named {A : TypeAt Γ} (a : TermAt A) : Member (familyClass A) := ⟨judgmentClass ⟨A, a⟩, rfl⟩

theorem member_heq {A B : Family Γ} {a : Member A} {b : Member B} (sameFamily : A = B) (sameValue : a.val = b.val) : HEq a b := by
  cases sameFamily
  exact heq_of_eq (Subtype.ext sameValue)

def pullFamily (A : Family Γ) (f : Arrow Δ Γ) : Family Δ :=
  Quotient.liftOn₂ A f (fun A map => familyClass (pullType A map)) fun _ first new _ typeRead arrows =>
    familyClass_eq_iff.mpr ((typeRead.substitute first.property).trans (arrows.typeEquality new))

def pullJudgment (j : Judgment Γ) (f : Arrow Δ Γ) : Judgment Δ :=
  Quotient.liftOn₂ j f (fun raw map => judgmentClass ⟨pullType raw.1 map, pullTerm map raw.2⟩) fun _ first new _ reads arrows => by
    have typeRead := reads.1.substitute first.property
    have termRead := reads.2.substitute first.property
    exact judgmentClass_eq_iff.mpr ⟨typeRead.trans (arrows.typeEquality new.1),
      termRead.trans ((arrows.termEquality new.2).convert typeRead.symm)⟩

theorem familyOf_pull (j : Judgment Γ) (f : Arrow Δ Γ) : familyOf (pullJudgment j f) = pullFamily (familyOf j) f :=
  Quotient.inductionOn₂ j f (fun _ _ => rfl)

def pullMember (f : Arrow Δ Γ) {A : Family Γ} (a : Member A) : Member (pullFamily A f) :=
  ⟨pullJudgment a.val f, (familyOf_pull a.val f).trans (congrArg (fun A => pullFamily A f) a.property)⟩

theorem pullFamily_identity (A : Family Γ) : pullFamily A (classOf (identity Γ)) = A :=
  Quotient.inductionOn A fun raw => congrArg familyClass (pullType_identity raw)

theorem pullFamily_comp (A : Family Γ) (f : Arrow Δ Γ) (g : Arrow X Δ) :
    pullFamily (pullFamily A f) g = pullFamily A (comp g f) :=
  Quotient.inductionOn₃ A f g fun raw first next => congrArg familyClass (pullType_comp raw first next)

theorem writtenJudgment_ext {a b : WrittenJudgment Γ} (typeRead : a.1 = b.1) (valueRead : a.2.val = b.2.val) : a = b := by
  obtain ⟨A, first⟩ := a
  obtain ⟨B, next⟩ := b
  cases typeRead
  exact congrArg (fun value : TermAt A => (⟨A, value⟩ : WrittenJudgment Γ)) (Subtype.ext valueRead)

theorem pullJudgment_identity (j : Judgment Γ) : pullJudgment j (classOf (identity Γ)) = j :=
  Quotient.inductionOn j fun raw => by
    have types := pullType_identity raw.1
    have values : (pullTerm (identity Γ) raw.2).val = raw.2.val := RawBinders.Expr.substitute_identity _
    exact congrArg judgmentClass (writtenJudgment_ext types values)

theorem pullJudgment_comp (j : Judgment Γ) (f : Arrow Δ Γ) (g : Arrow X Δ) :
    pullJudgment (pullJudgment j f) g = pullJudgment j (comp g f) :=
  Quotient.inductionOn₃ j f g fun raw first next => by
    have types := pullType_comp raw.1 first next
    have values : (pullTerm next (pullTerm first raw.2)).val = (pullTerm (thenDo next first) raw.2).val :=
      RawBinders.Expr.substitute_comp first.val next.val raw.2.val
    exact congrArg judgmentClass (writtenJudgment_ext types values)

noncomputable def familyRepresentative (A : Family Γ) : TypeAt Γ :=
  Classical.choose (Quotient.inductionOn A (motive := fun a => ∃ raw, familyClass raw = a) fun raw => ⟨raw, rfl⟩)

@[simp] theorem familyClass_representative (A : Family Γ) : familyClass (familyRepresentative A) = A :=
  Classical.choose_spec (Quotient.inductionOn A (motive := fun a => ∃ raw, familyClass raw = a) fun raw => ⟨raw, rfl⟩)

noncomputable def judgmentRepresentative (a : Judgment Γ) : WrittenJudgment Γ :=
  Classical.choose (Quotient.inductionOn a (motive := fun j => ∃ raw, judgmentClass raw = j) fun raw => ⟨raw, rfl⟩)

@[simp] theorem judgmentClass_representative (a : Judgment Γ) : judgmentClass (judgmentRepresentative a) = a :=
  Classical.choose_spec (Quotient.inductionOn a (motive := fun j => ∃ raw, judgmentClass raw = j) fun raw => ⟨raw, rfl⟩)

end SyntacticCwF.HoTTComprehension.Judgmental
