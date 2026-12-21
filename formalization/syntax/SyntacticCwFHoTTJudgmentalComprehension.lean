import SyntacticCwFHoTTJudgmentalFamilies
import SyntacticCwFHoTTJudgmentalPullbacks

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTJudgments (HasTerm TermEquality TypeEquality)

variable {Γ Δ X : TelescopeContext}

noncomputable abbrev extension (A : Family Γ) : TelescopeContext := extend (familyRepresentative A)

noncomputable def projection (A : Family Γ) : Arrow (extension A) Γ := classOf (project (familyRepresentative A))

theorem pullFamily_representatives (A : Family Γ) (f : Arrow Δ Γ) :
    pullFamily A f = familyClass (pullType (familyRepresentative A) (representative f)) := by
  change pullFamily A f = pullFamily (familyClass (familyRepresentative A)) (classOf (representative f))
  rw [familyClass_representative, classOf_representative]

private noncomputable def readWritten (A : Family Γ) (f : Hom X (extension A)) : Judgment X :=
  let R := familyRepresentative A
  judgmentClass ⟨pullType R (thenDo f (project R)), member R f⟩

private theorem readWritten_family (A : Family Γ) (f : Hom X (extension A)) :
    familyOf (readWritten A f) = pullFamily A (comp (classOf f) (projection A)) := by
  change pullFamily (familyClass (familyRepresentative A)) (comp (classOf f) (projection A)) = _
  rw [familyClass_representative]

noncomputable def readMember (A : Family Γ) (f : Arrow Δ (extension A)) : Member (pullFamily A (comp f (projection A))) :=
  ⟨readWritten A (representative f), (readWritten_family A (representative f)).trans
    (congrArg (fun map => pullFamily A (comp map (projection A))) (classOf_representative f))⟩

private theorem readWritten_congr (A : Family Γ) {f g : Hom X (extension A)} (same : CoordinatesEqual f g) :
    readWritten A f = readWritten A g :=
  judgmentClass_eq_iff.mpr ⟨(same.postcompose (project (familyRepresentative A))).typeEquality (familyRepresentative A),
    same.member_congr (familyRepresentative A)⟩

theorem readMember_written (A : Family Γ) {f : Arrow X (extension A)} (raw : Hom X (extension A)) (names : classOf raw = f) :
    (readMember A f).val = readWritten A raw :=
  readWritten_congr A (class_eq_iff.mp ((classOf_representative f).trans names.symm))

theorem readMember_literal (A : Family Γ) {f : Arrow X (extension A)} (raw : Hom X (extension A)) (names : classOf raw = f) :
    (readMember A f).val = judgmentClass
      ⟨pullType (familyRepresentative A) (thenDo raw (project (familyRepresentative A))), member (familyRepresentative A) raw⟩ :=
  readMember_written A raw names

private theorem memberType {B : TypeAt Δ} (a : Judgment Δ) (typed : familyOf a = familyClass B) :
    TypeEquality Δ.written (judgmentRepresentative a).1.val B.val :=
  familyClass_eq_iff.mp ((congrArg familyOf (judgmentClass_representative a)).trans typed)

/-- Choose a member representative and convert it to the specified written
    type using equality in the typed family quotient. -/
noncomputable def memberAt (B : TypeAt Δ) (a : Judgment Δ) (typed : familyOf a = familyClass B) : TermAt B :=
  let written := judgmentRepresentative a
  ⟨written.2.val, written.2.property.convert (memberType a typed)⟩

theorem memberAt_reads (B : TypeAt Δ) (a : Judgment Δ) (typed : familyOf a = familyClass B) :
    judgmentClass ⟨B, memberAt B a typed⟩ = a := by
  have same : judgmentClass ⟨B, memberAt B a typed⟩ = judgmentClass (judgmentRepresentative a) :=
    judgmentClass_eq_iff.mpr ⟨(memberType a typed).symm, .refl (memberAt B a typed).property⟩
  exact same.trans (judgmentClass_representative a)

/-- Reading a named judgment at the same written type compares directly with
    the original term by typed equality at that type. -/
theorem memberAt_named {B : TypeAt Δ} (a : TermAt B) (typed : familyOf (named a).val = familyClass B) :
    TermEquality Δ.written (memberAt B (named a).val typed).val a.val B.val :=
  (judgmentClass_eq_iff.mp (memberAt_reads B (named a).val typed)).2

private noncomputable def namedValue (A : Family Γ) (f : Arrow Δ Γ) (a : Member (pullFamily A f)) :
    TermAt (pullType (familyRepresentative A) (representative f)) :=
  memberAt (pullType (familyRepresentative A) (representative f)) a.val (a.property.trans (pullFamily_representatives A f))

private theorem namedValue_reads (A : Family Γ) (f : Arrow Δ Γ) (a : Member (pullFamily A f)) :
    judgmentClass ⟨pullType (familyRepresentative A) (representative f), namedValue A f a⟩ = a.val :=
  memberAt_reads (pullType (familyRepresentative A) (representative f)) a.val _

noncomputable def nameMember (A : Family Γ) (f : Arrow Δ Γ) (a : Member (pullFamily A f)) : Arrow Δ (extension A) :=
  classOf (pair (familyRepresentative A) (representative f) (namedValue A f a))

theorem nameMember_projection (A : Family Γ) (f : Arrow Δ Γ) (a : Member (pullFamily A f)) :
    comp (nameMember A f a) (projection A) = f := classOf_representative f

theorem nameMember_readback (A : Family Γ) (f : Arrow Δ Γ) (a : Member (pullFamily A f)) :
    HEq (readMember A (nameMember A f a)) a := by
  let raw := pair (familyRepresentative A) (representative f) (namedValue A f a)
  have read : (readMember A (nameMember A f a)).val = readWritten A raw := readMember_written A raw rfl
  have value : readWritten A raw = a.val := namedValue_reads A f a
  exact member_heq (congrArg (pullFamily A) (nameMember_projection A f a)) (read.trans value)

theorem readMember_pairing (A : Family Γ) (f : Arrow Δ (extension A)) :
    nameMember A (comp f (projection A)) (readMember A f) = f := by
  let R := familyRepresentative A
  let raw := representative f
  let lower := comp f (projection A)
  let first := representative lower
  let next := thenDo raw (project R)
  have base : CoordinatesEqual first next := class_eq_iff.mp (by
    change classOf (representative lower) = comp (classOf (representative f)) (projection A)
    rw [classOf_representative, classOf_representative])
  have intrinsic : judgmentClass ⟨pullType R first, namedValue A lower (readMember A f)⟩ = judgmentClass ⟨pullType R next, member R raw⟩ :=
    (namedValue_reads A lower (readMember A f)).trans rfl
  have checked := base.pair (judgmentClass_eq_iff.mp intrinsic).2
  exact ((class_eq_iff.mpr checked).trans (congrArg classOf (member_pair R raw))).trans (classOf_representative f)

theorem readMember_pull (A : Family Γ) (f : Arrow Δ (extension A)) (g : Arrow X Δ) :
    HEq (readMember A (comp g f)) (pullMember g (readMember A f)) := by
  let R := familyRepresentative A
  let first := representative f
  let next := representative g
  have name : classOf (thenDo next first) = comp g f := by
    change comp (classOf (representative g)) (classOf (representative f)) = comp g f
    rw [classOf_representative, classOf_representative]
  have family : pullFamily A (comp (comp g f) (projection A)) = pullFamily (pullFamily A (comp f (projection A))) g :=
    ((congrArg (pullFamily A) (category.assoc g f (projection A))).trans (pullFamily_comp A _ _).symm)
  have read : readWritten A (thenDo next first) = pullJudgment (readWritten A first) (classOf next) := by
    have types : pullType R (thenDo (thenDo next first) (project R)) = pullType (pullType R (thenDo first (project R))) next :=
      (congrArg (pullType R) (contexts.assoc next first (project R))).trans (pullType_comp R _ next).symm
    exact congrArg judgmentClass (writtenJudgment_ext types rfl)
  exact member_heq family ((readMember_written A _ name).trans (read.trans
    (congrArg (pullJudgment (readWritten A first)) (classOf_representative g))))

/-- Context extension represents pairing in the category of typed
    substitutions modulo the judgmental equality of their coordinates. -/
noncomputable def comprehension : Comprehension where
  contexts := category
  Ty := Family
  Tm := Member
  pullTy := pullFamily
  pullTm := fun f a => pullMember f a
  pullTy_identity := pullFamily_identity
  pullTy_comp := pullFamily_comp
  extend := extension
  project := projection
  member := readMember
  pair := nameMember
  pair_project := nameMember_projection
  pair_member := nameMember_readback
  member_pair := readMember_pairing
  member_pull := readMember_pull

end SyntacticCwF.HoTTComprehension.Judgmental
