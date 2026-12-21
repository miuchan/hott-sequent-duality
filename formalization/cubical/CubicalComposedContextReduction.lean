import CubicalComposedFaceReduction

namespace NatCubical.Glue.Sections.ComposedKanInference

open AnnotatedJudgementCheck (RawBox)
open BoundSides (CubeSub Dimension)
open RecursiveKanJudgements (rowObservations)

variable {family first second result : Family}

/-- A replacement keeps every successful inference in the actual
formed family and returns the same member of its total space. -/
def Term.Replacement (source target : Term family d) : Prop :=
  ∀ {field}, source.infer = some field →
    ∃ newField, target.infer = some newField ∧
      family.codes.denote newField.code = family.codes.denote field.code

/-- Whole-side replacements keep guards and interpreted lines in order. -/
def Rows.Replacement (source target : Rows family d) : Prop :=
  ∀ {fields}, source.infer = some fields →
    ∃ newFields, target.infer = some newFields ∧
      rowObservations family.codes newFields.rows = rowObservations family.codes fields.rows

theorem Term.Replacement.refl (term : Term family d) : term.Replacement term :=
  fun read => ⟨_, read, rfl⟩

theorem Rows.Replacement.refl (rows : Rows family d) : rows.Replacement rows :=
  fun read => ⟨_, read, rfl⟩

theorem Term.Replacement.unary (rule : Unary first result) {source target : Term first d}
    (step : source.Replacement target) : (Term.unary rule source).Replacement (.unary rule target) := by
  intro field found
  cases ready : source.infer with
  | none => simp [Term.infer, ready] at found
  | some input =>
    have chosen : rule.finish input = field := by simpa [Term.infer, ready] using found
    subst field
    obtain ⟨newInput, read, same⟩ := step ready
    refine ⟨rule.finish newInput, by simp [Term.infer, read], ?_⟩
    change result.codes.denote (rule.code newInput.code) = result.codes.denote (rule.code input.code)
    rw [rule.sound, rule.sound, same]

private theorem Binary.sameEvaluation (rule : Binary first second result)
    {a a' : first.At d} {b b' : second.At d} (sameA : a' = a) (sameB : b' = b)
    (oldValid : rule.valid a b) (newValid : rule.valid a' b') :
    rule.evaluate a' b' newValid = rule.evaluate a b oldValid := by
  subst a'
  subst b'
  rfl

theorem Term.Replacement.binary (rule : Binary first second result)
    {source newSource : Term first d} {input newInput : Term second d}
    (leftStep : source.Replacement newSource) (rightStep : input.Replacement newInput) :
    (Term.binary rule source input).Replacement (.binary rule newSource newInput) := by
  intro field found
  cases firstReady : source.infer with
  | none => simp [Term.infer, firstReady] at found
  | some a =>
    cases secondReady : input.infer with
    | none => simp [Term.infer, firstReady, secondReady] at found
    | some b =>
      by_cases checked : rule.check a.code b.code = true
      · let oldValid := (rule.check_iff a.code b.code).mp checked
        have chosen : rule.finish a b oldValid = field := by
          simpa [Term.infer, firstReady, secondReady, checked, oldValid] using found
        subst field
        obtain ⟨newA, aReady, sameA⟩ := leftStep firstReady
        obtain ⟨newB, bReady, sameB⟩ := rightStep secondReady
        have newValid : rule.valid (first.codes.denote newA.code) (second.codes.denote newB.code) := by
          rw [sameA, sameB]
          exact oldValid
        have accepted := (rule.check_iff newA.code newB.code).mpr newValid
        refine ⟨rule.finish newA newB newValid, by simp [Term.infer, aReady, bReady, accepted], ?_⟩
        change result.codes.denote (rule.code newA.code newB.code newValid) =
          result.codes.denote (rule.code a.code b.code oldValid)
        rw [rule.sound, rule.sound]
        exact rule.sameEvaluation sameA sameB oldValid newValid
      · simp [Term.infer, firstReady, secondReady, checked] at found

theorem Term.Replacement.compose (base : family.context.Code (d+1))
    {cap newCap : Term family d} {rows newRows : Rows family d}
    (capStep : cap.Replacement newCap) (rowStep : rows.Replacement newRows) :
    (Term.compose base cap rows).Replacement (.compose base newCap newRows) := by
  intro field found
  cases capReady : cap.infer with
  | none => simp [Term.infer, capReady] at found
  | some c =>
    cases rowsReady : rows.infer with
    | none => simp [Term.infer, capReady, rowsReady] at found
    | some r =>
      let raw : RawBox family.codes.language family.context d := ⟨base, c.code, r.rows⟩
      by_cases checked : raw.check family.codes.projection = true
      · let oldValid := (raw.check_iff family.codes.projection).mp checked
        have chosen : family.kernel.finish base c r oldValid = field := by
          simpa [Term.infer, capReady, rowsReady, raw, checked] using found
        subst field
        obtain ⟨newC, cReady, sameC⟩ := capStep capReady
        obtain ⟨newR, rReady, sameR⟩ := rowStep rowsReady
        obtain ⟨newValid, same⟩ := family.kernel.finish_congr oldValid rfl sameC sameR
        have accepted := (RawBox.check_iff family.codes.projection _).mpr newValid
        exact ⟨_, by simp [Term.infer, cReady, rReady, accepted], same⟩
      · simp [Term.infer, capReady, rowsReady, raw, checked] at found

theorem Rows.Replacement.cons (face : Dimension d)
    {line newLine : Term family (d+1)} {tail newTail : Rows family d}
    (lineStep : line.Replacement newLine) (tailStep : tail.Replacement newTail) :
    (Rows.cons face line tail).Replacement (.cons face newLine newTail) := by
  intro fields found
  cases lineReady : line.infer with
  | none => simp [Rows.infer, lineReady] at found
  | some l =>
    cases tailReady : tail.infer with
    | none => simp [Rows.infer, lineReady, tailReady] at found
    | some r =>
      have chosen : r.cons face l = fields := by simpa [Rows.infer, lineReady, tailReady] using found
      subst fields
      obtain ⟨newL, lReady, sameL⟩ := lineStep lineReady
      obtain ⟨newR, rReady, sameR⟩ := tailStep tailReady
      refine ⟨newR.cons face newL, by simp [Rows.infer, lReady, rReady], ?_⟩
      change (face, family.codes.denote newL.code) :: rowObservations family.codes newR.rows =
        (face, family.codes.denote l.code) :: rowObservations family.codes r.rows
      rw [sameL, sameR]

theorem Term.Replacement.of_face {term : Term family d} {reduced : Term family e}
    (sub : CubeSub d e) (step : term.reduceOnFace sub = some reduced) :
    (term.reindex sub).Replacement reduced := by
  intro field accepted
  obtain ⟨pulled, reduct, pulledReady, reductReady, same⟩ := term.reduceOnFace_sound sub step
  have equal := Option.some.inj (pulledReady.symm.trans accepted)
  subst field
  exact ⟨reduct, reductReady, same⟩

mutual

/-- One-hole contexts can change the surrounding dimension and family. -/
inductive Term.Context (hole : Family) (d : Nat) : Family → Nat → Type 1
  | here : Term.Context hole d hole d
  | unary {first result : Family} {e : Nat} (rule : Unary first result) :
    Term.Context hole d first e → Term.Context hole d result e
  | binaryLeft {first second result : Family} {e : Nat} (rule : Binary first second result) :
    Term.Context hole d first e → Term second e → Term.Context hole d result e
  | binaryRight {first second result : Family} {e : Nat} (rule : Binary first second result) :
    Term first e → Term.Context hole d second e → Term.Context hole d result e
  | cap {result : Family} {e : Nat} (base : result.context.Code (e+1)) :
    Term.Context hole d result e → Rows result e → Term.Context hole d result e
  | sides {result : Family} {e : Nat} (base : result.context.Code (e+1)) :
    Term result e → Rows.Context hole d result e → Term.Context hole d result e

inductive Rows.Context (hole : Family) (d : Nat) : Family → Nat → Type 1
  | line {family : Family} {e : Nat} (face : Dimension e) :
    Term.Context hole d family (e+1) → Rows family e → Rows.Context hole d family e
  | tail {family : Family} {e : Nat} (face : Dimension e) :
    Term family (e+1) → Rows.Context hole d family e → Rows.Context hole d family e

end

mutual

def Term.Context.plug : {family : Family} → {e : Nat} →
    Term.Context hole d family e → Term hole d → Term family e
  | _, _, .here, term => term
  | _, _, .unary rule inside, term => .unary rule (inside.plug term)
  | _, _, .binaryLeft rule inside right, term => .binary rule (inside.plug term) right
  | _, _, .binaryRight rule left inside, term => .binary rule left (inside.plug term)
  | _, _, .cap base inside sides, term => .compose base (inside.plug term) sides
  | _, _, .sides base cap inside, term => .compose base cap (inside.plug term)

def Rows.Context.plug : {family : Family} → {e : Nat} →
    Rows.Context hole d family e → Term hole d → Rows family e
  | _, _, .line face inside tail, term => .cons face (inside.plug term) tail
  | _, _, .tail face line inside, term => .cons face line (inside.plug term)

end

mutual

theorem Term.Context.plug_replacement {source target : Term hole d} (step : source.Replacement target) :
    {family : Family} → {e : Nat} → (context : Term.Context hole d family e) →
    (context.plug source).Replacement (context.plug target)
  | _, _, .here => step
  | _, _, .unary rule inside => Term.Replacement.unary rule (inside.plug_replacement step)
  | _, _, .binaryLeft rule inside right =>
    Term.Replacement.binary rule (inside.plug_replacement step) (Term.Replacement.refl right)
  | _, _, .binaryRight rule left inside =>
    Term.Replacement.binary rule (Term.Replacement.refl left) (inside.plug_replacement step)
  | _, _, .cap base inside sides =>
    Term.Replacement.compose base (inside.plug_replacement step) (Rows.Replacement.refl sides)
  | _, _, .sides base cap inside =>
    Term.Replacement.compose base (Term.Replacement.refl cap) (inside.plug_replacement step)

theorem Rows.Context.plug_replacement {source target : Term hole d} (step : source.Replacement target) :
    {family : Family} → {e : Nat} → (context : Rows.Context hole d family e) →
    (context.plug source).Replacement (context.plug target)
  | _, _, .line face inside tail =>
    Rows.Replacement.cons face (inside.plug_replacement step) (Rows.Replacement.refl tail)
  | _, _, .tail face line inside =>
    Rows.Replacement.cons face (Term.Replacement.refl line) (inside.plug_replacement step)

end

/-- The face β-rule is admissible under every checked source context. -/
theorem Term.Context.plug_face {term : Term hole d} {reduced : Term hole e}
    (context : Term.Context hole e family f) (sub : CubeSub d e)
    (step : term.reduceOnFace sub = some reduced) :
    (context.plug (term.reindex sub)).Replacement (context.plug reduced) :=
  context.plug_replacement (Term.Replacement.of_face sub step)

end NatCubical.Glue.Sections.ComposedKanInference
