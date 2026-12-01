import CubicalFaithfulQuotientKernel
import CubicalClosedSourceCanonical

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open AnnotatedJudgementCheck (RawBox Row)
open ComposedKanInference (Family Unary Binary Term Rows)
open ComposedKanInference.NestedSystems.OpenPrograms (FaithfulCodes)

abbrev family (original : Family) : Family where
  context := language original.context
  type := original.type
  formation := original.formation
  codes := codes original.codes
  kernel := kernel original.kernel

theorem family_faithful (original : Family) (d : Nat) : FaithfulCodes (family original) d :=
  fun same => denote_injective original.codes.language same

def unaryCode {source target : Family} (rule : Unary source target) (code : Code source.codes.language d) :
    Code target.codes.language d :=
  Quotient.lift (fun raw => quote target.codes.language (rule.code raw)) (fun a b same => Quotient.sound (by
    change target.codes.denote (rule.code a) = target.codes.denote (rule.code b)
    rw [rule.sound, rule.sound]
    exact congrArg rule.value.apply same)) code

def unary {source target : Family} (rule : Unary source target) : Unary (family source) (family target) where
  value := rule.value
  code := unaryCode rule
  sound code := Quotient.inductionOn code (fun raw => rule.sound raw)

private theorem checks_agree {left right target : Family} (rule : Binary left right target)
    {a a' : left.Code d} {b b' : right.Code d}
    (sameA : left.codes.denote a = left.codes.denote a')
    (sameB : right.codes.denote b = right.codes.denote b') :
    rule.check a b = rule.check a' b' := by
  apply Bool.eq_iff_iff.mpr
  rw [rule.check_iff, rule.check_iff, sameA, sameB]

private def binaryCheck {left right target : Family} (rule : Binary left right target)
    (first : Code left.codes.language d) (next : Code right.codes.language d) : Bool :=
  Quotient.liftOn₂ first next rule.check (fun _ _ _ _ l r => checks_agree rule l r)

private theorem binaryCheck_iff {left right target : Family} (rule : Binary left right target)
    (first : (family left).Code d) (next : (family right).Code d) :
    binaryCheck rule first next = true ↔ rule.valid ((family left).codes.denote first) ((family right).codes.denote next) :=
  Quotient.inductionOn₂ first next rule.check_iff

private def binaryOutput {left right target : Family} (rule : Binary left right target)
    (first : left.Code d) (next : right.Code d) : Option (Code target.codes.language d) :=
  if checked : rule.check first next = true then
    some (quote target.codes.language (rule.code first next ((rule.check_iff first next).mp checked)))
  else none

private theorem evaluate_agrees {left right target : Family} (rule : Binary left right target)
    {a a' : left.At d} {b b' : right.At d}
    (sameA : a = a') (sameB : b = b') (prior : rule.valid a b) (after : rule.valid a' b') :
    rule.evaluate a b prior = rule.evaluate a' b' after := by
  cases sameA
  cases sameB
  rfl

private theorem binaryOutput_agrees {left right target : Family} (rule : Binary left right target)
    {a a' : left.Code d} {b b' : right.Code d}
    (sameA : left.codes.denote a = left.codes.denote a')
    (sameB : right.codes.denote b = right.codes.denote b') :
    binaryOutput rule a b = binaryOutput rule a' b' := by
  have accepted := checks_agree rule sameA sameB
  by_cases first : rule.check a b = true
  · have next := accepted.symm.trans first
    rw [binaryOutput, binaryOutput, dite_eq_left first, dite_eq_left next]
    apply congrArg some
    apply Quotient.sound
    change target.codes.denote (rule.code a b ((rule.check_iff a b).mp first)) =
      target.codes.denote (rule.code a' b' ((rule.check_iff a' b').mp next))
    rw [rule.sound, rule.sound]
    exact evaluate_agrees rule sameA sameB _ _
  · have next : rule.check a' b' ≠ true := fun checked => first (accepted.trans checked)
    rw [binaryOutput, binaryOutput, dite_eq_right first, dite_eq_right next]

private def binaryLift {left right target : Family} (rule : Binary left right target)
    (first : (family left).Code d) (next : (family right).Code d) : Option ((family target).Code d) :=
  Quotient.liftOn₂ first next (binaryOutput rule)
    (fun _ _ _ _ l r => binaryOutput_agrees rule l r)

private theorem binaryLift_present {left right target : Family} (rule : Binary left right target)
    (first : (family left).Code d) (next : (family right).Code d)
    (valid : rule.valid ((family left).codes.denote first) ((family right).codes.denote next)) :
    (binaryLift rule first next).isSome = true := by
  revert valid
  refine Quotient.inductionOn₂ first next ?_
  intro a b valid
  change (binaryOutput rule a b).isSome = true
  rw [binaryOutput, dite_eq_left ((rule.check_iff a b).mpr valid)]
  rfl

private def binaryCode {left right target : Family} (rule : Binary left right target)
    (first : (family left).Code d) (next : (family right).Code d)
    (valid : rule.valid ((family left).codes.denote first) ((family right).codes.denote next)) :
    (family target).Code d := (binaryLift rule first next).get (binaryLift_present rule first next valid)

private theorem binaryCode_quote {left right target : Family} (rule : Binary left right target)
    (first : left.Code d) (next : right.Code d) (valid : rule.valid (left.codes.denote first) (right.codes.denote next)) :
    binaryCode rule (quote left.codes.language first) (quote right.codes.language next) valid =
      quote target.codes.language (rule.code first next valid) := by
  have found : binaryLift rule (quote left.codes.language first) (quote right.codes.language next) =
      some (quote target.codes.language (rule.code first next valid)) := by
    change binaryOutput rule first next = _
    rw [binaryOutput, dite_eq_left ((rule.check_iff first next).mpr valid)]
  exact Option.some.inj ((Option.some_get (binaryLift_present rule
    (quote left.codes.language first) (quote right.codes.language next) valid)).trans found)

def binary {left right target : Family} (rule : Binary left right target) :
    Binary (family left) (family right) (family target) where
  valid := rule.valid
  check := binaryCheck rule
  check_iff := binaryCheck_iff rule
  evaluate := rule.evaluate
  code := binaryCode rule
  sound first next := Quotient.inductionOn₂ first next (fun a b valid =>
    (congrArg (family target).codes.denote (binaryCode_quote rule a b valid)).trans (rule.sound a b valid))
  valid_restrict := rule.valid_restrict
  natural := rule.natural

mutual

/-- Translate registered source syntax to faithful representatives.
Stored leaves are emitted as code atoms with the same interpreted member. -/
def quoteTerm : {original : Family} → {d : Nat} → Term original d → Term (family original) d
  | _, _, .known field => .given (quote _ field.code)
  | _, _, .given code => .given (quote _ code)
  | _, _, .unary rule child => .unary (unary rule) (quoteTerm child)
  | _, _, .binary rule left right => .binary (binary rule) (quoteTerm left) (quoteTerm right)
  | _, _, .compose base cap rows => .compose (quote _ base) (quoteTerm cap) (quoteTerms rows)

def quoteTerms : {original : Family} → {d : Nat} → Rows original d → Rows (family original) d
  | _, _, .nil => .nil
  | _, _, .cons guard line tail => .cons guard (quoteTerm line) (quoteTerms tail)

end

mutual

theorem quoteTerm_infer : {original : Family} → {d : Nat} → (term : Term original d) →
    (quoteTerm term).inferCode = term.inferCode.map (quote original.codes.language)
  | _, _, .known _ | _, _, .given _ => rfl
  | _, _, .unary rule child => by
    simp only [quoteTerm, Term.inferCode, quoteTerm_infer child, Option.map_map]
    rfl
  | _, _, .binary rule left right => by
    simp only [quoteTerm, Term.inferCode, quoteTerm_infer left, quoteTerm_infer right]
    cases left.inferCode with
    | none => rfl
    | some l =>
      cases right.inferCode with
      | none => rfl
      | some r =>
        by_cases check : rule.check l r = true
        · have moved : (binary rule).check (quote _ l) (quote _ r) = true := check
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, dite_eq_left moved, dite_eq_left check]
          exact congrArg some (binaryCode_quote rule l r ((rule.check_iff l r).mp check))
        · have moved : (binary rule).check (quote _ l) (quote _ r) ≠ true := check
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, dite_eq_right moved,
            dite_eq_right check, Option.map_none]
  | original, _, .compose base cap rows => by
    simp only [quoteTerm, Term.inferCode, quoteTerm_infer cap, quoteTerms_infer rows]
    cases cap.inferCode with
    | none => rfl
    | some capCode =>
      cases rows.inferCode with
      | none => rfl
      | some sideCodes =>
        let raw : RawBox original.codes.language original.context _ := ⟨base, capCode, sideCodes⟩
        have same := check_quote original.codes.projection raw
        by_cases accepted : raw.check original.codes.projection = true
        · have oldValid := (raw.check_iff _).mp accepted
          have moved : (quoteBox raw).check (family original).codes.projection = true := same.trans accepted
          change (if ready : (quoteBox raw).check (family original).codes.projection = true then
              some ((family original).kernel.result (quoteBox raw) (((quoteBox raw).check_iff _).mp ready)) else none) =
            (if ready : raw.check original.codes.projection = true then
              some (original.kernel.result raw ((raw.check_iff _).mp ready)) else none).map _
          rw [dite_eq_left moved, dite_eq_left accepted]
          exact congrArg some (kernel_quote original.kernel raw oldValid)
        · have moved : (quoteBox raw).check (family original).codes.projection ≠ true :=
            fun ready => accepted (same.symm.trans ready)
          change (if ready : (quoteBox raw).check (family original).codes.projection = true then
              some ((family original).kernel.result (quoteBox raw) (((quoteBox raw).check_iff _).mp ready)) else none) =
            (if ready : raw.check original.codes.projection = true then
              some (original.kernel.result raw ((raw.check_iff _).mp ready)) else none).map _
          rw [dite_eq_right moved, dite_eq_right accepted]
          rfl

theorem quoteTerms_infer : {original : Family} → {d : Nat} → (rows : Rows original d) →
    (quoteTerms rows).inferCode = rows.inferCode.map (List.map quoteRow)
  | _, _, .nil => rfl
  | _, _, .cons face line tail => by
    simp only [quoteTerms, Rows.inferCode, quoteTerm_infer line, quoteTerms_infer tail]
    cases line.inferCode <;> cases tail.inferCode <;> rfl

end

end NatCubical.Glue.Sections.FaithfulCodeQuotient
