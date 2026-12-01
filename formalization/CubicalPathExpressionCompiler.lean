import CubicalCertifiedPathReadback

namespace NatCubical.Glue.Sections.CertifiedPathReadback

open BoundSides (CubeSub Dimension)
open NormalCodeComparison (Recipe)
open RecipeJudgement (Same)

mutual

/-- Source code with recursively checked path applications. Other
classifiers can supply their finite observations at the leaves. -/
inductive Expression : Nat → Type
  | given : Recipe d → Expression d
  | pair : Expression d → Expression d → Expression d
  | apply : PathExpression d → Dimension d → Expression d

inductive PathExpression : Nat → Type
  | given : CheckedPath d → PathExpression d
  | introduce : Expression (d+1) → Expression d → Expression d → PathExpression d

end

mutual

/-- Principal path substitution computes the output. Endpoint guards
will be available for executing the checked path at later restrictions. -/
def Expression.readback : Expression d → Recipe d
  | .given recipe => recipe
  | .pair left right => .pair left.readback right.readback
  | .apply path position => path.readback.beta position

def PathExpression.readback : PathExpression d → RawPath d
  | .given checked => checked.val
  | .introduce line lower upper =>
    ⟨line.readback, fun endpoint => if endpoint then upper.readback else lower.readback⟩

end

mutual

def Expression.Valid : Expression d → Prop
  | .given _ => True
  | .pair left right => left.Valid ∧ right.Valid
  | .apply path _ => path.Valid

def PathExpression.Valid : PathExpression d → Prop
  | .given _ => True
  | .introduce line lower upper =>
    line.Valid ∧ lower.Valid ∧ upper.Valid ∧ (PathExpression.introduce line lower upper).readback.boundary

end

mutual

def Expression.check : Expression d → Bool
  | .given _ => true
  | .pair left right => left.check && right.check
  | .apply path _ => path.check

def PathExpression.check : PathExpression d → Bool
  | .given _ => true
  | .introduce line lower upper =>
    line.check && (lower.check && (upper.check && (PathExpression.introduce line lower upper).readback.check))

end

mutual

theorem Expression.check_iff : (term : Expression d) → term.check = true ↔ term.Valid
  | .given _ => by simp [Expression.check, Expression.Valid]
  | .pair left right => by
    simp only [Expression.check, Expression.Valid, Bool.and_eq_true,
      Expression.check_iff left, Expression.check_iff right]
  | .apply path _ => PathExpression.check_iff path

theorem PathExpression.check_iff : (path : PathExpression d) → path.check = true ↔ path.Valid
  | .given _ => by simp [PathExpression.check, PathExpression.Valid]
  | .introduce line lower upper => by
    simp only [PathExpression.check, PathExpression.Valid, Bool.and_eq_true,
      Expression.check_iff line, Expression.check_iff lower, Expression.check_iff upper, RawPath.check_iff]

end

theorem PathExpression.valid_boundary : (path : PathExpression d) → path.Valid → path.readback.boundary
  | .given checked, _ => checked.property
  | .introduce _ _ _, valid => valid.2.2.2

def PathExpression.certify (path : PathExpression d) (valid : path.Valid) : CheckedPath d :=
  ⟨path.readback, path.valid_boundary valid⟩

def Expression.compile (term : Expression d) : Option (Recipe d) :=
  if term.check then some term.readback else none

def PathExpression.compile (path : PathExpression d) : Option (CheckedPath d) :=
  if checked : path.check = true then some (path.certify (path.check_iff.mp checked)) else none

theorem Expression.compile_accepted (term : Expression d) :
    term.compile.isSome = true ↔ term.Valid := by
  by_cases checked : term.check = true <;> simp [Expression.compile, checked, ← term.check_iff]

theorem PathExpression.compile_accepted (path : PathExpression d) :
    path.compile.isSome = true ↔ path.Valid := by
  by_cases checked : path.check = true <;> simp [PathExpression.compile, checked, ← path.check_iff]

theorem Expression.compile_result (term : Expression d) (valid : term.Valid) :
    term.compile = some term.readback := by
  simp only [Expression.compile, term.check_iff.mpr valid, ite_true]

theorem Expression.apply_agrees_priority (path : PathExpression d) (valid : path.Valid) (position : Dimension d) :
    Same ((Expression.apply path position).readback) ((path.certify valid).apply position) :=
  fun sub => ((path.certify valid).apply_beta position sub).symm

mutual

def Expression.reindex (sub : CubeSub d e) : Expression d → Expression e
  | .given recipe => .given (recipe.reindex sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .apply path position => .apply (path.reindex sub) (position.subst sub)

def PathExpression.reindex (sub : CubeSub d e) : PathExpression d → PathExpression e
  | .given checked => .given (checked.reindex sub)
  | .introduce line lower upper =>
    .introduce (line.reindex sub.lift) (lower.reindex sub) (upper.reindex sub)

end

/-- Compare both the generic reading and the written ends, keeping
the latter available for certified endpoint execution. -/
structure SamePath (first next : RawPath d) : Prop where
  body : Same first.body next.body
  endpoint : ∀ side, Same (first.endpoint side) (next.endpoint side)

private theorem SamePath.boundary {first next : RawPath d} (same : SamePath first next)
    (valid : next.boundary) : first.boundary := by
  intro side e sub
  rw [Recipe.read_reindex]
  exact (same.body ((CubeSub.close side).thenDo sub)).trans
    ((next.body.read_reindex (CubeSub.close side) sub).symm.trans
      ((valid side sub).trans (same.endpoint side sub).symm))

mutual

theorem Expression.readback_reindex : (term : Expression d) → (sub : CubeSub d e) →
    Same (term.reindex sub).readback (term.readback.reindex sub)
  | .given _, _ => fun _ => rfl
  | .pair left right, sub => by
    intro later
    simp only [Expression.reindex, Expression.readback, Recipe.reindex, Recipe.read, Expression.readback_reindex left sub later,
      Expression.readback_reindex right sub later]
  | .apply path position, sub => by
    intro later
    calc
      _ = ((path.readback.reindex sub).beta (position.subst sub)).read later := by
        simp only [Expression.reindex, Expression.readback, RawPath.beta, Recipe.read_reindex]
        exact (PathExpression.readback_reindex path sub).body _
      _ = _ := path.readback.beta_reindex position sub later

theorem PathExpression.readback_reindex : (path : PathExpression d) → (sub : CubeSub d e) →
    SamePath (path.reindex sub).readback (path.readback.reindex sub)
  | .given _, _ => ⟨fun _ => rfl, by intro side f later; rfl⟩
  | .introduce line lower upper, sub => by
    refine ⟨Expression.readback_reindex line sub.lift, ?_⟩
    intro side
    cases side with
    | false => exact Expression.readback_reindex lower sub
    | true => exact Expression.readback_reindex upper sub

end

mutual

theorem Expression.valid_reindex : (term : Expression d) → (sub : CubeSub d e) →
    term.Valid → (term.reindex sub).Valid
  | .given _, _, _ => True.intro
  | .pair left right, sub, both =>
    ⟨Expression.valid_reindex left sub both.1, Expression.valid_reindex right sub both.2⟩
  | .apply path _, sub, good => PathExpression.valid_reindex path sub good

theorem PathExpression.valid_reindex : (path : PathExpression d) → (sub : CubeSub d e) →
    path.Valid → (path.reindex sub).Valid
  | .given _, _, _ => True.intro
  | .introduce line lower upper, sub, good =>
    ⟨Expression.valid_reindex line sub.lift good.1,
      Expression.valid_reindex lower sub good.2.1, Expression.valid_reindex upper sub good.2.2.1,
      (PathExpression.readback_reindex (.introduce line lower upper) sub).boundary
        (RawPath.boundary_reindex good.2.2.2 sub)⟩

end

theorem Expression.compile_reindex (term : Expression d) (valid : term.Valid) (sub : CubeSub d e) :
    ∃ code, (term.reindex sub).compile = some code ∧ Same code (term.readback.reindex sub) :=
  ⟨(term.reindex sub).readback, (term.reindex sub).compile_result (term.valid_reindex sub valid),
    term.readback_reindex sub⟩

def Expression.compare (first next : Expression d) : Bool :=
  first.check && (next.check && Recipe.checkEquality .top first.readback next.readback)

theorem Expression.compare_iff (first next : Expression d) :
    first.compare next = true ↔ first.Valid ∧ next.Valid ∧ Same first.readback next.readback := by
  simp only [Expression.compare, Bool.and_eq_true, first.check_iff, next.check_iff, Recipe.checkEquality_iff]
  constructor
  · rintro ⟨left, right, readings⟩
    exact ⟨left, right, fun sub => readings sub rfl⟩
  · rintro ⟨left, right, readings⟩
    exact ⟨left, right, fun sub _ => readings sub⟩

namespace Example

private def atom (n : Nat) : Expression d := .given (.fixed (.atom n))

private def nested (wrong : Bool) : Expression 0 :=
  let inner : PathExpression 1 := .introduce (atom 5) (atom (if wrong then 6 else 5)) (atom 5)
  let outer : PathExpression 0 := .introduce (.apply inner (.literal 0 true)) (atom 5) (atom 5)
  .apply outer .top

#guard (nested false).compile.isSome
#guard !(nested true).compile.isSome
#guard (nested false).compare (atom 5)

end Example

end NatCubical.Glue.Sections.CertifiedPathReadback
