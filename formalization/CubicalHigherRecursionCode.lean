import CubicalHigherRecursionNormalization
import CubicalHigherRecursionTermination

namespace NatCubical.HigherRecursion

namespace Variable

def find : (Γ : List Ty) → (A : Ty) → Nat → Option (Var Γ A)
  | [], _, _ => none
  | B :: _, A, 0 => if same : B = A then some (same ▸ Var.here) else none
  | _ :: rest, A, n+1 => (find rest A n).map Var.there

theorem find_depth (name : Var Γ A) : find Γ A name.position = some name := by
  induction name with
  | here => simp [find, Var.position]
  | there prior ih => simp [find, Var.position, ih]

end Variable

/-- The annotation token has no reading back: no irreducible term may
contain such a token. An application records its actual argument type. -/
inductive Code where
  | variable (depth : Nat)
  | lambda (body : Code)
  | application (domain : Ty) (function argument : Code)
  | pair (left right : Code)
  | first (rightType : Ty) (value : Code)
  | second (leftType : Ty) (value : Code)
  | zero
  | successor (predecessor : Code)
  | recursion (input atZero method : Code)
  | annotation
deriving DecidableEq

def Term.print : Term Γ d A → Code
  | .var name => .variable name.position
  | .lam body => .lambda body.print
  | @Term.app _ _ domain _ function argument => .application domain function.print argument.print
  | .pair left right => .pair left.print right.print
  | @Term.first _ _ _ right value => .first right value.print
  | @Term.second _ _ left _ value => .second left value.print
  | .zero => .zero
  | .succ child => .successor child.print
  | .eliminate input atZero method => .recursion input.print atZero.print method.print
  | .annotated _ _ _ => .annotation

def Code.read (d : Nat) : (code : Code) → (Γ : List Ty) → (A : Ty) → Option (Term Γ d A)
  | .variable depth, Γ, A => (Variable.find Γ A depth).map Term.var
  | .lambda body, Γ, .arrow B C => (read d body (B :: Γ) C).map Term.lam
  | .application domain function argument, Γ, A => do
    let function ← read d function Γ (.arrow domain A)
    let argument ← read d argument Γ domain
    return .app function argument
  | .pair left right, Γ, .product A B => do
    let left ← read d left Γ A
    let right ← read d right Γ B
    return .pair left right
  | .first right value, Γ, A => (read d value Γ (.product A right)).map Term.first
  | .second left value, Γ, B => (read d value Γ (.product left B)).map Term.second
  | .zero, _, .nat => some .zero
  | .successor predecessor, Γ, .nat => (read d predecessor Γ .nat).map Term.succ
  | .recursion input atZero method, Γ, A => do
    let input ← read d input Γ .nat
    let atZero ← read d atZero Γ A
    let method ← read d method Γ (.arrow .nat (.arrow A A))
    return .eliminate input atZero method
  | _, _, _ => none

/-- Every irreducible term is recovered by reading its finite code at
the original boundary; in particular no proof data enter comparison. -/
theorem Term.read_print (term : Term Γ d A) (normal : Irreducible term) :
    term.print.read d Γ A = some term := by
  induction term with
  | var name => simp [Term.print, Code.read, Variable.find_depth]
  | lam body ih =>
    have child := ih (fun reduct step => normal _ (.lam step))
    simp [Term.print, Code.read, child]
  | app function argument f a =>
    have fCode := f (fun reduct step => normal _ (.appFun argument step))
    have aCode := a (fun reduct step => normal _ (.appArg function step))
    simp [Term.print, Code.read, fCode, aCode]
  | pair left right l r =>
    have leftCode := l (fun reduct step => normal _ (.pairLeft right step))
    have rightCode := r (fun reduct step => normal _ (.pairRight left step))
    simp [Term.print, Code.read, leftCode, rightCode]
  | first value ih =>
    have code := ih (fun reduct step => normal _ (.firstArg step))
    simp [Term.print, Code.read, code]
  | second value ih =>
    have code := ih (fun reduct step => normal _ (.secondArg step))
    simp [Term.print, Code.read, code]
  | zero => rfl
  | succ predecessor ih =>
    have child := ih (fun reduct step => normal _ (.succ step))
    simp [Term.print, Code.read, child]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    have inputCode := inputIH (fun reduct step => normal _ (.eliminateInput atZero method step))
    have zeroCode := zeroIH (fun reduct step => normal _ (.eliminateZero input method step))
    have methodCode := methodIH (fun reduct step => normal _ (.eliminateMethod input atZero step))
    simp [Term.print, Code.read, inputCode, zeroCode, methodCode]
  | annotated code checked arguments _ => exact (normal _ (.annotation code checked arguments)).elim

theorem Term.print_eq_iff {first next : Term Γ d A} (noFirst : Irreducible first) (noNext : Irreducible next) :
    first.print = next.print ↔ first = next := by
  constructor
  · intro same
    apply Option.some.inj
    rw [← first.read_print noFirst, ← next.read_print noNext, same]
  · exact congrArg Term.print

def checkJoinableWith (first next : Term Γ d A)
    (terminates : WellFounded (fun reduct term : Term Γ d A => Step term reduct)) : Bool :=
  decide ((first.normalizeWith terminates).result.print = (next.normalizeWith terminates).result.print)

theorem checkJoinableWith_iff (first next : Term Γ d A)
    (terminates : WellFounded (fun reduct term : Term Γ d A => Step term reduct)) :
    checkJoinableWith first next terminates = true ↔ ∃ join, Steps first join ∧ Steps next join := by
  rw [checkJoinableWith, decide_eq_true_eq,
    Term.print_eq_iff (first.normalizeWith terminates).normal (next.normalizeWith terminates).normal]
  exact (joinable_iff_normalization first next terminates).symm

theorem Steps.subst {first next : Term Γ d A} (route : Steps first next) (env : Environment Γ Δ d) :
    Steps (first.subst env) (next.subst env) :=
  route.lift (Term.subst env) (fun move => (move.parallel.subst env env (fun name => .refl (env name))).steps)

abbrev Joinable (first next : Term Γ d A) : Prop :=
  ∃ join, Steps first join ∧ Steps next join

/-- Equations generated by the compatible computational rules and
closed under simultaneous ordinary substitution. -/
inductive Conversion : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | refl (term : Term Γ d A) : Conversion term term
  | symm : Conversion first next → Conversion next first
  | trans : Conversion first middle → Conversion middle next → Conversion first next
  | step : Step first next → Conversion first next
  | subst (env : Environment Γ Δ d) : Conversion (first : Term Γ d A) next →
      Conversion (first.subst env) (next.subst env)

theorem Steps.conversion {first next : Term Γ d A} (steps : Steps first next) : Conversion first next := by
  induction steps with
  | refl => exact .refl _
  | more move _ ih => exact .trans (.step move) ih

theorem Conversion.joinable {first next : Term Γ d A} (conversion : Conversion first next) : Joinable first next := by
  induction conversion with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨join, left, right⟩ := ih
    exact ⟨join, right, left⟩
  | trans _ _ leftIH rightIH =>
    obtain ⟨fromLeft, left, throughMiddle⟩ := leftIH
    obtain ⟨toRight, fromMiddle, right⟩ := rightIH
    obtain ⟨join, leftTail, rightTail⟩ := throughMiddle.confluent fromMiddle
    exact ⟨join, left.trans leftTail, right.trans rightTail⟩
  | step edge => exact ⟨_, .single edge, .refl _⟩
  | subst env _ ih =>
    obtain ⟨join, left, right⟩ := ih
    exact ⟨join.subst env, left.subst env, right.subst env⟩

theorem joinable_iff_conversion (first next : Term Γ d A) : Joinable first next ↔ Conversion first next :=
  ⟨fun ⟨_, left, right⟩ => left.conversion.trans right.conversion.symm, Conversion.joinable⟩

def Term.normalize (term : Term Γ d A) : Normalization term :=
  term.normalizeWith (step_wellFounded Γ d A)

def checkConversion (first next : Term Γ d A) : Bool :=
  checkJoinableWith first next (step_wellFounded Γ d A)

theorem checkConversion_iff (first next : Term Γ d A) :
    checkConversion first next = true ↔ Conversion first next :=
  (checkJoinableWith_iff _ _ _).trans (joinable_iff_conversion _ _)

namespace Examples

open Glue.Sections

private def numeral (n : Nat) : Term Γ d .nat := (Term.zero : Term Γ d .nat).addOffset n

private def method : Term [] 1 (.arrow .nat (.arrow (.arrow .nat .nat) (.arrow .nat .nat))) :=
  .lam (.lam (.lam (.succ (.app (.var (.there .here)) (.var .here)))))

private def resultingFunction : Term [] 1 (.arrow .nat .nat) :=
  .eliminate (numeral 2) (.lam (.var .here)) method

private def sourceCode : RecursiveAnnotatedNat.Term 1 1 :=
  .comp (.var 0) (.cons (.literal 0 true) (.var 0) .nil)

private def withBox : Term [] 1 .nat :=
  .annotated sourceCode rfl (fun _ => .app resultingFunction (numeral 1))

#guard checkConversion withBox (numeral 3)
#guard !checkConversion withBox (numeral 2)
#guard checkConversion resultingFunction (.lam (.succ (.succ (.var .here))))

private abbrev PairNat : Ty := .product .nat .nat

private def pairMethod : Term [] 1 (.arrow .nat (.arrow PairNat PairNat)) :=
  .lam (.lam (.pair (.succ (.first (.var .here))) (.second (.var .here))))

private def makePair : Term [] 1 PairNat :=
  .eliminate (numeral 2) (.pair (numeral 0) (numeral 1)) pairMethod

#guard checkConversion makePair (.pair (numeral 2) (numeral 1))
#guard checkConversion (.first makePair) (numeral 2)
#guard !checkConversion (.second makePair) (numeral 2)

end Examples
end NatCubical.HigherRecursion
