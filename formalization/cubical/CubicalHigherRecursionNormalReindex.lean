import CubicalHigherRecursionCode
import CubicalHigherRecursionReindex

namespace NatCubical.HigherRecursion

open BoundSides (CubeSub)

def Reduct.reindex {term : Term Γ d A} (move : Reduct term) (sub : CubeSub d e) :
    Reduct (term.reindex sub) :=
  ⟨move.val.reindex sub, move.property.reindex sub⟩

private theorem appHead_reindex (function : Term Γ d (.arrow A B)) (argument : Term Γ d A) (sub : CubeSub d e) :
    appHead (function.reindex sub) (argument.reindex sub) =
      (appHead function argument).map (fun move => move.reindex sub) := by
  cases function with
  | var => rfl
  | app => rfl
  | eliminate | first | second => rfl
  | lam body =>
    simp only [appHead, Term.reindex, Option.map_some, Reduct.reindex]
    apply congrArg some
    exact Subtype.ext (beta_reindex body argument sub).symm

private theorem firstHead_reindex (value : Term Γ d (.product A B)) (sub : CubeSub d e) :
    firstHead (value.reindex sub) = (firstHead value).map (fun move => move.reindex sub) := by
  cases value <;> rfl

private theorem secondHead_reindex (value : Term Γ d (.product A B)) (sub : CubeSub d e) :
    secondHead (value.reindex sub) = (secondHead value).map (fun move => move.reindex sub) := by
  cases value <;> rfl

private theorem eliminateHead_reindex (input : Term Γ d .nat) (atZero : Term Γ d A)
    (method : Term Γ d (.arrow .nat (.arrow A A))) (sub : CubeSub d e) :
    eliminateHead (input.reindex sub) (atZero.reindex sub) (method.reindex sub) =
      (eliminateHead input atZero method).map (fun move => move.reindex sub) := by
  cases input <;> rfl

private theorem map_orElse (first : Option α) (rest : Unit → Option α) (map : α → β) :
    (first.orElse rest).map map = (first.map map).orElse (fun _ => (rest ()).map map) := by
  cases first <;> rfl

/-- Signed dimension substitution preserves the actual deterministic
choice of a compatible reduct, not only the existence of some step. -/
theorem Term.nextStep_reindex (term : Term Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).nextStep = term.nextStep.map (fun move => move.reindex sub) := by
  induction term with
  | var | zero => rfl
  | lam body ih =>
    simp only [Term.reindex, Term.nextStep, ih, Option.map_map, Function.comp_def, Reduct.reindex]
  | app function argument functionIH argumentIH =>
    simp only [Term.reindex, Term.nextStep, appHead_reindex, functionIH, argumentIH,
      map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
  | pair left right leftIH rightIH =>
    simp only [Term.reindex, Term.nextStep, leftIH, rightIH, map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
  | first value ih =>
    simp only [Term.reindex, Term.nextStep, firstHead_reindex, ih, map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
  | second value ih =>
    simp only [Term.reindex, Term.nextStep, secondHead_reindex, ih, map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
  | succ predecessor ih =>
    simp only [Term.reindex, Term.nextStep, ih, Option.map_map, Function.comp_def, Reduct.reindex]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [Term.reindex, Term.nextStep, eliminateHead_reindex, inputIH, zeroIH, methodIH,
      map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
  | annotated code checked args _ =>
    simp only [Term.reindex, Term.nextStep, Option.map_some, Reduct.reindex]
    apply congrArg some
    apply Subtype.ext
    change Term.ofAffine (fun i => (args i).reindex sub) (code.reindex sub).affineRead =
      (Term.ofAffine args code.affineRead).reindex sub
    rw [Term.ofAffine_reindex, Glue.Sections.OpenNatElimination.affineRead_reindex]

theorem Irreducible.reindex {term : Term Γ d A} (normal : Irreducible term) (sub : CubeSub d e) :
    Irreducible (term.reindex sub) := by
  rw [← Term.nextStep_none_iff, term.nextStep_reindex, (term.nextStep_none_iff).mpr normal]
  rfl

theorem Steps.reindex {first next : Term Γ d A} (reaches : Steps first next) (sub : CubeSub d e) :
    Steps (first.reindex sub) (next.reindex sub) :=
  reaches.lift (Term.reindex sub) (fun move => .single (move.reindex sub))

theorem Term.normalize_reindex (term : Term Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).normalize.result = term.normalize.result.reindex sub :=
  (term.reindex sub).normalize.unique
    ⟨term.normalize.result.reindex sub, term.normalize.reached.reindex sub, term.normalize.normal.reindex sub⟩

theorem Term.print_reindex (term : Term Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).print = term.print := by
  induction term with
  | var | zero | annotated => rfl
  | lam body ih => simp only [Term.reindex, Term.print, ih]
  | app function argument functionIH argumentIH =>
    simp only [Term.reindex, Term.print, functionIH, argumentIH]
  | pair left right leftIH rightIH => simp only [Term.reindex, Term.print, leftIH, rightIH]
  | first value ih => simp only [Term.reindex, Term.print, ih]
  | second value ih => simp only [Term.reindex, Term.print, ih]
  | succ predecessor ih => simp only [Term.reindex, Term.print, ih]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [Term.reindex, Term.print, inputIH, zeroIH, methodIH]

/-- Finite conversion comparison is constant under every signed
dimension substitution, since the computed codes are annotation-free. -/
theorem checkConversion_reindex (first next : Term Γ d A) (sub : CubeSub d e) :
    checkConversion (first.reindex sub) (next.reindex sub) = checkConversion first next := by
  change decide ((first.reindex sub).normalize.result.print = (next.reindex sub).normalize.result.print) =
    decide (first.normalize.result.print = next.normalize.result.print)
  rw [first.normalize_reindex, next.normalize_reindex, Term.print_reindex, Term.print_reindex]

theorem EtaStep.reindex {first next : Term Γ d A} (move : EtaStep first next) (sub : CubeSub d e) :
    EtaStep (first.reindex sub) (next.reindex sub) := by
  induction move with
  | function term =>
    simp only [Term.reindex, Term.weaken, Term.rename_reindex]
    exact .function (term.reindex sub)
  | product term => exact .product (term.reindex sub)
  | lam _ ih => exact .lam (ih sub)
  | appFun argument _ ih => exact .appFun (argument.reindex sub) (ih sub)
  | appArg function _ ih => exact .appArg (function.reindex sub) (ih sub)
  | pairLeft right _ ih => exact .pairLeft (right.reindex sub) (ih sub)
  | pairRight left _ ih => exact .pairRight (left.reindex sub) (ih sub)
  | firstArg _ ih => exact .firstArg (ih sub)
  | secondArg _ ih => exact .secondArg (ih sub)
  | succ _ ih => exact .succ (ih sub)
  | eliminateInput atZero method _ ih => exact .eliminateInput (atZero.reindex sub) (method.reindex sub) (ih sub)
  | eliminateZero input method _ ih => exact .eliminateZero (input.reindex sub) (method.reindex sub) (ih sub)
  | eliminateMethod input atZero _ ih => exact .eliminateMethod (input.reindex sub) (atZero.reindex sub) (ih sub)
  | annotatedArg code checked args index _ ih =>
    simp only [Term.reindex, updateArg_reindex]
    exact .annotatedArg (code.reindex sub) (code.symbolicCheck_reindex sub checked) _ index (ih sub)

theorem StepWithEta.reindex {first next : Term Γ d A} (move : StepWithEta first next) (sub : CubeSub d e) :
    StepWithEta (first.reindex sub) (next.reindex sub) :=
  move.elim (fun cut => .inl (cut.reindex sub)) (fun eta => .inr (eta.reindex sub))

end NatCubical.HigherRecursion
