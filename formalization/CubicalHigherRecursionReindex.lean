import CubicalHigherRecursionSyntax

namespace NatCubical.HigherRecursion

open BoundSides (CubeSub)
open Glue.Sections.RecursiveAnnotatedNat (Affine)

theorem Term.rename_reindex (term : Term Γ d A) (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (term.rename names).reindex sub = (term.reindex sub).rename names := by
  induction term generalizing Δ e with
  | var name => rfl
  | lam body ih => simp only [Term.rename, Term.reindex, ih]
  | app function argument functionIH argumentIH =>
    simp only [Term.rename, Term.reindex, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.rename, Term.reindex, leftIH, rightIH]
  | first value ih => simp only [Term.rename, Term.reindex, ih]
  | second value ih => simp only [Term.rename, Term.reindex, ih]
  | zero => rfl
  | succ predecessor ih => simp only [Term.rename, Term.reindex, ih]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [Term.rename, Term.reindex, inputIH, zeroIH, methodIH]
  | annotated code checked args ih => simp only [Term.rename, Term.reindex, ih]

private theorem Environment.reindex_lift (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (fun {B} (name : Var (A :: Γ) B) => (env.lift (A := A) name).reindex sub) =
      (Environment.lift (fun {_} name => (env name).reindex sub) : Environment (A :: Γ) (A :: Δ) e) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (env old).rename_reindex Var.there sub

theorem Term.subst_reindex (term : Term Γ d A) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (term.subst env).reindex sub = (term.reindex sub).subst (fun {_} name => (env name).reindex sub) := by
  induction term generalizing Δ e with
  | var name => rfl
  | @lam B _ _ _ body ih =>
    simp only [Term.subst, Term.reindex, ih]
    rw [Environment.reindex_lift (A := B) env sub]
  | app function argument functionIH argumentIH =>
    simp only [Term.subst, Term.reindex, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.subst, Term.reindex, leftIH, rightIH]
  | first value ih => simp only [Term.subst, Term.reindex, ih]
  | second value ih => simp only [Term.subst, Term.reindex, ih]
  | zero => rfl
  | succ predecessor ih => simp only [Term.subst, Term.reindex, ih]
  | eliminate input atZero method inputIH zeroIH methodIH =>
    simp only [Term.subst, Term.reindex, inputIH, zeroIH, methodIH]
  | annotated code checked args ih => simp only [Term.subst, Term.reindex, ih]

theorem beta_reindex (body : Term (A :: Γ) d B) (argument : Term Γ d A) (sub : CubeSub d e) :
    (beta body argument).reindex sub = beta (body.reindex sub) (argument.reindex sub) := by
  simp only [beta, Term.subst_reindex]
  congr 1
  funext type name
  cases name <;> rfl

private theorem Term.addOffset_reindex (term : Term Γ d .nat) (sub : CubeSub d e) (offset : Nat) :
    (term.addOffset offset).reindex sub = (term.reindex sub).addOffset offset := by
  induction offset with
  | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih

theorem Term.ofAffine_reindex (args : Fin arity → Term Γ d .nat) (form : Affine arity) (sub : CubeSub d e) :
    (Term.ofAffine args form).reindex sub = Term.ofAffine (fun i => (args i).reindex sub) form := by
  cases form <;> simp only [Term.ofAffine, Term.addOffset_reindex, Term.reindex]

theorem updateArg_reindex (args : Fin arity → Term Γ d .nat) (index : Fin arity)
    (result : Term Γ d .nat) (sub : CubeSub d e) :
    (fun i => (updateArg args index result i).reindex sub) =
      updateArg (fun i => (args i).reindex sub) index (result.reindex sub) := by
  funext i
  by_cases same : i = index <;> simp [updateArg, same]

/-- Every compatible ordinary reduction transports literally along a
signed De Morgan substitution, including affine expansion and any
reduction in a recorded ordinary argument. -/
theorem Step.reindex {first next : Term Γ d A} (step : Step first next) (sub : CubeSub d e) :
    Step (first.reindex sub) (next.reindex sub) := by
  induction step with
  | beta body argument =>
    rw [beta_reindex]
    exact .beta (body.reindex sub) (argument.reindex sub)
  | firstCut left right => exact .firstCut (left.reindex sub) (right.reindex sub)
  | secondCut left right => exact .secondCut (left.reindex sub) (right.reindex sub)
  | zeroCut atZero method => exact .zeroCut (atZero.reindex sub) (method.reindex sub)
  | successorCut predecessor atZero method =>
    exact .successorCut (predecessor.reindex sub) (atZero.reindex sub) (method.reindex sub)
  | annotation code checked args =>
    simp only [Term.reindex, Term.ofAffine_reindex]
    rw [← Glue.Sections.OpenNatElimination.affineRead_reindex code sub]
    exact .annotation (code.reindex sub) (code.symbolicCheck_reindex sub checked) _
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

end NatCubical.HigherRecursion
