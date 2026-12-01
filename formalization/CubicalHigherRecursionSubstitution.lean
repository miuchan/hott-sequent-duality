import CubicalHigherRecursionSyntax

namespace NatCubical.HigherRecursion

open Glue.Sections

def Environment.identity : Environment Γ Γ d := fun {_} name => .var name

private theorem Environment.identity_lift :
    (Environment.identity.lift : Environment (A :: Γ) (A :: Γ) d) =
      (Environment.identity : Environment (A :: Γ) (A :: Γ) d) := by
  funext T name
  cases name <;> rfl

theorem Term.subst_identity (term : Term Γ d A) :
    term.subst Environment.identity = term := by
  induction term with
  | var name => rfl
  | lam body ih => simp only [Term.subst, Environment.identity_lift, ih]
  | app function argument functionIH argumentIH => simp only [Term.subst, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.subst, leftIH, rightIH]
  | first value ih => simp only [Term.subst, ih]
  | second value ih => simp only [Term.subst, ih]
  | zero => rfl
  | succ child ih => simp only [Term.subst, ih]
  | eliminate input atZero method a b c => simp only [Term.subst, a, b, c]
  | annotated code typed arguments ih => simp only [Term.subst, ih]

private theorem Renaming.lift_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (fun {T} (name : Var (A :: Γ) T) => next.lift (first.lift name)) =
      (Renaming.lift (fun {_} name => next (first name)) : Renaming (A :: Γ) (A :: Θ)) := by
  funext T name
  cases name <;> rfl

theorem Term.rename_comp (term : Term Γ d A) (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (term.rename first).rename next = term.rename (fun {_} name => next (first name)) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.rename, ih, Renaming.lift_comp]
  | app function argument functionIH argumentIH => simp only [Term.rename, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.rename, leftIH, rightIH]
  | first value ih => simp only [Term.rename, ih]
  | second value ih => simp only [Term.rename, ih]
  | zero => rfl
  | succ child ih => simp only [Term.rename, ih]
  | eliminate input atZero method a b c => simp only [Term.rename, a, b, c]
  | annotated code typed arguments ih => simp only [Term.rename, ih]

private theorem Environment.lift_rename (env : Environment Γ Δ d) (names : Renaming Δ Θ) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).rename names.lift) =
      (Environment.lift (fun {_} name => (env name).rename names) :
        Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there older =>
    change ((env older).rename Var.there).rename names.lift =
      ((env older).rename names).rename Var.there
    rw [Term.rename_comp, Term.rename_comp]
    rfl

theorem Term.rename_subst (term : Term Γ d A) (env : Environment Γ Δ d) (names : Renaming Δ Θ) :
    (term.subst env).rename names = term.subst (fun {_} name => (env name).rename names) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.subst, Term.rename, ih, Environment.lift_rename]
  | app function argument functionIH argumentIH => simp only [Term.subst, Term.rename, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.subst, Term.rename, leftIH, rightIH]
  | first value ih => simp only [Term.subst, Term.rename, ih]
  | second value ih => simp only [Term.subst, Term.rename, ih]
  | zero => rfl
  | succ child ih => simp only [Term.subst, Term.rename, ih]
  | eliminate input atZero method a b c => simp only [Term.subst, Term.rename, a, b, c]
  | annotated code typed arguments ih => simp only [Term.subst, Term.rename, ih]

private theorem Environment.lift_input_rename (names : Renaming Γ Δ) (env : Environment Δ Θ d) :
    (fun {T} (name : Var (A :: Γ) T) => env.lift (names.lift name)) =
      (Environment.lift (fun {_} name => env (names name)) : Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name <;> rfl

theorem Term.subst_rename (term : Term Γ d A) (names : Renaming Γ Δ) (env : Environment Δ Θ d) :
    (term.rename names).subst env = term.subst (fun {_} name => env (names name)) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.rename, Term.subst, ih, Environment.lift_input_rename]
  | app function argument functionIH argumentIH => simp only [Term.rename, Term.subst, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.rename, Term.subst, leftIH, rightIH]
  | first value ih => simp only [Term.rename, Term.subst, ih]
  | second value ih => simp only [Term.rename, Term.subst, ih]
  | zero => rfl
  | succ child ih => simp only [Term.rename, Term.subst, ih]
  | eliminate input atZero method a b c => simp only [Term.rename, Term.subst, a, b, c]
  | annotated code typed arguments ih => simp only [Term.rename, Term.subst, ih]

theorem Term.subst_weaken (term : Term Γ d A) (env : Environment Γ Δ d) :
    (term.weaken (B := B)).subst env.lift = (term.subst env).weaken (B := B) := by
  rw [Term.weaken, Term.subst_rename, Term.weaken, Term.rename_subst]
  rfl

private theorem Environment.lift_comp (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (fun {T} (name : Var (A :: Γ) T) => (first.lift (A := A) name).subst next.lift) =
      (Environment.lift (fun {_} name => (first name).subst next) :
        Environment (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there older => exact (first older).subst_weaken next

theorem Term.subst_comp (term : Term Γ d A) (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (term.subst first).subst next = term.subst (fun {_} name => (first name).subst next) := by
  induction term generalizing Δ Θ with
  | var name => rfl
  | lam body ih => simp only [Term.subst, ih, Environment.lift_comp]
  | app function argument functionIH argumentIH => simp only [Term.subst, functionIH, argumentIH]
  | pair first next leftIH rightIH => simp only [Term.subst, leftIH, rightIH]
  | first value ih => simp only [Term.subst, ih]
  | second value ih => simp only [Term.subst, ih]
  | zero => rfl
  | succ child ih => simp only [Term.subst, ih]
  | eliminate input atZero method a b c => simp only [Term.subst, a, b, c]
  | annotated code typed arguments ih => simp only [Term.subst, ih]

def Environment.extend (env : Environment Γ Δ d) (argument : Term Δ d A) :
    Environment (A :: Γ) Δ d :=
  fun {_} name => match name with
    | .here => argument
    | .there prior => env prior

private theorem Environment.lift_single (env : Environment Γ Δ d) (argument : Term Δ d A) :
    (fun {T} (name : Var (A :: Γ) T) => (env.lift (A := A) name).subst (Environment.single argument)) =
      (env.extend argument : Environment (A :: Γ) Δ d) := by
  funext T name
  cases name with
  | here => rfl
  | there prior =>
    change ((env prior).rename Var.there).subst (Environment.single argument) = env prior
    rw [Term.subst_rename]
    exact (env prior).subst_identity

/-- Closing a lambda body and then performing its head cut is exactly
    simultaneous substitution by the extended environment. -/
theorem beta_subst_lift (body : Term (A :: Γ) d B) (env : Environment Γ Δ d)
    (argument : Term Δ d A) :
    beta (body.subst env.lift) argument = body.subst (env.extend argument) := by
  simp only [beta, Term.subst_comp, Environment.lift_single]

theorem beta_rename (body : Term (A :: Γ) d B) (argument : Term Γ d A) (names : Renaming Γ Δ) :
    (beta body argument).rename names = beta (body.rename names.lift) (argument.rename names) := by
  unfold beta
  rw [Term.rename_subst, Term.subst_rename]
  congr 1
  funext T name
  cases name <;> rfl

theorem beta_subst (body : Term (A :: Γ) d B) (argument : Term Γ d A) (env : Environment Γ Δ d) :
    (beta body argument).subst env = beta (body.subst env.lift) (argument.subst env) := by
  unfold beta
  rw [Term.subst_comp, Term.subst_comp]
  congr 1
  funext T name
  cases name with
  | here => rfl
  | there earlier =>
    change env earlier = ((env earlier).rename Var.there).subst (Environment.single (argument.subst env))
    rw [Term.subst_rename]
    exact (env earlier).subst_identity.symm


private theorem Term.addOffset_rename (term : Term Γ d .nat) (n : Nat) (names : Renaming Γ Δ) :
    (term.addOffset n).rename names = (term.rename names).addOffset n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

theorem Term.ofAffine_rename (args : Fin arity → Term Γ d .nat) (form : RecursiveAnnotatedNat.Affine arity)
    (names : Renaming Γ Δ) :
    (Term.ofAffine args form).rename names = Term.ofAffine (fun i => (args i).rename names) form := by
  cases form <;> simp only [Term.ofAffine, Term.addOffset_rename, Term.rename]

private theorem Term.addOffset_subst (term : Term Γ d .nat) (n : Nat) (env : Environment Γ Δ d) :
    (term.addOffset n).subst env = (term.subst env).addOffset n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

theorem Term.ofAffine_subst (args : Fin arity → Term Γ d .nat) (form : RecursiveAnnotatedNat.Affine arity)
    (env : Environment Γ Δ d) :
    (Term.ofAffine args form).subst env = Term.ofAffine (fun i => (args i).subst env) form := by
  cases form <;> simp only [Term.ofAffine, Term.addOffset_subst, Term.subst]

end NatCubical.HigherRecursion
