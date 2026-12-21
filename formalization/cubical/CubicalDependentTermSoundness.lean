import CubicalDependentSemantics

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment OpenNativeCode ReductionPath SymbolicValuation)

abbrev valueEnv (env : Environment Γ Δ d) (values : SymbolicValuation v d Δ) :
    SymbolicValuation v d Γ :=
  fun {_} name => (env name).evalSymbolic values

theorem indexValue_subst (index : NatIndex Γ d) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) :
    indexValue numbers values (index.subst env) = indexValue numbers (valueEnv env values) index := by
  simp only [indexValue, SimpleFunctions.Term.evalSymbolic_subst]

private theorem finEmpty_heq {T : Type u} {n m : Nat} (zero : n = 0) (lengths : n = m)
    (left : Fin n → T) (right : Fin m → T) : HEq left right := by
  subst m
  subst n
  exact heq_of_eq (funext fun i => Fin.elim0 i)

theorem finConst_heq {T : Type u} {n m : Nat} (lengths : n = m)
    {a b : T} (values : a = b) :
    HEq (fun _ : Fin n => a) (fun _ : Fin m => b) := by
  cases lengths
  cases values
  rfl

theorem finCons_heq {T : Type u} {n m : Nat} (lengths : n = m)
    {a b : T} {left : Fin n → T} {right : Fin m → T}
    (heads : a = b) (tails : HEq left right) :
    HEq (Fin.cases a left : Fin (n+1) → T) (Fin.cases b right : Fin (m+1) → T) := by
  cases lengths
  cases heads
  cases tails
  rfl

theorem finHead_eq {T : Type u} {n m : Nat} (lengths : n = m)
    {left : Fin (n+1) → T} {right : Fin (m+1) → T} (vectors : HEq left right) :
    left 0 = right 0 := by
  cases lengths
  cases vectors
  rfl

theorem finTail_heq {T : Type u} {n m : Nat} (lengths : n = m)
    {left : Fin (n+1) → T} {right : Fin (m+1) → T} (vectors : HEq left right) :
    HEq (fun i : Fin n => left i.succ) (fun i : Fin m => right i.succ) := by
  cases lengths
  cases vectors
  rfl

theorem function_heq {A : Type u} {B C : A → Type w} (families : B = C)
    {f : (a : A) → B a} {g : (a : A) → C a} (atInput : ∀ a, HEq (f a) (g a)) : HEq f g := by
  cases families
  exact heq_of_eq (funext fun a => eq_of_heq (atInput a))

theorem application_heq {A : Type u} {B C : A → Type w} (families : B = C)
    {f : (a : A) → B a} {g : (a : A) → C a} {a b : A} (functions : HEq f g) (inputs : a = b) :
    HEq (f a) (g b) := by
  cases families
  cases functions
  cases inputs
  rfl

theorem evalLift_eq (body : Family (.nat :: Γ) d) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) :
    (fun arg : OpenNativeCode v d => (body.subst env.lift).eval numbers (values.extend (A := .nat) arg)) =
      (fun arg => body.eval numbers (SymbolicValuation.extend (A := .nat) (valueEnv env values) arg)) := by
  funext arg
  rw [Family.eval_subst, SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) values env arg]

/-- Capture-free substitution of dependent terms agrees with semantic
    environment composition under the evaluated family equality. -/
theorem Term.eval_subst (term : Term Γ d family) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) :
    HEq ((term.subst env).eval numbers values)
      (term.eval numbers (fun {_} name => (env name).evalSymbolic values)) := by
  induction term generalizing Δ with
  | base value =>
    exact heq_of_eq (value.evalSymbolic_subst env values)
  | nilOf length atZero =>
    have substitutedZero := (natZero_subst env).symm.trans (congrArg (fun t => t.subst env) atZero)
    have isZero := (congrArg (indexValue numbers values) substitutedZero).symm.trans (indexValue_zero numbers values)
    exact finEmpty_heq isZero (indexValue_subst length env numbers values) _ _
  | replicate length value ih =>
    exact finConst_heq (indexValue_subst length env numbers values) (eq_of_heq (ih env values))
  | cons first rest ihFirst ihRest =>
    rename_i _ _ length
    exact finCons_heq (indexValue_subst length env numbers values)
      (eq_of_heq (ihFirst env values)) (ihRest env values)
  | head value ih =>
    rename_i _ _ length
    exact heq_of_eq (finHead_eq (indexValue_subst length env numbers values) (ih env values))
  | tail value ih =>
    rename_i _ _ length
    exact finTail_heq (indexValue_subst length env numbers values) (ih env values)
  | lam body ih =>
    rename_i _ _ family
    apply function_heq (evalLift_eq family env numbers values)
    intro arg
    have bodyEq := ih env.lift (values.extend (A := .nat) arg)
    unfold valueEnv at bodyEq
    rw [SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) values env arg] at bodyEq
    exact bodyEq
  | appOf function index cut ih =>
    rename_i _ _ body result
    refine (cast_heq _ _).trans ((application_heq (evalLift_eq body env numbers values)
      (ih env values) (index.evalSymbolic_subst env values)).trans (cast_heq _ _).symm)

theorem Term.eval_subst_cast (term : Term Γ d family) (env : Environment Γ Δ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Δ) :
    cast (family.eval_subst env numbers values) ((term.subst env).eval numbers values) =
      term.eval numbers (fun {_} name => (env name).evalSymbolic values) :=
  eq_of_heq ((cast_heq _ _).trans (term.eval_subst env numbers values))

theorem Term.eval_app {body : Family (.nat :: Γ) d} (function : Term Γ d (.piNat body))
    (index : NatIndex Γ d) (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    HEq ((function.app index).eval numbers values)
      (function.eval numbers values (index.evalSymbolic values)) :=
  cast_heq _ _

theorem valueEnv_single (index : NatIndex Γ d) (values : SymbolicValuation v d Γ) :
    (valueEnv (Environment.single index) values : SymbolicValuation v d (.nat :: Γ)) =
      @SymbolicValuation.extend v d Γ .nat values (index.evalSymbolic values) := by
  funext type name
  cases name <;> rfl

/-- Evaluating a dependent application of a source abstraction agrees
    exactly with evaluation of its capture-free head cut. -/
theorem eval_beta (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Γ) :
    ((Term.lam body).app index).eval numbers values = (beta body index).eval numbers values := by
  apply eq_of_heq
  refine ((Term.lam body).eval_app index numbers values).trans ?_
  have bodyEq := body.eval_subst (Environment.single index) numbers values
  change HEq ((body.subst (Environment.single index)).eval numbers values)
    (body.eval numbers (valueEnv (Environment.single index) values)) at bodyEq
  rw [valueEnv_single] at bodyEq
  exact bodyEq.symm

/-- Every constructor contraction preserves its actual family value. -/
theorem Step.eval_eq {left right : Term Γ d family} (step : Step left right) (numbers : Fin v → Nat)
    (values : SymbolicValuation v d Γ) :
    left.eval numbers values = right.eval numbers values := by
  cases step with
  | beta body index => exact eval_beta body index numbers values
  | replicateZero length atZero value =>
    funext i
    have imposs : Fin 0 := Fin.cast
      ((congrArg (indexValue numbers values) atZero).symm.trans (indexValue_zero numbers values)) i
    exact Fin.elim0 imposs
  | replicateSucc length value =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  | headCons first rest => rfl
  | tailCons first rest => rfl

theorem eval_eq_of_steps {left right : Term Γ d family} (path : ReductionPath Step left right)
    (numbers : Fin v → Nat) (values : SymbolicValuation v d Γ) :
    left.eval numbers values = right.eval numbers values := by
  induction path with
  | refl => rfl
  | more step rest ih => exact (step.eval_eq numbers values).trans ih

end NatCubical.DependentVectors
