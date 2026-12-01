import CubicalParallelBeta

namespace NatCubical.DependentVectors

open SimpleFunctions (Ty Var Environment)
open BoundSides (CubeSub)

abbrev NatIndex (Γ : List Ty) (d : Nat) := SimpleFunctions.Term Γ d .nat

def natZero : NatIndex Γ d := .natOp (.zero : BoundSides.Expr 0 d) .zero Fin.elim0

theorem natZero_subst (env : Environment Γ Δ d) : (natZero (Γ := Γ)).subst env = natZero := by
  unfold natZero
  simp only [SimpleFunctions.Term.subst]
  apply congrArg (SimpleFunctions.Term.natOp _ _)
  funext index
  exact Fin.elim0 index

theorem natZero_reindex (sub : CubeSub d e) : (natZero (Γ := Γ)).reindex sub = natZero := by
  unfold natZero
  simp only [SimpleFunctions.Term.reindex]
  apply congrArg (SimpleFunctions.Term.natOp _ _)
  funext index
  exact Fin.elim0 index

def natSucc (index : NatIndex Γ d) : NatIndex Γ d :=
  .natOp (.succ (.var (0 : Fin 1))) (.succ (.var 0)) (fun _ => index)

/-- Families over a simple term context. A product adds an ordinary Nat
    variable which may occur in the length of its result vector. -/
inductive Family : List Ty → Nat → Type
  | base (type : Ty) : Family Γ d
  | vec (index : NatIndex Γ d) : Family Γ d
  | piNat (body : Family (.nat :: Γ) d) : Family Γ d

def Family.subst (env : Environment Γ Δ d) : Family Γ d → Family Δ d
  | .base type => .base type
  | .vec index => .vec (index.subst env)
  | .piNat body => .piNat (body.subst (env.lift (A := .nat)))

def Family.reindex (sub : CubeSub d e) : Family Γ d → Family Γ e
  | .base type => .base type
  | .vec index => .vec (index.reindex sub)
  | .piNat body => .piNat (body.reindex sub)

private theorem nativeArguments_congr {left right : BoundSides.Expr n d} (codes : left = right)
    {leftTyped : BoundSides.Typed left} {rightTyped : BoundSides.Typed right}
    {first next : Fin n → SimpleFunctions.Term Γ d .nat} (arguments : first = next) :
    SimpleFunctions.Term.natOp left leftTyped first = SimpleFunctions.Term.natOp right rightTyped next := by
  cases codes
  cases arguments
  rfl

theorem simpleTermReindexPair (term : SimpleFunctions.Term Γ d type)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (codes : ∀ {n}, ∀ code : BoundSides.Expr n d,
      BoundSides.substituteCube next (BoundSides.substituteCube first code) =
        BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code)) :
    (term.reindex first).reindex next = (term.reindex otherFirst).reindex otherNext := by
  induction term with
  | var name => rfl
  | lam body ih => simp only [SimpleFunctions.Term.reindex, ih first otherFirst codes]
  | app function argument ihFunction ihArgument =>
    simp only [SimpleFunctions.Term.reindex, ihFunction first otherFirst codes, ihArgument first otherFirst codes]
  | natOp code typed args ih =>
    simp only [SimpleFunctions.Term.reindex]
    apply nativeArguments_congr (codes code)
    funext i
    exact ih i first otherFirst codes

theorem Family.reindex_pair (family : Family Γ d)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (codes : ∀ {n}, ∀ code : BoundSides.Expr n d,
      BoundSides.substituteCube next (BoundSides.substituteCube first code) =
        BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code)) :
    (family.reindex first).reindex next = (family.reindex otherFirst).reindex otherNext := by
  induction family with
  | base type => rfl
  | vec index => exact congrArg Family.vec (simpleTermReindexPair index first next otherFirst otherNext codes)
  | piNat body ih => exact congrArg Family.piNat (ih first otherFirst codes)

def Family.instantiate (body : Family (.nat :: Γ) d) (index : NatIndex Γ d) : Family Γ d :=
  body.subst (Environment.single index)

def reindexEnv (sub : CubeSub d e) (env : Environment Γ Δ d) : Environment Γ Δ e :=
  fun {_} name => (env name).reindex sub

theorem reindexEnv_lift (sub : CubeSub d e) (env : Environment Γ Δ d) :
    (reindexEnv sub (env.lift (A := .nat)) : Environment (.nat :: Γ) (.nat :: Δ) e) =
      @Environment.lift Γ Δ e .nat (reindexEnv sub env) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (env old).reindex_rename Var.there sub

theorem reindexEnv_single (sub : CubeSub d e) (index : NatIndex Γ d) :
    (reindexEnv sub (Environment.single index) : Environment (.nat :: Γ) Γ e) =
      @Environment.single Γ e .nat (index.reindex sub) := by
  funext type name
  cases name <;> rfl

theorem Family.reindex_subst (family : Family Γ d) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (family.subst env).reindex sub = (family.reindex sub).subst (reindexEnv sub env) := by
  induction family generalizing Δ with
  | base type => rfl
  | vec index => exact congrArg Family.vec (index.reindex_subst env sub)
  | piNat body ih =>
    simp only [Family.subst, Family.reindex, ih, reindexEnv_lift]

private theorem lift_comp (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (fun {type} (name : Var (.nat :: Γ) type) => (first.lift name).subst next.lift) =
      (Environment.lift (fun {_} name => (first name).subst next) :
        Environment (.nat :: Γ) (.nat :: Θ) d) := by
  funext type name
  cases name with
  | here => rfl
  | there old => exact (first old).subst_weaken next

theorem Family.subst_comp (family : Family Γ d) (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (family.subst first).subst next = family.subst (fun {_} name => (first name).subst next) := by
  induction family generalizing Δ Θ with
  | base type => rfl
  | vec index => exact congrArg Family.vec (index.subst_comp first next)
  | piNat body ih =>
    simp only [Family.subst, ih, lift_comp]

private theorem instantiateEnv_comp (index : NatIndex Γ d) (env : Environment Γ Δ d) :
    (fun {type} (name : Var (.nat :: Γ) type) => ((Environment.single index) name).subst env) =
      (fun {type} (name : Var (.nat :: Γ) type) =>
        (env.lift name).subst (Environment.single (index.subst env))) := by
  funext type name
  cases name with
  | here => rfl
  | there old =>
    change env old = ((env old).rename Var.there).subst (Environment.single (index.subst env))
    rw [SimpleFunctions.Term.subst_rename]
    exact (env old).subst_identity.symm

theorem Family.instantiate_subst (body : Family (.nat :: Γ) d) (index : NatIndex Γ d)
    (env : Environment Γ Δ d) :
    (body.instantiate index).subst env = (body.subst env.lift).instantiate (index.subst env) := by
  simp only [Family.instantiate, Family.subst_comp, instantiateEnv_comp]

theorem Family.instantiate_reindex (body : Family (.nat :: Γ) d) (index : NatIndex Γ d) (sub : CubeSub d e) :
    (body.instantiate index).reindex sub = (body.reindex sub).instantiate (index.reindex sub) := by
  simp only [Family.instantiate, Family.reindex_subst, reindexEnv_single]

/-- Intrinsically typed vectors and dependent products with Nat domain.
    Applications retain the result family and its exact cut equation. -/
inductive Term : (Γ : List Ty) → (d : Nat) → Family Γ d → Type
  | base (value : SimpleFunctions.Term Γ d type) : Term Γ d (.base type)
  | nilOf (length : NatIndex Γ d) (atZero : natZero = length) : Term Γ d (.vec length)
  | replicate (length : NatIndex Γ d) (value : Term Γ d (.base .nat)) : Term Γ d (.vec length)
  | cons {length : NatIndex Γ d} (head : Term Γ d (.base .nat)) (tail : Term Γ d (.vec length)) :
      Term Γ d (.vec (natSucc length))
  | head {length : NatIndex Γ d} (value : Term Γ d (.vec (natSucc length))) : Term Γ d (.base .nat)
  | tail {length : NatIndex Γ d} (value : Term Γ d (.vec (natSucc length))) : Term Γ d (.vec length)
  | lam {body : Family (.nat :: Γ) d} (value : Term (.nat :: Γ) d body) : Term Γ d (.piNat body)
  | appOf {body : Family (.nat :: Γ) d} {result : Family Γ d}
      (function : Term Γ d (.piNat body)) (index : NatIndex Γ d)
      (cut : body.instantiate index = result) : Term Γ d result

def Term.nil : Term Γ d (.vec natZero) := .nilOf natZero rfl

def Term.app {body : Family (.nat :: Γ) d} (function : Term Γ d (.piNat body)) (index : NatIndex Γ d) :
    Term Γ d (body.instantiate index) :=
  .appOf function index rfl

def Term.subst (env : Environment Γ Δ d) : Term Γ d family → Term Δ d (family.subst env)
  | .base value => .base (value.subst env)
  | .nilOf length atZero =>
    .nilOf (length.subst env) ((natZero_subst env).symm.trans (congrArg (fun t => t.subst env) atZero))
  | .replicate length value => .replicate (length.subst env) (value.subst env)
  | .cons first rest => .cons (first.subst env) (rest.subst env)
  | .head value => .head (value.subst env)
  | .tail value => .tail (value.subst env)
  | .lam value => .lam (value.subst env.lift)
  | .appOf (body := body) function index cut =>
    .appOf (function.subst env) (index.subst env)
      ((body.instantiate_subst index env).symm.trans (congrArg (Family.subst env) cut))

def Term.reindex (sub : CubeSub d e) : Term Γ d family → Term Γ e (family.reindex sub)
  | .base value => .base (value.reindex sub)
  | .nilOf length atZero =>
    .nilOf (length.reindex sub) ((natZero_reindex sub).symm.trans (congrArg (fun t => t.reindex sub) atZero))
  | .replicate length value => .replicate (length.reindex sub) (value.reindex sub)
  | .cons first rest => .cons (first.reindex sub) (rest.reindex sub)
  | .head value => .head (value.reindex sub)
  | .tail value => .tail (value.reindex sub)
  | .lam value => .lam (value.reindex sub)
  | .appOf (body := body) function index cut =>
    .appOf (function.reindex sub) (index.reindex sub)
      ((body.instantiate_reindex index sub).symm.trans (congrArg (Family.reindex sub) cut))

private theorem replicate_heq {n m : NatIndex Γ d} (indices : n = m)
    {a b : Term Γ d (.base .nat)} (values : a = b) :
    HEq (Term.replicate n a) (Term.replicate m b) := by
  cases indices
  cases values
  rfl

private theorem cons_heq {n m : NatIndex Γ d} (indices : n = m)
    {a a' : Term Γ d (.base .nat)} {b : Term Γ d (.vec n)} {b' : Term Γ d (.vec m)}
    (heads : a = a') (tails : HEq b b') : HEq (Term.cons a b) (Term.cons a' b') := by
  cases indices
  cases heads
  cases tails
  rfl

private theorem head_heq {n m : NatIndex Γ d} (indices : n = m)
    {a : Term Γ d (.vec (natSucc n))} {b : Term Γ d (.vec (natSucc m))}
    (values : HEq a b) : HEq (Term.head a) (Term.head b) := by
  cases indices
  cases values
  rfl

private theorem tail_heq {n m : NatIndex Γ d} (indices : n = m)
    {a : Term Γ d (.vec (natSucc n))} {b : Term Γ d (.vec (natSucc m))}
    (values : HEq a b) : HEq (Term.tail a) (Term.tail b) := by
  cases indices
  cases values
  rfl

private theorem lam_heq {A B : Family (.nat :: Γ) d} (families : A = B)
    {a : Term (.nat :: Γ) d A} {b : Term (.nat :: Γ) d B} (bodies : HEq a b) :
    HEq (Term.lam a) (Term.lam b) := by
  cases families
  cases bodies
  rfl

private theorem appOf_heq {A B : Family (.nat :: Γ) d} {X Y : Family Γ d}
    {a : Term Γ d (.piNat A)} {b : Term Γ d (.piNat B)} {n m : NatIndex Γ d}
    {left : A.instantiate n = X} {right : B.instantiate m = Y}
    (families : A = B) (targets : X = Y) (functions : HEq a b) (indices : n = m) :
    HEq (.appOf a n left : Term Γ d X) (.appOf b m right : Term Γ d Y) := by
  cases families
  cases targets
  cases indices
  cases functions
  rfl

private theorem nilOf_heq {n m : NatIndex Γ d} (indices : n = m) {left : natZero = n} {right : natZero = m} :
    HEq (Term.nilOf n left) (Term.nilOf m right) := by
  cases indices
  rfl

private theorem familyLift (A : Family (.nat :: Γ) d) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    (A.subst env.lift).reindex sub = (A.reindex sub).subst (Environment.lift (reindexEnv sub env)) := by
  rw [Family.reindex_subst, reindexEnv_lift]

/-- Compare two reindexing routes whose native payloads agree literally. -/
theorem Term.reindex_pair (term : Term Γ d family)
    (first : CubeSub d e) (next : CubeSub e f) (otherFirst : CubeSub d e') (otherNext : CubeSub e' f)
    (codes : ∀ {n}, ∀ code : BoundSides.Expr n d,
      BoundSides.substituteCube next (BoundSides.substituteCube first code) =
        BoundSides.substituteCube otherNext (BoundSides.substituteCube otherFirst code)) :
    HEq ((term.reindex first).reindex next) ((term.reindex otherFirst).reindex otherNext) := by
  induction term with
  | base value =>
    exact heq_of_eq (congrArg Term.base (simpleTermReindexPair value first next otherFirst otherNext codes))
  | nilOf length atZero =>
    exact nilOf_heq (simpleTermReindexPair length first next otherFirst otherNext codes)
  | replicate length value ih =>
    exact replicate_heq (simpleTermReindexPair length first next otherFirst otherNext codes)
      (eq_of_heq (ih first otherFirst codes))
  | cons firstValue rest ihFirst ihRest =>
    exact cons_heq (simpleTermReindexPair _ first next otherFirst otherNext codes)
      (eq_of_heq (ihFirst first otherFirst codes)) (ihRest first otherFirst codes)
  | head value ih =>
    exact head_heq (simpleTermReindexPair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | tail value ih =>
    exact tail_heq (simpleTermReindexPair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | lam value ih =>
    exact lam_heq (Family.reindex_pair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
  | appOf function index cut ih =>
    exact appOf_heq (Family.reindex_pair _ first next otherFirst otherNext codes)
      (Family.reindex_pair _ first next otherFirst otherNext codes) (ih first otherFirst codes)
      (simpleTermReindexPair index first next otherFirst otherNext codes)

/-- Reindexing a dependent term after ordinary substitution has exactly the same
    underlying term as substituting the reindexed environment. -/
theorem Term.reindex_subst (term : Term Γ d A) (env : Environment Γ Δ d) (sub : CubeSub d e) :
    HEq ((term.subst env).reindex sub) ((term.reindex sub).subst (reindexEnv sub env)) := by
  induction term generalizing Δ e with
  | base value =>
    simp only [Term.subst, Term.reindex, SimpleFunctions.Term.reindex_subst]
    rfl
  | nilOf length atZero =>
    exact nilOf_heq (length.reindex_subst env sub)
  | replicate length value ih =>
    exact replicate_heq (length.reindex_subst env sub) (eq_of_heq (ih env sub))
  | cons first rest ihFirst ihRest =>
    rename_i _ _ length
    exact cons_heq (length.reindex_subst env sub) (eq_of_heq (ihFirst env sub)) (ihRest env sub)
  | head value ih =>
    rename_i _ _ length
    exact head_heq (length.reindex_subst env sub) (ih env sub)
  | tail value ih =>
    rename_i _ _ length
    exact tail_heq (length.reindex_subst env sub) (ih env sub)
  | lam value ih =>
    rename_i _ _ body
    simp only [Term.subst, Term.reindex]
    apply lam_heq (familyLift body env sub)
    rw [← reindexEnv_lift sub env]
    exact ih env.lift sub
  | appOf function index cut ih =>
    rename_i _ _ body result
    exact appOf_heq (familyLift body env sub) (result.reindex_subst env sub)
      (ih env sub) (index.reindex_subst env sub)

private theorem familyLift_comp (A : Family (.nat :: Γ) d)
    (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    (A.subst first.lift).subst next.lift =
      A.subst (Environment.lift (fun {_} name => (first name).subst next)) := by
  rw [Family.subst_comp, lift_comp]

/-- The two dependent terms agree after transporting along family substitution composition. -/
theorem Term.subst_comp (term : Term Γ d A) (first : Environment Γ Δ d) (next : Environment Δ Θ d) :
    HEq ((term.subst first).subst next) (term.subst (fun {_} name => (first name).subst next)) := by
  induction term generalizing Δ Θ with
  | base value =>
    simp only [Term.subst, SimpleFunctions.Term.subst_comp]
    rfl
  | nilOf length atZero => exact nilOf_heq (length.subst_comp first next)
  | replicate length value ih =>
    exact replicate_heq (length.subst_comp first next) (eq_of_heq (ih first next))
  | cons element rest ihElement ihRest =>
    rename_i _ _ length
    exact cons_heq (length.subst_comp first next) (eq_of_heq (ihElement first next)) (ihRest first next)
  | head value ih =>
    rename_i _ _ length
    exact head_heq (length.subst_comp first next) (ih first next)
  | tail value ih =>
    rename_i _ _ length
    exact tail_heq (length.subst_comp first next) (ih first next)
  | lam value ih =>
    rename_i _ _ body
    simp only [Term.subst]
    apply lam_heq (familyLift_comp body first next)
    rw [← lift_comp first next]
    exact ih first.lift next.lift
  | appOf function index cut ih =>
    rename_i _ _ body result
    exact appOf_heq (familyLift_comp body first next) (result.subst_comp first next)
      (ih first next) (index.subst_comp first next)

theorem Term.app_subst {body : Family (.nat :: Γ) d} (fn : Term Γ d (.piNat body)) (index : NatIndex Γ d)
    (env : Environment Γ Δ d) :
    HEq ((fn.app index).subst env) ((fn.subst env).app (index.subst env)) :=
  appOf_heq rfl (body.instantiate_subst index env) HEq.rfl rfl

theorem Term.app_reindex {body : Family (.nat :: Γ) d} (fn : Term Γ d (.piNat body)) (index : NatIndex Γ d)
    (sub : CubeSub d e) :
    HEq ((fn.app index).reindex sub) ((fn.reindex sub).app (index.reindex sub)) :=
  appOf_heq rfl (body.instantiate_reindex index sub) HEq.rfl rfl

def beta (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d) :
    Term Γ d (family.instantiate index) :=
  body.subst (Environment.single index)

theorem beta_reindex (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d) (sub : CubeSub d e) :
    HEq ((beta body index).reindex sub) (beta (body.reindex sub) (index.reindex sub)) := by
  unfold beta
  have related := body.reindex_subst (Environment.single index) sub
  rw [reindexEnv_single] at related
  exact related

theorem beta_subst (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d) (env : Environment Γ Δ d) :
    HEq ((beta body index).subst env) (beta (body.subst env.lift) (index.subst env)) := by
  unfold beta
  have fromLeft := body.subst_comp (Environment.single index) env
  have fromRight := body.subst_comp env.lift (Environment.single (index.subst env))
  rw [instantiateEnv_comp index env] at fromLeft
  exact fromLeft.trans fromRight.symm

/-- A typed source contraction computes the dependent head cut and the
    constructor equations for replication and the two vector projections. -/
inductive Step : {family : Family Γ d} → Term Γ d family → Term Γ d family → Prop
  | beta (body : Term (.nat :: Γ) d family) (index : NatIndex Γ d) :
      Step ((Term.lam body).app index) (DependentVectors.beta body index)
  | replicateZero (length : NatIndex Γ d) (atZero : natZero = length) (value : Term Γ d (.base .nat)) :
      Step (.replicate length value) (.nilOf length atZero)
  | replicateSucc (length : NatIndex Γ d) (value : Term Γ d (.base .nat)) :
      Step (.replicate (natSucc length) value) (.cons value (.replicate length value))
  | headCons (head : Term Γ d (.base .nat)) (tail : Term Γ d (.vec length)) :
      Step (.head (.cons head tail)) head
  | tailCons (head : Term Γ d (.base .nat)) (tail : Term Γ d (.vec length)) :
      Step (.tail (.cons head tail)) tail

private theorem Step.transport {A B : Family Γ d} {left right : Term Γ d A} {left' right' : Term Γ d B}
    (step : Step left right) (families : A = B) (sources : HEq left left') (targets : HEq right right') :
    Step left' right' := by
  cases families
  cases sources
  cases targets
  exact step

/-- Every source contraction transports through arbitrary De Morgan reindexing. -/
theorem Step.reindex {left right : Term Γ d family} (step : Step left right) (sub : CubeSub d e) :
    Step (left.reindex sub) (right.reindex sub) := by
  cases step with
  | beta body index =>
    exact (Step.beta (body.reindex sub) (index.reindex sub)).transport
      (Family.instantiate_reindex _ _ sub).symm ((Term.lam body).app_reindex index sub).symm
      (beta_reindex body index sub).symm
  | replicateZero length atZero value =>
    exact .replicateZero (length.reindex sub)
      ((natZero_reindex sub).symm.trans (congrArg (fun t => t.reindex sub) atZero)) (value.reindex sub)
  | replicateSucc length value => exact .replicateSucc (length.reindex sub) (value.reindex sub)
  | headCons first rest => exact .headCons (first.reindex sub) (rest.reindex sub)
  | tailCons first rest => exact .tailCons (first.reindex sub) (rest.reindex sub)

/-- Every source contraction is stable under capture-free typed substitution. -/
theorem Step.subst {left right : Term Γ d family} (step : Step left right) (env : Environment Γ Δ d) :
    Step (left.subst env) (right.subst env) := by
  cases step with
  | beta body index =>
    exact (Step.beta (body.subst env.lift) (index.subst env)).transport
      (Family.instantiate_subst _ _ env).symm ((Term.lam body).app_subst index env).symm
      (beta_subst body index env).symm
  | replicateZero length atZero value =>
    exact .replicateZero (length.subst env)
      ((natZero_subst env).symm.trans (congrArg (fun t => t.subst env) atZero)) (value.subst env)
  | replicateSucc length value => exact .replicateSucc (length.subst env) (value.subst env)
  | headCons first rest => exact .headCons (first.subst env) (rest.subst env)
  | tailCons first rest => exact .tailCons (first.subst env) (rest.subst env)

namespace Examples

open NatCubical.SimpleFunctions (ReductionPath)
open NatCubical.BoundSides (CubeSub Expr Eqn Profile Sub System Typed closeAt)

private def diagonal : Term Γ d (.piNat (.vec (.var .here))) :=
  .lam (.replicate (.var .here) (.base (.var .here)))

private theorem diagonal_beta (index : NatIndex Γ d) :
    Step (diagonal.app index) (.replicate index (.base index)) :=
  .beta (.replicate (.var .here) (.base (.var .here))) index

private theorem typedSingleRow {cap : Expr v d} {line : Expr v (d+1)} (face : Profile d)
    (capTyped : Typed cap) (lineTyped : Typed line) (lower : Eqn face cap (closeAt false line))
    (upper : Typed (closeAt true line)) :
    Typed (.box cap (.cons face line .empty)) := by
  refine .box capTyped ?_ ?_ ?_ ?_ ?_
  all_goals
    intro branch member
    simp only [System.entries, List.mem_singleton] at member
    subst branch
  · exact lineTyped
  · exact lower.typed.right
  · exact upper
  · exact lower
  · intro branch member
    simp only [System.entries, List.mem_singleton] at member
    subst branch
    exact .refl lineTyped

private def zeroLine : Expr 0 2 :=
  .box .zero (.cons [(0, true)] .zero .empty)

private theorem zeroLine_typed : Typed zeroLine :=
  typedSingleRow [(0, true)] .zero .zero (.refl .zero) .zero

private theorem zeroLine_lower :
    Eqn [(0, true)] (.zero : Expr 0 1) (closeAt false zeroLine) := by
  change Eqn _ .zero (.box .zero .empty)
  have typed : Typed (.box .zero .empty : Expr 0 1) := by
    apply Typed.box .zero <;> simp [System.entries]
  exact (Eqn.zero typed (by simp [System.entries])).symm

/-- The side line of this native index has a face which uses
    the freshly bound composition dimension of the outer box. -/
private def varyingLength : NatIndex [] 1 :=
  .natOp (.box .zero (.cons [(0, true)] zeroLine .empty))
    (typedSingleRow [(0, true)] .zero zeroLine_typed zeroLine_lower (zeroLine_typed.substitute (Sub.close true)))
    Fin.elim0

example :
    Step (diagonal.app varyingLength) (.replicate varyingLength (.base varyingLength)) :=
  diagonal_beta varyingLength

private def splitName : CubeSub 1 2 :=
  fun _ => .join (.literal 0 true) (.meet (.literal 0 false) (.literal 1 true))

example :
    Step ((diagonal.app varyingLength).reindex splitName)
      ((Term.replicate varyingLength (.base varyingLength)).reindex splitName) :=
  (diagonal_beta varyingLength).reindex splitName

example (length : NatIndex Γ d) :
    ReductionPath Step (diagonal.app (natSucc length))
      (.cons (.base (natSucc length)) (.replicate length (.base (natSucc length)))) :=
  .more (diagonal_beta (natSucc length)) (.single (.replicateSucc length (.base (natSucc length))))

end Examples

private theorem natIdentity_lift :
    (Environment.identity.lift : Environment (.nat :: Γ) (.nat :: Γ) d) =
      (Environment.identity : Environment (.nat :: Γ) (.nat :: Γ) d) := by
  funext type name
  cases name <;> rfl

private theorem familyIdentity (family : Family Γ d) : family.subst Environment.identity = family := by
  induction family with
  | base type => rfl
  | vec index => exact congrArg Family.vec index.subst_identity
  | piNat body ih => simp only [Family.subst, natIdentity_lift, ih]

/-- Identity ordinary substitution preserves the dependent term. -/
theorem Term.subst_identity (term : Term Γ d family) : HEq (term.subst Environment.identity) term := by
  induction term with
  | base value => exact heq_of_eq (congrArg Term.base value.subst_identity)
  | nilOf length atZero => exact nilOf_heq length.subst_identity
  | replicate length value ih => exact replicate_heq length.subst_identity (eq_of_heq ih)
  | cons first rest ihFirst ihRest =>
    rename_i _ _ length
    exact cons_heq length.subst_identity (eq_of_heq ihFirst) ihRest
  | head value ih =>
    rename_i _ _ length
    exact head_heq length.subst_identity ih
  | tail value ih =>
    rename_i _ _ length
    exact tail_heq length.subst_identity ih
  | lam value ih =>
    simp only [Term.subst]
    apply lam_heq
    · rw [natIdentity_lift]
      exact familyIdentity _
    · rw [natIdentity_lift]
      exact ih
  | appOf function index cut ih =>
    rename_i _ _ body result
    have families : body.subst Environment.identity.lift = body := by
      rw [natIdentity_lift]
      exact familyIdentity _
    exact appOf_heq families (familyIdentity result) ih index.subst_identity

end NatCubical.DependentVectors
