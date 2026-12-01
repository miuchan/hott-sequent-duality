import CubicalBetaStep
import CubicalFunctionReduction

namespace NatCubical.SimpleFunctions

/-- Parallel ordinary beta reduction. The native payload and its
    typing certificate stay fixed while any arguments reduce. -/
inductive ParallelBeta : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | var (name : Var Γ A) : ParallelBeta (.var name : Term Γ d A) (.var name)
  | lam {left right : Term (A :: Γ) d B} :
      ParallelBeta left right → ParallelBeta (.lam left) (.lam right)
  | app {f g : Term Γ d (.arrow A B)} {a b : Term Γ d A} :
      ParallelBeta f g → ParallelBeta a b → ParallelBeta (.app f a) (.app g b)
  | head {left right : Term (A :: Γ) d B} {a b : Term Γ d A} :
      ParallelBeta left right → ParallelBeta a b → ParallelBeta (.app (.lam left) a) (beta right b)
  | natOp (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
      {left right : Fin n → Term Γ d .nat} :
      (∀ i, ParallelBeta (left i) (right i)) →
      ParallelBeta (.natOp code typed left) (.natOp code typed right)

theorem ParallelBeta.refl (term : Term Γ d A) : ParallelBeta term term := by
  induction term with
  | var name => exact .var name
  | lam body ih => exact .lam ih
  | app f a fIH aIH => exact .app fIH aIH
  | natOp code typed args ih => exact .natOp code typed ih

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

theorem ParallelBeta.rename {left right : Term Γ d A}
    (reduced : ParallelBeta left right) (names : Renaming Γ Δ) :
    ParallelBeta (left.rename names) (right.rename names) := by
  induction reduced generalizing Δ with
  | var name => exact .var (names name)
  | lam body ih => exact .lam (ih names.lift)
  | app f a fIH aIH => exact .app (fIH names) (aIH names)
  | head body argument bodyIH argIH =>
    simp only [Term.rename, beta_rename]
    exact .head (bodyIH names.lift) (argIH names)
  | natOp code typed args ih => exact .natOp code typed (fun i => ih i names)

private theorem Environment.lift_parallel {left right : Environment Γ Δ d}
    (same : ∀ {T} (name : Var Γ T), ParallelBeta (left name) (right name)) :
    ∀ {T} (name : Var (A :: Γ) T), ParallelBeta (left.lift (A := A) name) (right.lift (A := A) name) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there older => exact (same older).rename Var.there

private theorem Environment.single_parallel {left right : Term Γ d A}
    (same : ParallelBeta left right) :
    ∀ {T} (name : Var (A :: Γ) T), ParallelBeta ((single left) name) ((single right) name) := by
  intro T name
  cases name with
  | here => exact same
  | there older => exact .var older

/-- Parallel reductions can be substituted simultaneously under
    ordinary binders and into all native-operation input slots. -/
theorem ParallelBeta.subst {left right : Term Γ d A} (reduced : ParallelBeta left right)
    (first second : Environment Γ Δ d)
    (related : ∀ {T} (name : Var Γ T), ParallelBeta (first name) (second name)) :
    ParallelBeta (left.subst first) (right.subst second) := by
  induction reduced generalizing Δ with
  | var name => exact related name
  | lam body ih =>
    exact .lam (ih first.lift second.lift (Environment.lift_parallel related))
  | app f a fIH aIH =>
    exact .app (fIH first second related) (aIH first second related)
  | head body argument bodyIH argIH =>
    simp only [Term.subst, beta_subst]
    exact .head (bodyIH first.lift second.lift (Environment.lift_parallel related))
      (argIH first second related)
  | natOp code typed args ih =>
    exact .natOp code typed (fun i => ih i first second related)

/-- Contract every beta redex already visible in the original syntax.
    A native operation contributes only its ordinary arguments. -/
def completeDevelopment : Term Γ d A → Term Γ d A
  | .var name => .var name
  | .lam body => .lam (completeDevelopment body)
  | .app (.lam body) argument =>
    beta (completeDevelopment body) (completeDevelopment argument)
  | .app function argument =>
    .app (completeDevelopment function) (completeDevelopment argument)
  | .natOp code typed arguments =>
    .natOp code typed (fun index => completeDevelopment (arguments index))

theorem ParallelBeta.to_completeDevelopment {term result : Term Γ d A}
    (reduced : ParallelBeta term result) :
    ParallelBeta result (completeDevelopment term) := by
  induction reduced with
  | var name => exact .var name
  | lam body ih => exact .lam ih
  | app function argument functionIH argumentIH =>
    cases function <;> try exact .app functionIH argumentIH
    case lam =>
      cases functionIH with
      | lam bodyIH => exact .head bodyIH argumentIH
  | head body argument bodyIH argumentIH =>
    exact bodyIH.subst _ _ (Environment.single_parallel argumentIH)
  | natOp code typed arguments ih =>
    exact .natOp code typed ih

/-- Every parallel peak has a common one-step parallel development. -/
theorem ParallelBeta.diamond {term left right : Term Γ d A}
    (toLeft : ParallelBeta term left) (toRight : ParallelBeta term right) :
    ∃ joined, ParallelBeta left joined ∧ ParallelBeta right joined :=
  ⟨completeDevelopment term, toLeft.to_completeDevelopment, toRight.to_completeDevelopment⟩

/-- Finite reflexive-transitive closure of a reduction relation. -/
inductive ReductionPath (step : α → α → Prop) : α → α → Prop
  | refl (term : α) : ReductionPath step term term
  | more : step first next → ReductionPath step next last → ReductionPath step first last

theorem ReductionPath.single {step : α → α → Prop} {left right : α}
    (move : step left right) : ReductionPath step left right :=
  .more move (.refl right)

theorem ReductionPath.trans {step : α → α → Prop} {left middle right : α}
    (first : ReductionPath step left middle) (next : ReductionPath step middle right) :
    ReductionPath step left right := by
  induction first with
  | refl => exact next
  | more move _ ih => exact .more move (ih next)

theorem ReductionPath.lift {first : α → α → Prop} {next : β → β → Prop}
    (map : α → β) (respects : ∀ {a b}, first a b → ReductionPath next (map a) (map b))
    {left right : α} (path : ReductionPath first left right) :
    ReductionPath next (map left) (map right) := by
  induction path with
  | refl term => exact .refl (map term)
  | more move _ ih => exact (respects move).trans ih

abbrev BetaSteps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath BetaStep

theorem BetaSteps.denote_eq {left right : Term Γ d A} (path : BetaSteps left right)
    (values : Valuation Γ d) : left.denote values = right.denote values := by
  induction path with
  | refl => rfl
  | more step _ ih => exact (step.denote_eq values).trans ih

theorem BetaStep.parallel {left right : Term Γ d A} (move : BetaStep left right) : ParallelBeta left right := by
  induction move with
  | head body argument => exact .head (.refl body) (.refl argument)
  | lam _ ih => exact .lam ih
  | appFun _ ih => exact .app ih (.refl _)
  | appArg _ ih => exact .app (.refl _) ih
  | natArg code typed index move ih =>
    apply ParallelBeta.natOp
    intro j
    by_cases choice : j = index
    · subst j
      simpa [updateNatArg] using ih
    · simpa [updateNatArg, choice] using ParallelBeta.refl _

private theorem betaSteps_lam {left right : Term (A :: Γ) d B} (path : BetaSteps left right) :
    BetaSteps (.lam left) (.lam right) :=
  path.lift Term.lam (fun move => .single (.lam move))

private theorem betaSteps_appFun {left right : Term Γ d (.arrow A B)} (path : BetaSteps left right)
    (argument : Term Γ d A) : BetaSteps (.app left argument) (.app right argument) :=
  path.lift (fun term => Term.app term argument) (fun move => .single (.appFun move))

private theorem betaSteps_appArg (function : Term Γ d (.arrow A B)) {left right : Term Γ d A}
    (path : BetaSteps left right) : BetaSteps (.app function left) (.app function right) :=
  path.lift (Term.app function) (fun move => .single (.appArg move))

private theorem betaSteps_natArg (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    (args : Fin n → Term Γ d .nat) (index : Fin n) {value : Term Γ d .nat}
    (path : BetaSteps (args index) value) :
    BetaSteps (.natOp code typed args) (.natOp code typed (updateNatArg args index value)) := by
  have initial : updateNatArg args index (args index) = args := by
    funext j
    by_cases choice : j = index
    · subst j; simp [updateNatArg]
    · simp [updateNatArg, choice]
  have moved := path.lift (fun term => Term.natOp code typed (updateNatArg args index term)) (by
    intro first last one
    apply ReductionPath.single
    have context := BetaStep.natArg code typed (arguments := updateNatArg args index first) index
      (by simpa [updateNatArg] using one)
    have updated : updateNatArg (updateNatArg args index first) index last =
        updateNatArg args index last := by
      funext j
      by_cases choice : j = index <;> simp [updateNatArg, choice]
    rw [updated] at context
    exact context)
  rw [initial] at moved
  exact moved

private theorem betaSteps_natArguments (code : BoundSides.Expr n d) (typed : BoundSides.Typed code)
    {left right : Fin n → Term Γ d .nat} (rows : ∀ i, BetaSteps (left i) (right i)) :
    BetaSteps (.natOp code typed left) (.natOp code typed right) := by
  have reduceOver (todo : List (Fin n)) (current : Fin n → Term Γ d .nat)
      (needed : ∀ i, BetaSteps (current i) (right i))
      (fixed : ∀ i ∉ todo, current i = right i) :
      BetaSteps (.natOp code typed current) (.natOp code typed right) := by
    induction todo generalizing current with
    | nil =>
      have agreed : current = right := funext (fun i => fixed i (by simp))
      rw [agreed]
      exact .refl _
    | cons index tail ih =>
      let changed := updateNatArg current index (right index)
      have one := betaSteps_natArg code typed current index (needed index)
      refine one.trans (ih changed ?_ ?_)
      · intro j
        by_cases choice : j = index
        · subst j
          simpa [changed, updateNatArg] using ReductionPath.refl (right index)
        · simpa [changed, updateNatArg, choice] using needed j
      · intro j external
        by_cases choice : j = index
        · subst j; simp [changed, updateNatArg]
        · simpa [changed, updateNatArg, choice] using
            fixed j (fun member => (List.mem_cons.mp member).elim choice external)
  exact reduceOver (List.finRange n) left rows (fun i outside => (outside (List.mem_finRange i)).elim)

/-- A parallel reduction can be carried out by ordinary single-redex
    steps, using one argument context at a time for each native node. -/
theorem ParallelBeta.steps {left right : Term Γ d A} (reduced : ParallelBeta left right) :
    BetaSteps left right := by
  induction reduced with
  | var name => exact .refl _
  | lam body ih => exact betaSteps_lam ih
  | app function argument functionIH argumentIH =>
    exact (betaSteps_appFun functionIH _).trans (betaSteps_appArg _ argumentIH)
  | head body argument bodyIH argumentIH =>
    exact (betaSteps_appFun (betaSteps_lam bodyIH) _).trans
      ((betaSteps_appArg _ argumentIH).trans (.single (.head _ _)))
  | natOp code typed arguments ih => exact betaSteps_natArguments code typed ih

private theorem ReductionPath.strip {step : α → α → Prop}
    (diamond : ∀ {source left right}, step source left → step source right →
      ∃ joined, step left joined ∧ step right joined)
    {source left right : α} (single : step source left) (path : ReductionPath step source right) :
    ∃ joined, ReductionPath step left joined ∧ step right joined := by
  induction path generalizing left with
  | refl => exact ⟨left, .refl _, single⟩
  | more edge tail ih =>
    obtain ⟨middle, leftEdge, tailEdge⟩ := diamond single edge
    obtain ⟨joined, leftPath, rightEdge⟩ := ih tailEdge
    exact ⟨joined, .more leftEdge leftPath, rightEdge⟩

/-- A one-step diamond yields confluence of finite paths. -/
theorem ReductionPath.confluent {step : α → α → Prop}
    (diamond : ∀ {source left right}, step source left → step source right →
      ∃ joined, step left joined ∧ step right joined)
    {source left right : α} (first : ReductionPath step source left) (second : ReductionPath step source right) :
    ∃ joined, ReductionPath step left joined ∧ ReductionPath step right joined := by
  induction first generalizing right with
  | refl => exact ⟨right, second, .refl _⟩
  | more edge tail ih =>
    obtain ⟨middle, tailPath, rightEdge⟩ := ReductionPath.strip diamond edge second
    obtain ⟨joined, leftPath, remaining⟩ := ih tailPath
    exact ⟨joined, leftPath, .more rightEdge remaining⟩

/-- Ordinary typed beta is confluent in every term context and dimension
    context, including under lambdas and inside native Nat arguments. -/
theorem BetaSteps.confluent {source left right : Term Γ d A}
    (first : BetaSteps source left) (second : BetaSteps source right) :
    ∃ joined, BetaSteps left joined ∧ BetaSteps right joined := by
  have parallelLeft := first.lift id (fun move => ReductionPath.single move.parallel)
  have parallelRight := second.lift id (fun move => ReductionPath.single move.parallel)
  obtain ⟨joined, leftPath, rightPath⟩ :=
    ReductionPath.confluent ParallelBeta.diamond parallelLeft parallelRight
  exact ⟨joined, leftPath.lift id ParallelBeta.steps, rightPath.lift id ParallelBeta.steps⟩

private theorem reindex_updateNatArg (sub : BoundSides.CubeSub d e)
    (args : Fin n → Term Γ d .nat) (index : Fin n) (term : Term Γ d .nat) :
    (fun j => (updateNatArg args index term j).reindex sub) =
      updateNatArg (fun j => (args j).reindex sub) index (term.reindex sub) := by
  funext j
  by_cases choice : j = index <;> simp [updateNatArg, choice]

/-- Reindexing transports ordinary beta without evaluating a native
    operation or its chart. -/
theorem BetaStep.reindex {left right : Term Γ d A} (move : BetaStep left right)
    (sub : BoundSides.CubeSub d e) : BetaStep (left.reindex sub) (right.reindex sub) := by
  induction move generalizing e with
  | head body argument =>
    simp only [Term.reindex, beta_reindex]
    exact .head _ _
  | lam body ih => exact .lam (ih sub)
  | appFun f ih => exact .appFun (ih sub)
  | appArg a ih => exact .appArg (ih sub)
  | natArg code typed index arg ih =>
    simp only [Term.reindex, reindex_updateNatArg]
    exact .natArg (BoundSides.substituteCube sub code) (typed.substituteCube sub) index (ih sub)

theorem ParallelBeta.reindex {left right : Term Γ d A} (moved : ParallelBeta left right)
    (sub : BoundSides.CubeSub d e) : ParallelBeta (left.reindex sub) (right.reindex sub) := by
  induction moved generalizing e with
  | var name => exact .var name
  | lam body ih => exact .lam (ih sub)
  | app f a fIH aIH => exact .app (fIH sub) (aIH sub)
  | head body argument bodyIH argIH =>
    simp only [Term.reindex, beta_reindex]
    exact .head (bodyIH sub) (argIH sub)
  | natOp code typed arguments ih =>
    exact .natOp (BoundSides.substituteCube sub code) (typed.substituteCube sub) (fun i => ih i sub)

section Examples

private def openArgument (d : Nat) : Term [.nat, .nat] d .nat :=
  .var (.there .here)

private def argumentRedex (d : Nat) : Term [.nat, .nat] d .nat :=
  .app (.lam (.var .here)) (openArgument d)

-- The ambient variable stays free. The native argument redexes are
-- reduced one at a time within the outer lambda.
example (d : Nat) :
    BetaSteps
      (.lam (.natOp (BoundSides.Expr.var 0 : BoundSides.Expr 2 d) (.var 0)
        (fun _ => argumentRedex d)) : Term [.nat] d (.arrow .nat .nat))
      (.lam (.natOp (BoundSides.Expr.var 0 : BoundSides.Expr 2 d) (.var 0)
        (fun _ => openArgument d))) :=
  (ParallelBeta.lam (.natOp _ _ (fun _ =>
    .head (.var .here) (.refl (openArgument d))))).steps

end Examples

end NatCubical.SimpleFunctions
