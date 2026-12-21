import CubicalSpliceReduction

namespace NatCubical.SimpleFunctions

theorem spliceNative_subst (outerCode : BoundSides.Expr (n+1) d)
    (outerTyped : BoundSides.Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat)
    (slot : Fin (n+1)) (innerCode : BoundSides.Expr m d) (innerTyped : BoundSides.Typed innerCode)
    (inner : Fin m → Term Γ d .nat) (env : Environment Γ Δ d) :
    (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner).subst env =
      spliceNative outerCode outerTyped (fun i => (outer i).subst env) slot innerCode innerTyped
        (fun i => (inner i).subst env) := by
  simp only [spliceNative, Term.subst, spliceArgs_map]

/-- A fixed ordinary environment preserves every splice, because
    only the actual argument terms are substituted. -/
theorem SpliceStep.subst {left right : Term Γ d A} (move : SpliceStep left right)
    (env : Environment Γ Δ d) : SpliceStep (left.subst env) (right.subst env) := by
  induction move generalizing Δ with
  | splice code typed outer slot innerCode innerTyped inner selected =>
    rw [spliceNative_subst]
    exact .splice code typed (fun i => (outer i).subst env) slot innerCode innerTyped
      (fun i => (inner i).subst env) (congrArg (Term.subst env) selected)
  | lam body ih => exact .lam (ih env.lift)
  | appFun function ih => exact .appFun (ih env)
  | appArg argument ih => exact .appArg (ih env)
  | natArg code typed index move ih =>
    simp only [Term.subst, map_updateNatArg]
    exact .natArg code typed index (ih env)

private theorem rename_as_subst (term : Term Γ d A) (names : Renaming Γ Δ) :
    term.rename names = term.subst (fun {_} name => .var (names name)) := by
  calc
    term.rename names = (term.rename names).subst Environment.identity :=
      ((term.rename names).subst_identity).symm
    _ = _ := (term.subst_rename names Environment.identity)

theorem SpliceStep.rename {left right : Term Γ d A} (move : SpliceStep left right)
    (names : Renaming Γ Δ) : SpliceStep (left.rename names) (right.rename names) := by
  rw [rename_as_subst, rename_as_subst]
  exact move.subst _

abbrev SpliceSteps {Γ : List Ty} {d : Nat} {A : Ty} : Term Γ d A → Term Γ d A → Prop :=
  ReductionPath SpliceStep

theorem SpliceSteps.weaken {left right : Term Γ d A} (path : SpliceSteps left right) :
    SpliceSteps (left.weaken (B := B)) (right.weaken (B := B)) :=
  path.lift Term.weaken (fun move => ReductionPath.single (move.rename Var.there))

private theorem spliceSteps_native_coordinate (code : BoundSides.Expr n d)
    (typed : BoundSides.Typed code) (args : Fin n → Term Γ d .nat)
    (slot : Fin n) {result : Term Γ d .nat} (path : SpliceSteps (args slot) result) :
    SpliceSteps (.natOp code typed args) (.natOp code typed (updateNatArg args slot result)) := by
  have initial : updateNatArg args slot (args slot) = args := by
    funext i
    by_cases chosen : i = slot
    · subst i; simp [updateNatArg]
    · simp [updateNatArg, chosen]
  have inside := path.lift (fun term => Term.natOp code typed (updateNatArg args slot term)) (by
    intro first last edge
    apply ReductionPath.single
    have context := SpliceStep.natArg code typed (args := updateNatArg args slot first) slot
      (by simpa [updateNatArg] using edge)
    have repeatUpdate : updateNatArg (updateNatArg args slot first) slot last = updateNatArg args slot last := by
      funext i
      by_cases chosen : i = slot <;> simp [updateNatArg, chosen]
    rw [repeatUpdate] at context
    exact context)
  rwa [initial] at inside

private theorem spliceSteps_native_arguments (code : BoundSides.Expr n d)
    (typed : BoundSides.Typed code) {left right : Fin n → Term Γ d .nat}
    (moves : ∀ i, SpliceSteps (left i) (right i)) :
    SpliceSteps (.natOp code typed left) (.natOp code typed right) := by
  have visit (todo : List (Fin n)) (current : Fin n → Term Γ d .nat)
      (needed : ∀ i, SpliceSteps (current i) (right i))
      (same : ∀ i ∉ todo, current i = right i) :
      SpliceSteps (.natOp code typed current) (.natOp code typed right) := by
    induction todo generalizing current with
    | nil =>
      have identical : current = right := funext (fun i => same i (by simp))
      rw [identical]
      exact .refl _
    | cons index tail ih =>
      let updated := updateNatArg current index (right index)
      refine (spliceSteps_native_coordinate code typed current index (needed index)).trans (ih updated ?_ ?_)
      · intro i
        by_cases chosen : i = index
        · subst i; simpa [updated, updateNatArg] using ReductionPath.refl (right index)
        · simpa [updated, updateNatArg, chosen] using needed i
      · intro i outside
        by_cases chosen : i = index
        · subst i; simp [updated, updateNatArg]
        · simpa [updated, updateNatArg, chosen] using
            same i (fun member => (List.mem_cons.mp member).elim chosen outside)
  exact visit (List.finRange n) left moves (fun i omitted => (omitted (List.mem_finRange i)).elim)

/-- Each variable occurrence can follow its own finite splice path.
    Vacuous and repeated occurrences require no linearity assumption. -/
theorem Term.subst_spliceSteps (term : Term Γ d A) (first next : Environment Γ Δ d)
    (related : ∀ {T} (name : Var Γ T), SpliceSteps (first name) (next name)) :
    SpliceSteps (term.subst first) (term.subst next) := by
  induction term generalizing Δ with
  | var name => exact related name
  | lam body ih =>
    have inside := ih first.lift next.lift (by
      intro T name
      cases name with
      | here => exact .refl _
      | there older => exact (related older).weaken)
    exact inside.lift Term.lam (fun move => ReductionPath.single (.lam move))
  | app function argument fIH aIH =>
    have f := fIH first next related
    have a := aIH first next related
    exact (f.lift (fun value => Term.app value (argument.subst first))
        (fun move => ReductionPath.single (.appFun move))).trans
      (a.lift (Term.app (function.subst next)) (fun move => ReductionPath.single (.appArg move)))
  | natOp code typed arguments ih =>
    exact spliceSteps_native_arguments code typed (fun i => ih i first next related)

/-- Contracting beta before or after a splice in the function body
    gives the same term after one further step on each branch. -/
theorem beta_head_splice_body {body next : Term (A :: Γ) d B} (move : SpliceStep body next)
    (argument : Term Γ d A) :
    SpliceStep (beta body argument) (beta next argument) ∧
      BetaStep (.app (.lam next) argument) (beta next argument) :=
  ⟨move.subst (Environment.single argument), .head next argument⟩

/-- The beta-first branch follows the argument splice in every copy
    of the substituted argument. No steps are required for erased copies. -/
theorem beta_head_splice_argument (body : Term (A :: Γ) d B) {first next : Term Γ d A}
    (move : SpliceSteps first next) :
    SpliceSteps (beta body first) (beta body next) ∧
      BetaStep (.app (.lam body) next) (beta body next) := by
  refine ⟨?_, .head body next⟩
  apply body.subst_spliceSteps
  intro T name
  cases name with
  | here => exact move
  | there older => exact .refl _

section Examples

private def oneInput : BoundSides.Expr 1 1 := .var 0
private def twoInputs : BoundSides.Expr 2 1 := .var 0
private def inner : Fin 1 → Term [.nat] 1 .nat := fun _ => .var .here
private def outer : Fin 1 → Term [.nat] 1 .nat := fun _ => .natOp oneInput (.var 0) inner

private def nested : Term [.nat] 1 .nat := .natOp oneInput (.var 0) outer

private def spliced : Term [.nat] 1 .nat :=
  spliceNative oneInput (.var 0) outer 0 oneInput (.var 0) inner

private def duplicatingBody : Term [.nat, .nat] 1 .nat :=
  .natOp twoInputs (.var 0) (fun _ => .var .here)

-- The one argument splice is transported to both actual copies after beta.
example : SpliceSteps
    (.natOp twoInputs (.var 0) (fun _ => nested))
    (.natOp twoInputs (.var 0) (fun _ => spliced)) := by
  have moved : SpliceStep nested spliced :=
    .splice oneInput (.var 0) outer 0 oneInput (.var 0) inner rfl
  exact (beta_head_splice_argument duplicatingBody (ReductionPath.single moved)).1

end Examples

end NatCubical.SimpleFunctions
