import CubicalRankedNativeBeta

namespace NatCubical.RankedNativeBeta

open BoundSides (CubeSub)
open SimpleFunctions (Ty Var Renaming ReductionPath)

variable {sig : Signature}

private def composeNames (first : Renaming Γ Δ) (next : Renaming Δ Θ) : Renaming Γ Θ :=
  fun {_} name => next (first name)

private theorem composeNames_lift (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (composeNames (Renaming.lift (A := A) first) (Renaming.lift (A := A) next) :
      Renaming (A :: Γ) (A :: Θ)) =
    (Renaming.lift (A := A) (composeNames first next) : Renaming (A :: Γ) (A :: Θ)) := by
  funext T name
  cases name <;> rfl

private theorem liftNames_compose (binders : List Ty) (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (liftNames (composeNames first next) binders : Renaming (binders ++ Γ) (binders ++ Θ)) =
      (composeNames (liftNames first binders) (liftNames next binders) :
        Renaming (binders ++ Γ) (binders ++ Θ)) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [liftNames, ih, composeNames_lift]

mutual
theorem Term.rename_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (term : Term sig Γ d A) → (term.rename first).rename next = term.rename (composeNames first next)
  | .var _ => rfl
  | .lam body => by simp only [Term.rename, body.rename_comp first.lift next.lift, composeNames_lift]
  | .app fn arg => by simp only [Term.rename, fn.rename_comp first next, arg.rename_comp first next]
  | .cut arg body => by
    simp only [Term.rename, arg.rename_comp first next, body.rename_comp first.lift next.lift, composeNames_lift]
  | .native rule data operands => congrArg (Term.native rule data) (operands.rename_comp first next)

theorem Operands.rename_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (terms : Operands sig Γ d slots) → (terms.rename first).rename next = terms.rename (composeNames first next)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.rename, body.rename_comp (liftNames first slot.binders) (liftNames next slot.binders),
      rest.rename_comp first next, liftNames_compose]
end

def Environment.identity : Environment sig Γ Γ d :=
  fun {_} name => .var name

private theorem Environment.identity_lift :
    (Environment.lift (A := A) Environment.identity : Environment sig (A :: Γ) (A :: Γ) d) =
      (Environment.identity : Environment sig (A :: Γ) (A :: Γ) d) := by
  funext T name
  cases name <;> rfl

private theorem Environment.identity_many (binders : List Ty) :
    (Environment.liftMany (Environment.identity : Environment sig Γ Γ d) binders :
      Environment sig (binders ++ Γ) (binders ++ Γ) d) =
      (Environment.identity : Environment sig (binders ++ Γ) (binders ++ Γ) d) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Environment.liftMany, ih, Environment.identity_lift]

private theorem Environment.identity_slot (slot : Slot) :
    (Environment.forSlot (Environment.identity : Environment sig Γ Γ d) slot :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Γ) (d + slot.dimensions)) =
      (Environment.identity : Environment sig (slot.binders ++ Γ) (slot.binders ++ Γ) (d + slot.dimensions)) :=
  Environment.identity_many slot.binders

mutual
theorem Term.subst_identity : (term : Term sig Γ d A) → term.subst Environment.identity = term
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, Environment.identity_lift, body.subst_identity]
  | .app fn arg => by simp only [Term.subst, fn.subst_identity, arg.subst_identity]
  | .cut arg body => by simp only [Term.subst, Environment.identity_lift, arg.subst_identity, body.subst_identity]
  | .native rule data operands => congrArg (Term.native rule data) operands.subst_identity

theorem Operands.subst_identity : (terms : Operands sig Γ d slots) → terms.subst Environment.identity = terms
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.subst, Environment.identity_slot, body.subst_identity, rest.subst_identity]
end

private def Environment.renameTarget (env : Environment sig Γ Δ d) (names : Renaming Δ Θ) :
    Environment sig Γ Θ d := fun {_} name => (env name).rename names

private def Environment.renameSource (env : Environment sig Δ Θ d) (names : Renaming Γ Δ) :
    Environment sig Γ Θ d := fun {_} name => env (names name)

private theorem Environment.renameTarget_lift (env : Environment sig Γ Δ d) (names : Renaming Δ Θ) :
    (Environment.lift (A := A) (env.renameTarget names) : Environment sig (A :: Γ) (A :: Θ) d) =
      (Environment.renameTarget (env.lift (A := A)) names.lift : Environment sig (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there prev =>
    change ((env prev).rename names).rename Var.there = ((env prev).rename Var.there).rename names.lift
    rw [Term.rename_comp, Term.rename_comp]
    rfl

private theorem Environment.renameSource_lift (env : Environment sig Δ Θ d) (names : Renaming Γ Δ) :
    (Environment.lift (A := A) (env.renameSource names) : Environment sig (A :: Γ) (A :: Θ) d) =
      (Environment.renameSource (env.lift (A := A)) names.lift : Environment sig (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name <;> rfl

private theorem Environment.renameTarget_many (env : Environment sig Γ Δ d) (names : Renaming Δ Θ) (binders : List Ty) :
    (Environment.liftMany (env.renameTarget names) binders : Environment sig (binders ++ Γ) (binders ++ Θ) d) =
      (Environment.renameTarget (env.liftMany binders) (liftNames names binders) :
        Environment sig (binders ++ Γ) (binders ++ Θ) d) := by
  induction binders with
  | nil => rfl
  | cons _ tail ih => simp only [Environment.liftMany, liftNames, ih, Environment.renameTarget_lift]

private theorem Environment.renameSource_many (env : Environment sig Δ Θ d) (names : Renaming Γ Δ) (binders : List Ty) :
    (Environment.liftMany (env.renameSource names) binders : Environment sig (binders ++ Γ) (binders ++ Θ) d) =
      (Environment.renameSource (env.liftMany binders) (liftNames names binders) :
        Environment sig (binders ++ Γ) (binders ++ Θ) d) := by
  induction binders with
  | nil => rfl
  | cons _ tail ih => simp only [Environment.liftMany, liftNames, ih, Environment.renameSource_lift]

private theorem Environment.renameTarget_slot (env : Environment sig Γ Δ d) (names : Renaming Δ Θ)
    (slot : Slot) :
    (Environment.forSlot (env.renameTarget names) slot :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) =
    (Environment.renameTarget (env.forSlot slot) (liftNames names slot.binders) :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) := by
  have commute :
      (Environment.reindex (env.renameTarget names) (weakenCube d slot.dimensions) : Environment sig Γ Θ _) =
      (Environment.renameTarget (env.reindex (weakenCube d slot.dimensions)) names :
        Environment sig Γ Θ (d + slot.dimensions)) := by
    funext T name
    exact (env name).reindex_rename names _
  change (Environment.liftMany (Environment.reindex (env.renameTarget names) (weakenCube d slot.dimensions))
    slot.binders : Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) = _
  rw [commute]
  exact Environment.renameTarget_many (env.reindex (weakenCube d slot.dimensions)) names slot.binders

private theorem Environment.renameSource_slot (env : Environment sig Δ Θ d) (names : Renaming Γ Δ)
    (slot : Slot) :
    (Environment.forSlot (env.renameSource names) slot :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) =
    (Environment.renameSource (env.forSlot slot) (liftNames names slot.binders) :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) :=
  Environment.renameSource_many (env.reindex (weakenCube d slot.dimensions)) names slot.binders

mutual
theorem Term.rename_subst (env : Environment sig Γ Δ d) (names : Renaming Δ Θ) :
    (term : Term sig Γ d A) → (term.subst env).rename names = term.subst (env.renameTarget names)
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, Term.rename, body.rename_subst env.lift names.lift, ← Environment.renameTarget_lift]
  | .app fn arg => by simp only [Term.subst, Term.rename, fn.rename_subst env names, arg.rename_subst env names]
  | .cut arg body => by
    simp only [Term.subst, Term.rename, arg.rename_subst env names,
      body.rename_subst env.lift names.lift, ← Environment.renameTarget_lift]
  | .native rule data terms => congrArg (Term.native rule data) (terms.rename_subst env names)

theorem Operands.rename_subst (env : Environment sig Γ Δ d) (names : Renaming Δ Θ) :
    (terms : Operands sig Γ d slots) → (terms.subst env).rename names = terms.subst (env.renameTarget names)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.subst, Operands.rename, body.rename_subst (env.forSlot slot) (liftNames names slot.binders),
      rest.rename_subst env names, ← Environment.renameTarget_slot]
end

mutual
theorem Term.subst_rename (names : Renaming Γ Δ) (env : Environment sig Δ Θ d) :
    (term : Term sig Γ d A) → (term.rename names).subst env = term.subst (env.renameSource names)
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, Term.rename, body.subst_rename names.lift env.lift, ← Environment.renameSource_lift]
  | .app fn arg => by simp only [Term.subst, Term.rename, fn.subst_rename names env, arg.subst_rename names env]
  | .cut arg body => by
    simp only [Term.subst, Term.rename, arg.subst_rename names env,
      body.subst_rename names.lift env.lift, ← Environment.renameSource_lift]
  | .native rule data terms => congrArg (Term.native rule data) (terms.subst_rename names env)

theorem Operands.subst_rename (names : Renaming Γ Δ) (env : Environment sig Δ Θ d) :
    (terms : Operands sig Γ d slots) → (terms.rename names).subst env = terms.subst (env.renameSource names)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.subst, Operands.rename, body.subst_rename (liftNames names slot.binders) (env.forSlot slot),
      rest.subst_rename names env, ← Environment.renameSource_slot]
end

private theorem Term.subst_weaken (term : Term sig Γ d A) (env : Environment sig Γ Δ d) :
    (term.rename (Δ := B :: Γ) Var.there).subst env.lift = (term.subst env).rename Var.there := by
  rw [Term.subst_rename, Term.rename_subst]
  rfl

def Environment.compose (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d) :
    Environment sig Γ Θ d := fun {_} name => (first name).subst next

private theorem Environment.compose_lift (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d) :
    (Environment.lift (A := A) (first.compose next) : Environment sig (A :: Γ) (A :: Θ) d) =
      (Environment.compose (Environment.lift (A := A) first) (Environment.lift (A := A) next) :
        Environment sig (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there prev => exact ((first prev).subst_weaken next).symm

private theorem Environment.compose_many (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d)
    (binders : List Ty) :
    (Environment.liftMany (first.compose next) binders : Environment sig (binders ++ Γ) (binders ++ Θ) d) =
      (Environment.compose (first.liftMany binders) (next.liftMany binders) :
        Environment sig (binders ++ Γ) (binders ++ Θ) d) := by
  induction binders with
  | nil => rfl
  | cons _ rest ih => simp only [Environment.liftMany, ih, Environment.compose_lift]

private theorem Environment.compose_slot (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d)
    (slot : Slot) :
    (Environment.forSlot (first.compose next) slot :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) =
    (Environment.compose (first.forSlot slot) (next.forSlot slot) :
      Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) := by
  let sub := weakenCube d slot.dimensions
  have commute : (Environment.reindex (first.compose next) sub : Environment sig Γ Θ _) =
      (Environment.compose (first.reindex sub) (next.reindex sub) : Environment sig Γ Θ (d + slot.dimensions)) := by
    funext T name
    exact (first name).reindex_subst next sub
  change (Environment.liftMany (Environment.reindex (first.compose next) sub) slot.binders :
    Environment sig (slot.binders ++ Γ) (slot.binders ++ Θ) (d + slot.dimensions)) = _
  rw [commute]
  exact Environment.compose_many (first.reindex sub) (next.reindex sub) slot.binders

mutual
theorem Term.subst_comp (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d) :
    (term : Term sig Γ d A) → (term.subst first).subst next = term.subst (first.compose next)
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, body.subst_comp first.lift next.lift, ← Environment.compose_lift]
  | .app fn arg => by simp only [Term.subst, fn.subst_comp first next, arg.subst_comp first next]
  | .cut arg body => by
    simp only [Term.subst, arg.subst_comp first next, body.subst_comp first.lift next.lift, ← Environment.compose_lift]
  | .native rule data terms => congrArg (Term.native rule data) (terms.subst_comp first next)

theorem Operands.subst_comp (first : Environment sig Γ Δ d) (next : Environment sig Δ Θ d) :
    (terms : Operands sig Γ d slots) → (terms.subst first).subst next = terms.subst (first.compose next)
  | .nil => rfl
  | .cons (slot := slot) body rest => by
    simp only [Operands.subst, body.subst_comp (first.forSlot slot) (next.forSlot slot), rest.subst_comp first next,
      ← Environment.compose_slot]
end

theorem beta_rename (body : Term sig (A :: Γ) d B) (arg : Term sig Γ d A) (names : Renaming Γ Δ) :
    (body.subst (Environment.single arg)).rename names =
      (body.rename names.lift).subst (Environment.single (arg.rename names)) := by
  rw [Term.rename_subst, Term.subst_rename]
  apply congrArg (fun env : Environment sig (A :: Γ) Δ d => body.subst env)
  funext T name
  cases name <;> rfl

theorem beta_subst (body : Term sig (A :: Γ) d B) (arg : Term sig Γ d A) (env : Environment sig Γ Δ d) :
    (body.subst (Environment.single arg)).subst env =
      (body.subst env.lift).subst (Environment.single (arg.subst env)) := by
  rw [Term.subst_comp, Term.subst_comp]
  apply congrArg (fun entries : Environment sig (A :: Γ) Δ d => body.subst entries)
  funext T name
  cases name with
  | here => rfl
  | there prev =>
    change env prev = ((env prev).rename Var.there).subst (Environment.single (arg.subst env))
    rw [Term.subst_rename]
    exact (env prev).subst_identity.symm

theorem beta_reindex (body : Term sig (A :: Γ) d B) (arg : Term sig Γ d A) (sub : CubeSub d e) :
    (body.subst (Environment.single arg)).reindex sub =
      (body.reindex sub).subst (Environment.single (arg.reindex sub)) := by
  rw [Term.reindex_subst]
  apply congrArg (fun env : Environment sig (A :: Γ) Γ e => (body.reindex sub).subst env)
  funext T name
  cases name <;> rfl

mutual
/-- Parallel head reduction may contract a present beta redex or cut
after its argument and body have both taken a parallel step. -/
inductive Parallel (sig : Signature) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Term sig Γ d A → Term sig Γ d A → Prop
  | var (name : Var Γ A) : Parallel sig (.var name : Term sig Γ d A) (.var name)
  | lam {left right : Term sig (A :: Γ) d B} :
      Parallel sig left right → Parallel sig (.lam left) (.lam right)
  | app {fn nextFn : Term sig Γ d (.arrow A B)} {arg nextArg : Term sig Γ d A} :
      Parallel sig fn nextFn → Parallel sig arg nextArg → Parallel sig (.app fn arg) (.app nextFn nextArg)
  | head {left right : Term sig (A :: Γ) d B} {arg nextArg : Term sig Γ d A} :
      Parallel sig left right → Parallel sig arg nextArg →
      Parallel sig (.app (.lam left) arg) (right.subst (Environment.single nextArg))
  | cut {left right : Term sig (A :: Γ) d B} {arg nextArg : Term sig Γ d A} :
      Parallel sig arg nextArg → Parallel sig left right →
      Parallel sig (.cut arg left) (.cut nextArg right)
  | principal {left right : Term sig (A :: Γ) d B} {arg nextArg : Term sig Γ d A} :
      Parallel sig arg nextArg → Parallel sig left right →
      Parallel sig (.cut arg left) (right.subst (Environment.single nextArg))
  | native (rule : sig.Rule) (data : sig.Data rule d) {left right : Operands sig Γ d (sig.slots rule)} :
      ParallelOperands sig left right → Parallel sig (.native rule data left) (.native rule data right)

inductive ParallelOperands (sig : Signature) : {Γ : List Ty} → {d : Nat} → {slots : List Slot} →
    Operands sig Γ d slots → Operands sig Γ d slots → Prop
  | nil (Γ : List Ty) (d : Nat) : ParallelOperands sig (.nil : Operands sig Γ d []) .nil
  | cons {slot : Slot} {before after : Term sig (slot.binders ++ Γ) (d + slot.dimensions) slot.rank}
      {left right : Operands sig Γ d slots} :
      Parallel sig before after → ParallelOperands sig left right →
      ParallelOperands sig (.cons (slot := slot) before left) (.cons after right)
end

mutual
theorem Parallel.refl : (term : Term sig Γ d A) → Parallel sig term term
  | .var name => .var name
  | .lam body => .lam (Parallel.refl body)
  | .app fn arg => .app (Parallel.refl fn) (Parallel.refl arg)
  | .cut arg body => .cut (Parallel.refl arg) (Parallel.refl body)
  | .native rule data terms => .native rule data (ParallelOperands.refl terms)

theorem ParallelOperands.refl : (terms : Operands sig Γ d slots) → ParallelOperands sig terms terms
  | .nil => .nil _ _
  | .cons body rest => .cons (Parallel.refl body) (ParallelOperands.refl rest)
end

mutual
theorem Parallel.rename (names : Renaming Γ Δ) : {left right : Term sig Γ d A} →
    Parallel sig left right → Parallel sig (left.rename names) (right.rename names)
  | _, _, .var name => .var (names name)
  | _, _, .lam body => .lam (Parallel.rename names.lift body)
  | _, _, .app fn arg => .app (Parallel.rename names fn) (Parallel.rename names arg)
  | _, _, .head body arg => by
    rw [beta_rename]
    exact .head (Parallel.rename names.lift body) (Parallel.rename names arg)
  | _, _, .cut arg body => .cut (Parallel.rename names arg) (Parallel.rename names.lift body)
  | _, _, .principal arg body => by
    rw [beta_rename]
    exact .principal (Parallel.rename names arg) (Parallel.rename names.lift body)
  | _, _, .native rule data operands => .native rule data (ParallelOperands.rename names operands)

theorem ParallelOperands.rename (names : Renaming Γ Δ) : {slots : List Slot} → {left right : Operands sig Γ d slots} →
    ParallelOperands sig left right → ParallelOperands sig (left.rename names) (right.rename names)
  | _, _, _, .nil _ _ => .nil _ _
  | _, _, _, .cons (slot := slot) body tail =>
    .cons (Parallel.rename (liftNames names slot.binders) body) (ParallelOperands.rename names tail)
end

mutual
theorem Parallel.reindex (sub : CubeSub d e) : {left right : Term sig Γ d A} →
    Parallel sig left right → Parallel sig (left.reindex sub) (right.reindex sub)
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (Parallel.reindex sub body)
  | _, _, .app fn arg => .app (Parallel.reindex sub fn) (Parallel.reindex sub arg)
  | _, _, .head body arg => by
    rw [beta_reindex]
    exact .head (Parallel.reindex sub body) (Parallel.reindex sub arg)
  | _, _, .cut arg body => .cut (Parallel.reindex sub arg) (Parallel.reindex sub body)
  | _, _, .principal arg body => by
    rw [beta_reindex]
    exact .principal (Parallel.reindex sub arg) (Parallel.reindex sub body)
  | _, _, .native rule data operands =>
    .native rule (sig.restrict data sub) (ParallelOperands.reindex sub operands)

theorem ParallelOperands.reindex (sub : CubeSub d e) : {slots : List Slot} → {left right : Operands sig Γ d slots} →
    ParallelOperands sig left right → ParallelOperands sig (left.reindex sub) (right.reindex sub)
  | _, _, _, .nil _ _ => .nil _ _
  | _, _, _, .cons (slot := slot) body tail =>
    .cons (Parallel.reindex (liftCube sub slot.dimensions) body) (ParallelOperands.reindex sub tail)
end

def Environment.Parallel (left right : Environment sig Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), RankedNativeBeta.Parallel sig (left name) (right name)

private theorem Environment.Parallel.lift {left right : Environment sig Γ Δ d}
    (move : Environment.Parallel left right) :
    Environment.Parallel (Environment.lift (A := A) left) (Environment.lift (A := A) right) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there prev => exact Parallel.rename Var.there (move prev)

private theorem Environment.Parallel.liftMany {left right : Environment sig Γ Δ d} (move : Environment.Parallel left right)
    (binders : List Ty) :
    Environment.Parallel (left.liftMany binders) (right.liftMany binders) := by
  induction binders with
  | nil => exact move
  | cons _ _ ih => exact Environment.Parallel.lift ih

private theorem Environment.Parallel.forSlot {left right : Environment sig Γ Δ d} (move : Environment.Parallel left right)
    (slot : Slot) :
    Environment.Parallel (left.forSlot slot) (right.forSlot slot) :=
  Environment.Parallel.liftMany (left := left.reindex (weakenCube d slot.dimensions))
    (right := right.reindex (weakenCube d slot.dimensions))
    (fun name => RankedNativeBeta.Parallel.reindex _ (move name)) slot.binders

private theorem Environment.Parallel.single {left right : Term sig Γ d A}
    (move : RankedNativeBeta.Parallel sig left right) :
    Environment.Parallel (Environment.single left) (Environment.single right) := by
  intro T name
  cases name with
  | here => exact move
  | there prev => exact .var prev

mutual
/-- Reduction is preserved when simultaneously replacing every ordinary
variable by a pair of parallel operands, including under mixed binders. -/
theorem Parallel.subst (first next : Environment sig Γ Δ d) (assigned : Environment.Parallel first next) :
    {left right : Term sig Γ d A} → Parallel sig left right → Parallel sig (left.subst first) (right.subst next)
  | _, _, .var name => assigned name
  | _, _, .lam body => .lam (Parallel.subst first.lift next.lift (Environment.Parallel.lift assigned) body)
  | _, _, .app fn arg => .app (Parallel.subst first next assigned fn) (Parallel.subst first next assigned arg)
  | _, _, .head body arg => by
    rw [beta_subst]
    exact .head (Parallel.subst first.lift next.lift (Environment.Parallel.lift assigned) body)
      (Parallel.subst first next assigned arg)
  | _, _, .cut arg body => .cut (Parallel.subst first next assigned arg)
    (Parallel.subst first.lift next.lift (Environment.Parallel.lift assigned) body)
  | _, _, .principal arg body => by
    rw [beta_subst]
    exact .principal (Parallel.subst first next assigned arg)
      (Parallel.subst first.lift next.lift (Environment.Parallel.lift assigned) body)
  | _, _, .native rule data operands => .native rule data (ParallelOperands.subst first next assigned operands)

theorem ParallelOperands.subst (first next : Environment sig Γ Δ d) (assigned : Environment.Parallel first next) :
    {slots : List Slot} → {left right : Operands sig Γ d slots} → ParallelOperands sig left right →
      ParallelOperands sig (left.subst first) (right.subst next)
  | _, _, _, .nil _ _ => .nil _ _
  | _, _, _, .cons (slot := slot) body tail => .cons
    (Parallel.subst (first.forSlot slot) (next.forSlot slot) (Environment.Parallel.forSlot assigned slot) body)
    (ParallelOperands.subst first next assigned tail)
end

def Term.lamTag : Term sig Γ d A → Bool
  | .lam _ => true
  | _ => false

theorem Term.lam_of_tag (fn : Term sig Γ d (.arrow A B)) (active : fn.lamTag = true) :
    ∃ body, fn = .lam body := by
  unfold Term.lamTag at active
  split at active
  · rename_i rank written
    obtain ⟨rfl, rfl⟩ := Ty.arrow.inj rank
    exact ⟨_, eq_of_heq written⟩
  all_goals contradiction

def contractDeveloped (fn : Term sig Γ d (.arrow A B)) (arg : Term sig Γ d A) : Term sig Γ d B :=
  match fn with
  | .lam body => body.subst (Environment.single arg)
  | _ => .app fn arg

mutual
/-- Develop only redexes already present at the input. This includes
explicit cuts and every ordinary/dimensional operand binder. -/
def Term.develop : Term sig Γ d A → Term sig Γ d A
  | .var name => .var name
  | .lam body => .lam body.develop
  | .app fn arg => if fn.lamTag then contractDeveloped fn.develop arg.develop else .app fn.develop arg.develop
  | .cut arg body => body.develop.subst (Environment.single arg.develop)
  | .native rule data operands => .native rule data operands.develop

def Operands.develop : Operands sig Γ d slots → Operands sig Γ d slots
  | .nil => .nil
  | .cons body remaining => .cons body.develop remaining.develop
end

private theorem develop_app_of_no_head (fn : Term sig Γ d (.arrow A B)) (arg : Term sig Γ d A)
    (stable : ¬ ∃ body, fn = .lam body) :
    (Term.app fn arg).develop = .app fn.develop arg.develop := by
  have off : ¬ fn.lamTag = true := fun active => stable (fn.lam_of_tag active)
  simp only [Term.develop, ite_eq_right off]

private abbrev Packed (sig : Signature) (Γ : List Ty) (d : Nat) := Σ A, Term sig Γ d A

/-- Inversion is phrased using the packed indexed syntax. This keeps
the rank of a rigid native result from obscuring its head constructor. -/
private theorem Parallel.lam_inv_packed {left right : Term sig Γ d C} (move : Parallel sig left right) :
    ∀ {A B} (body : Term sig (A :: Γ) d B),
      (⟨C, left⟩ : Packed sig Γ d) = ⟨.arrow A B, .lam body⟩ →
      ∃ result : Term sig (A :: Γ) d B,
        (⟨C, right⟩ : Packed sig Γ d) = ⟨.arrow A B, .lam result⟩ ∧ Parallel sig body result := by
  cases move with
  | lam step =>
    intro A B body written
    obtain ⟨rfl, rfl⟩ := Ty.arrow.inj (congrArg Sigma.fst written)
    have same := eq_of_heq (Sigma.mk.inj written).2
    obtain rfl := Term.lam.inj same
    exact ⟨_, rfl, step⟩
  | _ =>
    intro A B body impossible
    exact Bool.noConfusion (congrArg (fun term : Packed sig Γ d => term.2.lamTag) impossible)

private theorem Parallel.lam_inv {body : Term sig (A :: Γ) d B} {result : Term sig Γ d (.arrow A B)}
    (move : Parallel sig (.lam body) result) :
    ∃ developed, result = .lam developed ∧ Parallel sig body developed := by
  obtain ⟨developed, shape, inner⟩ := move.lam_inv_packed body rfl
  exact ⟨developed, eq_of_heq (Sigma.mk.inj shape).2, inner⟩

mutual
theorem Parallel.to_development : {source result : Term sig Γ d A} → Parallel sig source result →
    Parallel sig result source.develop
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (Parallel.to_development body)
  | _, _, .app (fn := fn) (arg := arg) first next => by
    by_cases head : ∃ body, fn = .lam body
    · obtain ⟨body, rfl⟩ := head
      obtain ⟨developed, rfl, move⟩ := first.lam_inv
      exact .head (Parallel.to_development move) (Parallel.to_development next)
    · rw [develop_app_of_no_head fn arg head]
      exact .app (Parallel.to_development first) (Parallel.to_development next)
  | _, _, .head body arg =>
    Parallel.subst _ _ (Environment.Parallel.single (Parallel.to_development arg)) (Parallel.to_development body)
  | _, _, .cut arg body => .principal (Parallel.to_development arg) (Parallel.to_development body)
  | _, _, .principal arg body =>
    Parallel.subst _ _ (Environment.Parallel.single (Parallel.to_development arg)) (Parallel.to_development body)
  | _, _, .native rule data operands => .native rule data (ParallelOperands.to_development operands)

theorem ParallelOperands.to_development : {slots : List Slot} → {source result : Operands sig Γ d slots} →
    ParallelOperands sig source result → ParallelOperands sig result source.develop
  | _, _, _, .nil _ _ => .nil _ _
  | _, _, _, .cons body tail => .cons (Parallel.to_development body) (ParallelOperands.to_development tail)
end

/-- The common parallel successor is the full development of the
source, even across a peak between a head cut and an operand step. -/
theorem Parallel.diamond {source left right : Term sig Γ d A} (toLeft : Parallel sig source left)
    (toRight : Parallel sig source right) :
    ∃ joined, Parallel sig left joined ∧ Parallel sig right joined :=
  ⟨source.develop, toLeft.to_development, toRight.to_development⟩

mutual
theorem Step.parallel : {left right : Term sig Γ d A} → Step sig left right → Parallel sig left right
  | _, _, .beta arg body => .head (Parallel.refl body) (Parallel.refl arg)
  | _, _, .principal arg body => .principal (Parallel.refl arg) (Parallel.refl body)
  | _, _, .lam moved => .lam (Step.parallel moved)
  | _, _, .fn arg moved => .app (Step.parallel moved) (Parallel.refl arg)
  | _, _, .arg fn moved => .app (Parallel.refl fn) (Step.parallel moved)
  | _, _, .cutArg body moved => .cut (Step.parallel moved) (Parallel.refl body)
  | _, _, .cutBody arg moved => .cut (Parallel.refl arg) (Step.parallel moved)
  | _, _, .native rule data operands => .native rule data (OperandStep.parallel operands)

theorem OperandStep.parallel : {slots : List Slot} → {left right : Operands sig Γ d slots} →
    OperandStep sig left right → ParallelOperands sig left right
  | _, _, _, .first tail moved => .cons (Step.parallel moved) (ParallelOperands.refl tail)
  | _, _, _, .rest body tail => .cons (Parallel.refl body) (OperandStep.parallel tail)
end

abbrev Steps {sig : Signature} {Γ : List Ty} {d : Nat} {A : Ty} :
    Term sig Γ d A → Term sig Γ d A → Prop := ReductionPath (Step sig)

private abbrev OperandSteps {sig : Signature} {Γ : List Ty} {d : Nat} {slots : List Slot} :
    Operands sig Γ d slots → Operands sig Γ d slots → Prop := ReductionPath (OperandStep sig)

private theorem Steps.lam {left right : Term sig (A :: Γ) d B} (steps : Steps left right) :
    Steps (.lam left) (.lam right) := steps.lift Term.lam (fun move => .single (.lam move))

private theorem Steps.app {fn nextFn : Term sig Γ d (.arrow A B)} {arg nextArg : Term sig Γ d A}
    (functions : Steps fn nextFn) (arguments : Steps arg nextArg) :
    Steps (.app fn arg) (.app nextFn nextArg) :=
  (functions.lift (fun term => Term.app term arg) (fun move => .single (.fn arg move))).trans
    (arguments.lift (Term.app nextFn) (fun move => .single (.arg nextFn move)))

private theorem Steps.cut {arg nextArg : Term sig Γ d A} {left right : Term sig (A :: Γ) d B}
    (arguments : Steps arg nextArg) (bodies : Steps left right) :
    Steps (.cut arg left) (.cut nextArg right) :=
  (arguments.lift (fun term => Term.cut term left) (fun move => .single (.cutArg left move))).trans
    (bodies.lift (Term.cut nextArg) (fun move => .single (.cutBody nextArg move)))

mutual
/-- A parallel round serializes into manifest single-step reductions
under the same source operator, retaining its original data. -/
theorem Parallel.steps : {left right : Term sig Γ d A} → Parallel sig left right → Steps left right
  | _, _, .var _ => .refl _
  | _, _, .lam body => (Parallel.steps body).lam
  | _, _, .app fn arg => (Parallel.steps fn).app (Parallel.steps arg)
  | _, _, .head body arg =>
    ((Parallel.steps body).lam.app (Parallel.steps arg)).trans (.single (.beta _ _))
  | _, _, .cut arg body => (Parallel.steps arg).cut (Parallel.steps body)
  | _, _, .principal arg body => ((Parallel.steps arg).cut (Parallel.steps body)).trans (.single (.principal _ _))
  | _, _, .native rule data operands =>
    (ParallelOperands.steps operands).lift (Term.native rule data) (fun step => .single (.native rule data step))

private theorem ParallelOperands.steps : {slots : List Slot} → {left right : Operands sig Γ d slots} →
    ParallelOperands sig left right → OperandSteps left right
  | _, _, _, .nil _ _ => .refl _
  | _, _, _, .cons (before := before) (after := after) (left := left) body tail =>
    ((Parallel.steps body).lift (fun term => Operands.cons term left) (fun move => .single (.first left move))).trans
      ((ParallelOperands.steps tail).lift (Operands.cons after) (fun move => .single (.rest after move)))
end

theorem Steps.confluent {source left right : Term sig Γ d A}
    (toLeft : Steps source left) (toRight : Steps source right) :
    ∃ joined, Steps left joined ∧ Steps right joined := by
  have first := toLeft.lift id (fun move => ReductionPath.single (Step.parallel move))
  have next := toRight.lift id (fun move => ReductionPath.single (Step.parallel move))
  obtain ⟨joined, leftPath, rightPath⟩ := ReductionPath.confluent Parallel.diamond first next
  exact ⟨joined, leftPath.lift id Parallel.steps, rightPath.lift id Parallel.steps⟩

private theorem Steps.from_terminal {left right : Term sig Γ d A}
    (steps : Steps left right) (terminal : ∀ out, ¬ Step sig left out) : left = right := by
  cases steps with
  | refl => rfl
  | more moved _ => exact (terminal _ moved).elim

theorem Term.normal_unique {term normal : Term sig Γ d A} (steps : Steps term normal)
    (terminal : ∀ out, ¬ Step sig normal out) : normal = term.normalize.normal := by
  obtain ⟨_, one, next⟩ := steps.confluent term.normalize.path
  exact (one.from_terminal terminal).trans (next.from_terminal term.normalize.terminal).symm

/-- Joinability is now a complete invariant of the selected cut-free
syntax, with no erasure of native rule data in this statement. -/
theorem joinable_iff_normal_eq (left right : Term sig Γ d A) :
    (∃ joint, Steps left joint ∧ Steps right joint) ↔ left.normalize.normal = right.normalize.normal := by
  constructor
  · rintro ⟨joint, fromLeft, fromRight⟩
    exact (Term.normal_unique (fromLeft.trans joint.normalize.path) joint.normalize.terminal).symm.trans
      (Term.normal_unique (fromRight.trans joint.normalize.path) joint.normalize.terminal)
  · intro same
    exact ⟨left.normalize.normal, left.normalize.path, same.symm ▸ right.normalize.path⟩

theorem Steps.normal_eq {left right : Term sig Γ d A} (path : Steps left right) :
    left.normalize.normal = right.normalize.normal :=
  (joinable_iff_normal_eq left right).mp ⟨right, path, .refl _⟩

theorem Steps.reindex {left right : Term sig Γ d A} (path : Steps left right) (sub : CubeSub d e) :
    Steps (left.reindex sub) (right.reindex sub) :=
  path.lift (Term.reindex sub) (fun move => .single (Step.reindex sub move))

theorem Steps.subst {left right : Term sig Γ d A} (path : Steps left right)
    (entries : Environment sig Γ Δ d) :
    Steps (left.subst entries) (right.subst entries) :=
  path.lift (Term.subst entries) (fun move =>
    (Parallel.subst entries entries (fun name => Parallel.refl (entries name)) move.parallel).steps)

/-- Substitution can expose fresh redexes. Rechecking after substitution
identifies the result of using the previously normalized body with the
result of substituting in the original body. -/
theorem Term.normal_subst (term : Term sig Γ d A) (entries : Environment sig Γ Δ d) :
    (term.normalize.normal.subst entries).normalize.normal =
      (term.subst entries).normalize.normal :=
  (Steps.normal_eq (Steps.subst term.normalize.path entries)).symm

theorem Term.normal_mixed (term : Term sig Γ d A) (entries : Environment sig Γ Δ d) (sub : CubeSub d e) :
    ((term.reindex sub).normalize.normal.subst (entries.reindex sub)).normalize.normal =
      (term.subst entries).normalize.normal.reindex sub := by
  rw [(term.reindex sub).normal_subst, ← Term.reindex_subst]
  exact (term.subst entries).normalize_reindex sub

abbrev Conversion {sig : Signature} {Γ : List Ty} {d : Nat} {A : Ty} :
    Term sig Γ d A → Term sig Γ d A → Prop :=
  ReductionPath (fun left right => Step sig left right ∨ Step sig right left)

private theorem Steps.forward_conversion {left right : Term sig Γ d A} (path : Steps left right) :
    Conversion left right :=
  path.lift id (fun step => .single (.inl step))

private theorem Steps.backward_conversion {left right : Term sig Γ d A} (path : Steps left right) :
    Conversion right left := by
  induction path with
  | refl => exact .refl _
  | more move _ tail => exact tail.trans (.single (.inr move))

/-- The symmetric contextual equations generated by the ranked beta
and cut rules agree exactly with literal equality of computed forms. -/
theorem conversion_iff_normal_eq (left right : Term sig Γ d A) :
    Conversion left right ↔ left.normalize.normal = right.normalize.normal := by
  constructor
  · intro conversion
    induction conversion with
    | refl => rfl
    | more move _ tail =>
      rcases move with forwards | backwards
      · exact (Steps.normal_eq (.single forwards)).trans tail
      · exact (Steps.normal_eq (.single backwards)).symm.trans tail
  · intro same
    exact (Steps.forward_conversion left.normalize.path).trans
      (same ▸ Steps.backward_conversion right.normalize.path)

end NatCubical.RankedNativeBeta
