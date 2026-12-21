import CubicalRankedPathWallsTermination
import CubicalContextualMixedPeaks

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath ReductionJoin)
open NatCubical.Glue.Sections
open FibreAxes (specialize)

variable {rank : Shape}

private def namesThen (first : Renaming Γ Δ) (next : Renaming Δ Θ) : Renaming Γ Θ :=
  fun {_} name => next (first name)

private theorem namesThen_lift (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (namesThen (Renaming.lift (A := A) first) (Renaming.lift next) : Renaming (A :: Γ) (A :: Θ)) =
      (Renaming.lift (namesThen first next) : Renaming (A :: Γ) (A :: Θ)) := by
  funext T name
  cases name <;> rfl

mutual
theorem Term.rename_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (term : Term rank Γ d A) → (term.rename first).rename next = term.rename (namesThen first next)
  | .var _ => rfl
  | .lam body => by simp only [Term.rename, body.rename_comp first.lift next.lift, namesThen_lift]
  | .app fn arg => by simp only [Term.rename, fn.rename_comp first next, arg.rename_comp first next]
  | .cut arg body => by
    simp only [Term.rename, arg.rename_comp first next, body.rename_comp first.lift next.lift, namesThen_lift]
  | .pathLam b => congrArg Term.pathLam (b.rename_comp first next)
  | .pathApp p i => congrArg (fun q => Term.pathApp q i) (p.rename_comp first next)
  | .box bottom sides => by simp only [Term.rename, bottom.rename_comp first next, sides.rename_comp first next]

theorem Walls.rename_comp (first : Renaming Γ Δ) (next : Renaming Δ Θ) :
    (walls : Walls rank Γ d) → (walls.rename first).rename next = walls.rename (namesThen first next)
  | .nil => rfl
  | .cons _ wall tail => by simp only [Walls.rename, wall.rename_comp first next, tail.rename_comp first next]
end

def Environment.identity : Environment rank Γ Γ d := fun {_} name => .var name

private theorem identity_lift :
    (Environment.lift (A := A) (Environment.identity : Environment rank Γ Γ d) : Environment rank (A :: Γ) (A :: Γ) d) =
      (Environment.identity : Environment rank (A :: Γ) (A :: Γ) d) := by
  funext T name
  cases name <;> rfl

private theorem identity_reindex (sub : CubeSub d e) :
    (Environment.reindex (Environment.identity : Environment rank Γ Γ d) sub : Environment rank Γ Γ e) =
      (Environment.identity : Environment rank Γ Γ e) := rfl

mutual
theorem Term.subst_identity : (term : Term rank Γ d A) → term.subst Environment.identity = term
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, identity_lift, body.subst_identity]
  | .app fn arg => by simp only [Term.subst, fn.subst_identity, arg.subst_identity]
  | .cut arg body => by simp only [Term.subst, identity_lift, arg.subst_identity, body.subst_identity]
  | .pathLam b => by simp only [Term.subst, identity_reindex, b.subst_identity]
  | .pathApp p _ => by simp only [Term.subst, p.subst_identity]
  | .box bottom sides => by simp only [Term.subst, bottom.subst_identity, sides.subst_identity]

theorem Walls.subst_identity : (walls : Walls rank Γ d) → walls.subst Environment.identity = walls
  | .nil => rfl
  | .cons _ wall tail => by
    change Walls.cons _ (wall.subst Environment.identity) (tail.subst Environment.identity) = _
    rw [wall.subst_identity, tail.subst_identity]
end

private def targetRename (env : Environment rank Γ Δ d) (names : Renaming Δ Θ) :
    Environment rank Γ Θ d := fun {_} name => (env name).rename names

private def sourceRename (names : Renaming Γ Δ) (env : Environment rank Δ Θ d) :
    Environment rank Γ Θ d := fun {_} name => env (names name)

private theorem targetRename_lift (env : Environment rank Γ Δ d) (names : Renaming Δ Θ) :
    (Environment.lift (A := A) (targetRename env names) : Environment rank (A :: Γ) (A :: Θ) d) =
      (targetRename (Environment.lift (A := A) env) names.lift : Environment rank (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there old =>
    change ((env old).rename names).rename Var.there = ((env old).rename Var.there).rename names.lift
    rw [Term.rename_comp, Term.rename_comp]
    rfl

private theorem sourceRename_lift (names : Renaming Γ Δ) (env : Environment rank Δ Θ d) :
    (Environment.lift (A := A) (sourceRename names env) : Environment rank (A :: Γ) (A :: Θ) d) =
      (sourceRename (Renaming.lift (A := A) names) env.lift : Environment rank (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name <;> rfl

private theorem targetRename_reindex (env : Environment rank Γ Δ d) (names : Renaming Δ Θ) (sub : CubeSub d e) :
    (Environment.reindex (targetRename env names) sub : Environment rank Γ Θ e) =
      (targetRename (env.reindex sub) names : Environment rank Γ Θ e) := by
  funext T name
  exact (env name).reindex_rename names sub

mutual
theorem Term.rename_subst (env : Environment rank Γ Δ d) (names : Renaming Δ Θ) :
    (term : Term rank Γ d A) → (term.subst env).rename names = term.subst (targetRename env names)
  | .var _ => rfl
  | .lam body => by
    simp only [Term.subst, Term.rename, body.rename_subst env.lift names.lift, ← targetRename_lift]
  | .app fn arg => by simp only [Term.subst, Term.rename, fn.rename_subst env names, arg.rename_subst env names]
  | .cut arg body => by
    simp only [Term.subst, Term.rename, arg.rename_subst env names, body.rename_subst env.lift names.lift, ← targetRename_lift]
  | .pathLam b => by
    simp only [Term.subst, Term.rename, b.rename_subst (env.reindex CubeSub.weaken) names, targetRename_reindex]
  | .pathApp p _ => by simp only [Term.subst, Term.rename, p.rename_subst env names]
  | .box bottom sides => by simp only [Term.subst, Term.rename, bottom.rename_subst env names, sides.rename_subst env names]

theorem Walls.rename_subst (env : Environment rank Γ Δ d) (names : Renaming Δ Θ) :
    (walls : Walls rank Γ d) → (walls.subst env).rename names = walls.subst (targetRename env names)
  | .nil => rfl
  | .cons _ wall tail => by
    simp only [Walls.subst, Walls.rename, wall.rename_subst (env.reindex CubeSub.weaken) names,
      tail.rename_subst env names, targetRename_reindex]
end

mutual
theorem Term.subst_rename (names : Renaming Γ Δ) (env : Environment rank Δ Θ d) :
    (term : Term rank Γ d A) → (term.rename names).subst env = term.subst (sourceRename names env)
  | .var _ => rfl
  | .lam body => by
    simp only [Term.subst, Term.rename, body.subst_rename names.lift env.lift, ← sourceRename_lift]
  | .app fn arg => by simp only [Term.subst, Term.rename, fn.subst_rename names env, arg.subst_rename names env]
  | .cut arg body => by
    simp only [Term.subst, Term.rename, arg.subst_rename names env, body.subst_rename names.lift env.lift, ← sourceRename_lift]
  | .pathLam b => by
    simp only [Term.subst, Term.rename, b.subst_rename names (env.reindex CubeSub.weaken)]
    rfl
  | .pathApp p _ => by simp only [Term.subst, Term.rename, p.subst_rename names env]
  | .box bottom sides => by simp only [Term.subst, Term.rename, bottom.subst_rename names env, sides.subst_rename names env]

theorem Walls.subst_rename (names : Renaming Γ Δ) (env : Environment rank Δ Θ d) :
    (walls : Walls rank Γ d) → (walls.rename names).subst env = walls.subst (sourceRename names env)
  | .nil => rfl
  | .cons _ wall tail => by
    simp only [Walls.subst, Walls.rename, wall.subst_rename names (env.reindex CubeSub.weaken),
      tail.subst_rename names env]
    rfl
end

private theorem subst_weaken (term : Term rank Γ d A) (env : Environment rank Γ Δ d) :
    (term.rename (Δ := B :: Γ) Var.there).subst env.lift = (term.subst env).rename Var.there := by
  rw [Term.subst_rename, Term.rename_subst]
  rfl

def Environment.compose (first : Environment rank Γ Δ d) (next : Environment rank Δ Θ d) :
    Environment rank Γ Θ d :=
  fun {_} name => (first name).subst next

private theorem compose_lift (first : Environment rank Γ Δ d) (next : Environment rank Δ Θ d) :
    (Environment.lift (A := A) (first.compose next) : Environment rank (A :: Γ) (A :: Θ) d) =
      (Environment.compose (Environment.lift (A := A) first) (Environment.lift (A := A) next) :
        Environment rank (A :: Γ) (A :: Θ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (subst_weaken (first old) next).symm

private theorem compose_reindex (first : Environment rank Γ Δ d) (next : Environment rank Δ Θ d)
    (sub : CubeSub d e) :
    (Environment.reindex (first.compose next) sub : Environment rank Γ Θ e) =
      (Environment.compose (first.reindex sub) (next.reindex sub) : Environment rank Γ Θ e) := by
  funext T name
  exact (first name).reindex_subst next sub

mutual
theorem Term.subst_comp (first : Environment rank Γ Δ d) (next : Environment rank Δ Θ d) :
    (term : Term rank Γ d A) → (term.subst first).subst next = term.subst (first.compose next)
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, body.subst_comp first.lift next.lift, ← compose_lift]
  | .app fn arg => by simp only [Term.subst, fn.subst_comp first next, arg.subst_comp first next]
  | .cut arg body => by
    simp only [Term.subst, arg.subst_comp first next, body.subst_comp first.lift next.lift, ← compose_lift]
  | .pathLam b => by
    simp only [Term.subst, b.subst_comp (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken), compose_reindex]
  | .pathApp p _ => by simp only [Term.subst, p.subst_comp first next]
  | .box bottom sides => by simp only [Term.subst, bottom.subst_comp first next, sides.subst_comp first next]

theorem Walls.subst_comp (first : Environment rank Γ Δ d) (next : Environment rank Δ Θ d) :
    (walls : Walls rank Γ d) → (walls.subst first).subst next = walls.subst (first.compose next)
  | .nil => rfl
  | .cons _ wall tail => by
    simp only [Walls.subst, wall.subst_comp (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken),
      tail.subst_comp first next, compose_reindex]
end

theorem beta_rename (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A) (names : Renaming Γ Δ) :
    (body.subst (Environment.single arg)).rename names =
      (body.rename names.lift).subst (Environment.single (arg.rename names)) := by
  rw [Term.rename_subst, Term.subst_rename]
  apply congrArg (fun env : Environment rank (A :: Γ) Δ d => body.subst env)
  funext T name
  cases name <;> rfl

theorem beta_subst (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A)
    (env : Environment rank Γ Δ d) :
    (body.subst (Environment.single arg)).subst env =
      (body.subst env.lift).subst (Environment.single (arg.subst env)) := by
  rw [Term.subst_comp, Term.subst_comp]
  apply congrArg (fun entries : Environment rank (A :: Γ) Δ d => body.subst entries)
  funext T name
  cases name with
  | here => rfl
  | there old =>
    change env old = ((env old).rename Var.there).subst (Environment.single (arg.subst env))
    rw [Term.subst_rename]
    exact (env old).subst_identity.symm

/-- Endpoint specialization sees each ordinary replacement weakened
over the wall dimension and then restricted back to its original cube. -/
theorem upper_subst (wall : Term rank Γ (d+1) rank) (env : Environment rank Γ Δ d) :
    (wall.reindex (CubeSub.close true)).subst env =
      (wall.subst (env.reindex CubeSub.weaken)).reindex (CubeSub.close true) := by
  rw [Term.reindex_subst]
  apply congrArg (fun entries : Environment rank Γ Δ d => (wall.reindex (CubeSub.close true)).subst entries)
  funext T name
  change env name = ((env name).reindex CubeSub.weaken).reindex (CubeSub.close true)
  rw [Term.reindex_comp, show (CubeSub.weaken : CubeSub d (d+1)).thenDo (CubeSub.close true) = CubeSub.identity from rfl,
    Term.reindex_identity]

theorem Active.rename (names : Renaming Γ Δ) {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) : Active rank (walls.rename names) (side.rename names) := by
  induction active with
  | here guard wall rest face => exact .here guard (wall.rename names) (rest.rename names) face
  | there guard wall _ ih => exact .there guard (wall.rename names) (ih names)

theorem Active.subst (env : Environment rank Γ Δ d) {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) :
    Active rank (walls.subst env) (side.subst (env.reindex CubeSub.weaken)) := by
  induction active with
  | here guard wall rest face => exact .here guard (wall.subst (env.reindex CubeSub.weaken)) (rest.subst env) face
  | there guard wall _ ih => exact .there guard (wall.subst (env.reindex CubeSub.weaken)) (ih env)

mutual
theorem Step.rename (names : Renaming Γ Δ) : {first next : Term rank Γ d A} →
    Step rank first next → Step rank (first.rename names) (next.rename names)
  | _, _, .beta operand body => by rw [beta_rename]; exact .beta (operand.rename names) (body.rename names.lift)
  | _, _, .principal operand body => by rw [beta_rename]; exact .principal (operand.rename names) (body.rename names.lift)
  | _, _, .pathBeta body position => by
    rw [← Term.reindex_rename]
    exact .pathBeta (body.rename names) position
  | _, _, .pathLam move => .pathLam (Step.rename names move)
  | _, _, .pathApp position move => .pathApp position (Step.rename names move)
  | _, _, .lam move => .lam (Step.rename names.lift move)
  | _, _, .fn operand move => .fn (operand.rename names) (Step.rename names move)
  | _, _, .arg function move => .arg (function.rename names) (Step.rename names move)
  | _, _, .cutArg body move => .cutArg (body.rename names.lift) (Step.rename names move)
  | _, _, .cutBody operand move => .cutBody (operand.rename names) (Step.rename names.lift move)
  | _, _, .full bottom present => by
    rw [← Term.reindex_rename]
    exact .full (bottom.rename names) (present.rename names)
  | _, _, .cap sides move => .cap (sides.rename names) (Step.rename names move)
  | _, _, .walls bottom move => .walls (bottom.rename names) (WallStep.rename names move)

theorem WallStep.rename (names : Renaming Γ Δ) : {first next : Walls rank Γ d} →
    WallStep rank first next → WallStep rank (first.rename names) (next.rename names)
  | _, _, .head guard other move => .head guard (other.rename names) (Step.rename names move)
  | _, _, .tail guard side move => .tail guard (side.rename names) (WallStep.rename names move)
end

mutual
theorem Step.subst (env : Environment rank Γ Δ d) : {first next : Term rank Γ d A} →
    Step rank first next → Step rank (first.subst env) (next.subst env)
  | _, _, .beta operand body => by rw [beta_subst]; exact .beta (operand.subst env) (body.subst env.lift)
  | _, _, .principal operand body => by rw [beta_subst]; exact .principal (operand.subst env) (body.subst env.lift)
  | _, _, .pathBeta body position => by
    rw [specialize_subst]
    exact .pathBeta (body.subst (env.reindex CubeSub.weaken)) position
  | _, _, .pathLam move => .pathLam (Step.subst (env.reindex CubeSub.weaken) move)
  | _, _, .pathApp position move => .pathApp position (Step.subst env move)
  | _, _, .lam move => .lam (Step.subst env.lift move)
  | _, _, .fn operand move => .fn (operand.subst env) (Step.subst env move)
  | _, _, .arg function move => .arg (function.subst env) (Step.subst env move)
  | _, _, .cutArg body move => .cutArg (body.subst env.lift) (Step.subst env move)
  | _, _, .cutBody operand move => .cutBody (operand.subst env) (Step.subst env.lift move)
  | _, _, .full bottom present => by
    rw [upper_subst]
    exact .full (bottom.subst env) (present.subst env)
  | _, _, .cap sides move => .cap (sides.subst env) (Step.subst env move)
  | _, _, .walls bottom move => .walls (bottom.subst env) (WallStep.subst env move)

theorem WallStep.subst (env : Environment rank Γ Δ d) : {first next : Walls rank Γ d} →
    WallStep rank first next → WallStep rank (first.subst env) (next.subst env)
  | _, _, .head guard other move => .head guard (other.subst env) (Step.subst (env.reindex CubeSub.weaken) move)
  | _, _, .tail guard side move => .tail guard (side.subst (env.reindex CubeSub.weaken)) (WallStep.subst env move)
end

abbrev WallSteps {Γ : List Shape} {d : Nat} :
    Walls rank Γ d → Walls rank Γ d → Prop := ReductionPath (WallStep rank)

theorem Steps.reindex (sub : CubeSub d e) {first next : Term rank Γ d A}
    (path : Steps first next) : Steps (first.reindex sub) (next.reindex sub) :=
  path.lift (Term.reindex sub) (fun move => .single (Step.reindex sub move))

theorem Steps.rename (names : Renaming Γ Δ) {first next : Term rank Γ d A}
    (path : Steps first next) : Steps (first.rename names) (next.rename names) :=
  path.lift (Term.rename names) (fun move => .single (Step.rename names move))

theorem Steps.subst (env : Environment rank Γ Δ d) {first next : Term rank Γ d A}
    (path : Steps first next) : Steps (first.subst env) (next.subst env) :=
  path.lift (Term.subst env) (fun move => .single (Step.subst env move))

def Environment.Paths (first next : Environment rank Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), Steps (first name) (next name)

private theorem paths_lift {first next : Environment rank Γ Δ d} (paths : first.Paths next) :
    Environment.Paths (Environment.lift (A := A) first) (Environment.lift (A := A) next) := by
  intro T name
  cases name with
  | here => exact .refl _
  | there old => exact (paths old).rename Var.there

private theorem paths_reindex {first next : Environment rank Γ Δ d} (paths : first.Paths next) (sub : CubeSub d e) :
    Environment.Paths (first.reindex sub) (next.reindex sub) :=
  fun name => (paths name).reindex sub

private theorem paths_single {first next : Term rank Γ d A} (path : Steps first next) :
    Environment.Paths (Environment.single first) (Environment.single next) := by
  intro T name
  cases name with
  | here => exact path
  | there old => exact .refl (Term.var old)

private theorem Steps.lam {first next : Term rank (A :: Γ) d B} (path : Steps first next) :
    Steps (.lam first) (.lam next) := path.lift Term.lam (fun move => .single (.lam move))

private theorem Steps.app {fn nextFn : Term rank Γ d (.arrow A B)} {arg nextArg : Term rank Γ d A}
    (functions : Steps fn nextFn) (arguments : Steps arg nextArg) :
    Steps (.app fn arg) (.app nextFn nextArg) :=
  (functions.lift (fun term => Term.app term arg) (fun step => .single (.fn arg step))).trans
    (arguments.lift (Term.app nextFn) (fun step => .single (.arg nextFn step)))

private theorem Steps.cut {arg nextArg : Term rank Γ d A} {body nextBody : Term rank (A :: Γ) d B}
    (arguments : Steps arg nextArg) (bodies : Steps body nextBody) :
    Steps (.cut arg body) (.cut nextArg nextBody) :=
  (arguments.lift (fun term => Term.cut term body) (fun step => .single (.cutArg body step))).trans
    (bodies.lift (Term.cut nextArg) (fun step => .single (.cutBody nextArg step)))

theorem Steps.box {bottom nextBottom : Term rank Γ d rank} {sides nextSides : Walls rank Γ d}
    (caps : Steps bottom nextBottom) (walls : WallSteps sides nextSides) :
    Steps (.box bottom sides) (.box nextBottom nextSides) :=
  (caps.lift (fun term => Term.box term sides) (fun move => .single (.cap sides move))).trans
    (walls.lift (Term.box nextBottom) (fun move => .single (.walls nextBottom move)))

theorem WallSteps.cons (guard : Dimension d)
    {side nextSide : Term rank Γ (d+1) rank} {rest nextRest : Walls rank Γ d}
    (heads : Steps side nextSide) (tails : WallSteps rest nextRest) :
    WallSteps (.cons guard side rest) (.cons guard nextSide nextRest) :=
  (heads.lift (fun term => Walls.cons guard term rest) (fun step => .single (.head guard rest step))).trans
    (tails.lift (Walls.cons guard nextSide) (fun step => .single (.tail guard nextSide step)))

mutual
/-- Each occurrence of a replaced variable can reduce, including all
its copies in ordinary operands and dimension-bound whole walls. -/
theorem Term.subst_paths {first next : Environment rank Γ Δ d} (paths : first.Paths next) :
    (term : Term rank Γ d A) → Steps (term.subst first) (term.subst next)
  | .var name => paths name
  | .lam body => (body.subst_paths (paths_lift paths)).lam
  | .app fn arg => (fn.subst_paths paths).app (arg.subst_paths paths)
  | .cut arg body => (arg.subst_paths paths).cut (body.subst_paths (paths_lift paths))
  | .pathLam body => (body.subst_paths (paths_reindex paths CubeSub.weaken)).lift
      Term.pathLam (fun move => .single (.pathLam move))
  | .pathApp path position => (path.subst_paths paths).lift
      (fun p => Term.pathApp p position) (fun move => .single (.pathApp position move))
  | .box bottom walls => (bottom.subst_paths paths).box (walls.subst_paths paths)

theorem Walls.subst_paths {first next : Environment rank Γ Δ d} (paths : first.Paths next) :
    (walls : Walls rank Γ d) → WallSteps (walls.subst first) (walls.subst next)
  | .nil => .refl _
  | .cons guard side rest =>
    WallSteps.cons guard (side.subst_paths (paths_reindex paths CubeSub.weaken)) (rest.subst_paths paths)
end

theorem beta_argument_path (body : Term rank (A :: Γ) d B) {arg next : Term rank Γ d A}
    (argument : Steps arg next) :
    Steps (body.subst (Environment.single arg)) (body.subst (Environment.single next)) :=
  body.subst_paths (paths_single argument)

/-- A step in a wall list preserves the selected slot. If it was the
selected whole line that moved, the endpoint path is the restricted step. -/
theorem Active.transport {walls next : Walls rank Γ d} (changeWall : WallStep rank walls next) :
    {selected : Term rank Γ (d+1) rank} → Active rank walls selected →
    ∃ target, Active rank next target ∧ Steps selected target :=
  match changeWall with
  | .head guard rest moved => fun active => by
    cases active with
    | here _ _ _ face => exact ⟨_, .here guard _ rest face, .single moved⟩
    | there _ _ earlier => exact ⟨_, .there guard _ earlier, .refl _⟩
  | .tail guard side change => fun active => by
    cases active with
    | here _ _ _ face => exact ⟨_, .here guard _ _ face, .refl _⟩
    | there _ _ earlier =>
      obtain ⟨other, remains, path⟩ := Active.transport change earlier
      exact ⟨other, .there guard side remains, path⟩

abbrev Joinable {Γ : List Shape} {d : Nat} {A : Shape} :=
  ReductionJoin (Step rank : Term rank Γ d A → Term rank Γ d A → Prop)

abbrev Walls.Joinable {Γ : List Shape} {d : Nat} :=
  ReductionJoin (WallStep rank : Walls rank Γ d → Walls rank Γ d → Prop)

theorem full_wall_step_peak (cap : Term rank Γ d rank) {walls next : Walls rank Γ d}
    {side : Term rank Γ (d+1) rank} (present : Active rank walls side)
    (change : WallStep rank walls next) : Joinable (side.reindex (CubeSub.close true)) (.box cap next) := by
  obtain ⟨replaced, active, path⟩ := present.transport change
  exact ⟨replaced.reindex (CubeSub.close true), path.reindex _, .single (.full cap active)⟩

theorem beta_argument_peak (body : Term rank (A :: Γ) d B) {arg next : Term rank Γ d A}
    (move : Step rank arg next) :
    Joinable (body.subst (Environment.single arg)) (.app (.lam body) next) :=
  ⟨body.subst (Environment.single next), beta_argument_path body (.single move), .single (.beta next body)⟩

theorem principal_argument_peak (body : Term rank (A :: Γ) d B) {arg next : Term rank Γ d A}
    (move : Step rank arg next) :
    Joinable (body.subst (Environment.single arg)) (.cut next body) :=
  ⟨body.subst (Environment.single next), beta_argument_path body (.single move), .single (.principal next body)⟩

private theorem beta_body_peak {body next : Term rank (A :: Γ) d B} (arg : Term rank Γ d A)
    (move : Step rank body next) :
    Joinable (body.subst (Environment.single arg)) (.app (.lam next) arg) :=
  ⟨next.subst (Environment.single arg), .single (move.subst (Environment.single arg)), .single (.beta arg next)⟩

theorem principal_body_peak {body next : Term rank (A :: Γ) d B} (arg : Term rank Γ d A)
    (move : Step rank body next) :
    Joinable (body.subst (Environment.single arg)) (.cut arg next) :=
  ⟨next.subst (Environment.single arg), .single (move.subst (Environment.single arg)), .single (.principal arg next)⟩

theorem lambda_step_inv {body : Term rank (A :: Γ) d B} {result : Term rank Γ d (.arrow A B)}
    (move : Step rank (.lam body) result) :
    ∃ next, result = .lam next ∧ Step rank body next := by
  cases move with
  | lam inner => exact ⟨_, rfl, inner⟩

theorem app_beta_fn_peak (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A)
    {changed : Term rank Γ d (.arrow A B)} (move : Step rank (.lam body) changed) :
    Joinable (body.subst (Environment.single arg)) (.app changed arg) := by
  obtain ⟨next, rfl, bodyStep⟩ := lambda_step_inv move
  exact beta_body_peak arg bodyStep

theorem independent_application
    {fn nextFn : Term rank Γ d (.arrow A B)} {arg nextArg : Term rank Γ d A}
    (left : Step rank fn nextFn) (right : Step rank arg nextArg) :
    Joinable (.app nextFn arg) (.app fn nextArg) :=
  ⟨.app nextFn nextArg, .single (.arg nextFn right), .single (.fn nextArg left)⟩

theorem independent_cut
    {arg nextArg : Term rank Γ d A} {body nextBody : Term rank (A :: Γ) d B}
    (left : Step rank arg nextArg) (right : Step rank body nextBody) :
    Joinable (.cut nextArg body) (.cut arg nextBody) :=
  ⟨.cut nextArg nextBody, .single (.cutBody nextArg right), .single (.cutArg nextBody left)⟩

theorem independent_box
    {bottom nextBottom : Term rank Γ d rank} {sides nextSides : Walls rank Γ d}
    (left : Step rank bottom nextBottom) (right : WallStep rank sides nextSides) :
    Joinable (.box nextBottom sides) (.box bottom nextSides) :=
  ⟨.box nextBottom nextSides, .single (.walls nextBottom right), .single (.cap nextSides left)⟩

theorem full_cap_peak
    {bottom nextBottom : Term rank Γ d rank} {sides : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (_change : Step rank bottom nextBottom) (active : Active rank sides side) :
    Joinable (.box nextBottom sides) (side.reindex (CubeSub.close true)) :=
  ⟨_, .single (.full nextBottom active), .refl _⟩

theorem pathLam_step_inv {body : Term rank Γ (d+1) A} {result : Term rank Γ d (.path A)}
    (move : Step rank (.pathLam body) result) :
    ∃ next, result = .pathLam next ∧ Step rank body next := by
  cases move with
  | pathLam inner => exact ⟨_, rfl, inner⟩

theorem path_beta_operand_peak (body : Term rank Γ (d+1) A) (position : Dimension d)
    {changed : Term rank Γ d (.path A)} (move : Step rank (.pathLam body) changed) :
    Joinable (body.reindex (specialize position)) (.pathApp changed position) := by
  obtain ⟨next, rfl, underBinder⟩ := pathLam_step_inv move
  have joined := path_beta_body_peak underBinder position
  exact ⟨next.reindex (specialize position), .single joined.1, .single joined.2⟩

end NatCubical.RankedPathWalls
