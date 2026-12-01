import CubicalRankedPathWallConfluence

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub)

variable {rank : Shape}

mutual
/-- A signed cube map carries a certificate for every box, including
    the boxes under a bound dimension. -/
theorem Term.checkChartCoherent_reindex :
    (term : Term rank Γ d A) → term.checkChartCoherent = true →
    (sub : CubeSub d e) → (term.reindex sub).checkChartCoherent = true
  | .var _, _, _ => rfl
  | .lam body, ready, sub => body.checkChartCoherent_reindex ready sub
  | .app fn arg, ready, sub =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨fn.checkChartCoherent_reindex both.1 sub, arg.checkChartCoherent_reindex both.2 sub⟩
  | .cut arg body, ready, sub =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨arg.checkChartCoherent_reindex both.1 sub, body.checkChartCoherent_reindex both.2 sub⟩
  | .pathLam body, ready, sub => body.checkChartCoherent_reindex ready sub.lift
  | .pathApp path _, ready, sub => path.checkChartCoherent_reindex ready sub
  | .box cap walls, ready, sub =>
    let both := (Bool.and_eq_true _ _).mp ready
    let sides := (Bool.and_eq_true _ _).mp both.2
    (Bool.and_eq_true _ _).mpr ⟨cap.checkChartCoherent_reindex both.1 sub,
      (Bool.and_eq_true _ _).mpr ⟨walls.checkChartCoherent_reindex sides.1 sub,
        walls.checkEndpointCharts_reindex sides.2 sub⟩⟩

theorem Walls.checkChartCoherent_reindex :
    (walls : Walls rank Γ d) → walls.checkChartCoherent = true →
    (sub : CubeSub d e) → (walls.reindex sub).checkChartCoherent = true
  | .nil, _, _ => rfl
  | .cons _ side rest, ready, sub =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨side.checkChartCoherent_reindex both.1 sub.lift,
      rest.checkChartCoherent_reindex both.2 sub⟩
end

private theorem Walls.checkEndpointCharts_rename (walls : Walls rank Γ d)
    (ready : walls.checkEndpointCharts = true) (names : Renaming Γ Δ) :
    (walls.rename names).checkEndpointCharts = true := by
  have renamed := walls.rename_subst Environment.identity names
  rw [walls.subst_identity] at renamed
  rw [renamed]
  exact walls.checkEndpointCharts_subst ready _

mutual
theorem Term.checkChartCoherent_rename :
    (term : Term rank Γ d A) → term.checkChartCoherent = true →
    (names : Renaming Γ Δ) → (term.rename names).checkChartCoherent = true
  | .var _, _, _ => rfl
  | .lam body, ready, names => body.checkChartCoherent_rename ready names.lift
  | .app fn arg, ready, names =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨fn.checkChartCoherent_rename both.1 names, arg.checkChartCoherent_rename both.2 names⟩
  | .cut arg body, ready, names =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨arg.checkChartCoherent_rename both.1 names, body.checkChartCoherent_rename both.2 names.lift⟩
  | .pathLam body, ready, names => body.checkChartCoherent_rename ready names
  | .pathApp path _, ready, names => path.checkChartCoherent_rename ready names
  | .box cap walls, ready, names =>
    let both := (Bool.and_eq_true _ _).mp ready
    let sides := (Bool.and_eq_true _ _).mp both.2
    (Bool.and_eq_true _ _).mpr ⟨cap.checkChartCoherent_rename both.1 names,
      (Bool.and_eq_true _ _).mpr ⟨walls.checkChartCoherent_rename sides.1 names,
        walls.checkEndpointCharts_rename sides.2 names⟩⟩

theorem Walls.checkChartCoherent_rename :
    (walls : Walls rank Γ d) → walls.checkChartCoherent = true →
    (names : Renaming Γ Δ) → (walls.rename names).checkChartCoherent = true
  | .nil, _, _ => rfl
  | .cons _ side rest, ready, names =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨side.checkChartCoherent_rename both.1 names, rest.checkChartCoherent_rename both.2 names⟩
end

def Environment.ChartCoherent (env : Environment rank Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), (env name).checkChartCoherent = true

theorem Environment.ChartCoherent.reindex {env : Environment rank Γ Δ d} (ready : env.ChartCoherent)
    (sub : CubeSub d e) : Environment.ChartCoherent (env.reindex sub) :=
  fun name => (env name).checkChartCoherent_reindex (ready name) sub

theorem Environment.ChartCoherent.lift {env : Environment rank Γ Δ d} (ready : env.ChartCoherent) :
    Environment.ChartCoherent (env.lift (A := A)) := by
  intro _ name
  cases name with
  | here => rfl
  | there old => exact (env old).checkChartCoherent_rename (ready old) Var.there

theorem Environment.ChartCoherent.single {arg : Term rank Γ d A} (ready : arg.checkChartCoherent = true) :
    Environment.ChartCoherent (Environment.single arg) := by
  intro _ name
  cases name with
  | here => exact ready
  | there _ => rfl

mutual
/-- Ordinary substitution preserves certificates when each inserted
    term passes the same checks at its actual cube. -/
theorem Term.checkChartCoherent_subst :
    (term : Term rank Γ d A) → term.checkChartCoherent = true →
    (env : Environment rank Γ Δ d) → env.ChartCoherent → (term.subst env).checkChartCoherent = true
  | .var name, _, _, ready => ready name
  | .lam body, ready, env, replacements =>
    body.checkChartCoherent_subst ready env.lift replacements.lift
  | .app fn arg, ready, env, replacements =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨fn.checkChartCoherent_subst both.1 env replacements,
      arg.checkChartCoherent_subst both.2 env replacements⟩
  | .cut arg body, ready, env, replacements =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨arg.checkChartCoherent_subst both.1 env replacements,
      body.checkChartCoherent_subst both.2 env.lift replacements.lift⟩
  | .pathLam body, ready, env, replacements =>
    body.checkChartCoherent_subst ready (env.reindex CubeSub.weaken) (replacements.reindex CubeSub.weaken)
  | .pathApp path _, ready, env, replacements => path.checkChartCoherent_subst ready env replacements
  | .box cap walls, ready, env, replacements =>
    let both := (Bool.and_eq_true _ _).mp ready
    let sides := (Bool.and_eq_true _ _).mp both.2
    (Bool.and_eq_true _ _).mpr ⟨cap.checkChartCoherent_subst both.1 env replacements,
      (Bool.and_eq_true _ _).mpr ⟨walls.checkChartCoherent_subst sides.1 env replacements,
        walls.checkEndpointCharts_subst sides.2 env⟩⟩

theorem Walls.checkChartCoherent_subst :
    (walls : Walls rank Γ d) → walls.checkChartCoherent = true →
    (env : Environment rank Γ Δ d) → env.ChartCoherent → (walls.subst env).checkChartCoherent = true
  | .nil, _, _, _ => rfl
  | .cons _ side rest, ready, env, replacements =>
    let both := (Bool.and_eq_true _ _).mp ready
    (Bool.and_eq_true _ _).mpr ⟨side.checkChartCoherent_subst both.1
      (env.reindex CubeSub.weaken) (replacements.reindex CubeSub.weaken),
      rest.checkChartCoherent_subst both.2 env replacements⟩
end

theorem Active.checkChartCoherent {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) : walls.checkChartCoherent = true → side.checkChartCoherent = true := by
  induction active with
  | here _ _ _ _ => exact fun ready => ((Bool.and_eq_true _ _).mp ready).1
  | there _ _ _ ih => exact fun ready => ih ((Bool.and_eq_true _ _).mp ready).2

end NatCubical.RankedPathWalls
