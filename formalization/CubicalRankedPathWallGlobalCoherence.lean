import CubicalRankedPathWallCoherenceSubstitution
import CubicalRankedPathWallSubtermMeasure

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections.FibreAxes (specialize)

variable {rank : Shape}

private theorem Active.source_of_wallStep {walls after : Walls rank Γ d}
    (change : WallStep rank walls after) :
    ∀ {side : Term rank Γ (d+1) rank}, Active rank after side →
      ∃ before, Active rank walls before ∧ Steps before side :=
  match change with
  | .head guard rest moved => fun active => by
    cases active with
    | here _ _ _ forced => exact ⟨_, .here guard _ rest forced, .single moved⟩
    | there _ _ previous => exact ⟨_, .there guard _ previous, .refl _⟩
  | .tail guard head moved => fun active => by
    cases active with
    | here _ _ _ forced => exact ⟨_, .here guard _ _ forced, .refl _⟩
    | there _ _ previous =>
      obtain ⟨source, present, path⟩ := Active.source_of_wallStep moved previous
      exact ⟨source, .there guard head present, path⟩

private theorem CubeJoin.advance_left {left next right : Term rank Γ d A}
    (joined : CubeJoin left right) (confluent : CubeConfluentFrom left) (path : Steps left next) :
    CubeJoin next right := by
  obtain ⟨_, _, first, second, same⟩ := joined
  obtain ⟨_, _, fromNext, fromFirst, agree⟩ := confluent path first
  obtain ⟨_, remade, equal⟩ := fromFirst.cube_transport same
  exact ⟨_, _, fromNext, second.trans remade, agree.trans equal⟩

private abbrev SmallerConfluent (rank : Shape) (bound : Nat) :=
  ∀ {Γ : List Shape} {d : Nat} {A : Shape} (term : Term rank Γ d A),
    term.measure < bound → term.checkChartCoherent = true → CubeConfluentFrom term

/-- Advancing a wall may replace one of the endpoints used in a chart
certificate. Each old endpoint is a strict reduct of the enclosing
box at that signed cube, so confluence at the smaller measure lets
the old joins follow the changed endpoints. -/
private theorem endpointCharts_after_wallStep {walls after : Walls rank Γ d}
    (change : WallStep rank walls after) (cap : Term rank Γ d rank) (below : SmallerConfluent rank bound)
    (limited : (Term.box cap walls).measure ≤ bound)
    (subterms : walls.checkChartCoherent = true) (charts : walls.checkEndpointCharts = true) :
    after.checkEndpointCharts = true := by
  apply after.checkEndpointCharts_iff_full_peaks.mpr
  intro e sub left right first second
  obtain ⟨a, oldFirst, fromA⟩ := Active.source_of_wallStep (change.reindex sub) first
  obtain ⟨b, oldSecond, fromB⟩ := Active.source_of_wallStep (change.reindex sub) second
  have restricted := walls.checkChartCoherent_reindex subterms sub
  have confluent {line : Term rank Γ (e+1) rank} (selected : Active rank (walls.reindex sub) line) :
      CubeConfluentFrom (line.reindex (CubeSub.close true)) := by
    apply below
    · have decreased := (Step.full (cap.reindex sub) selected).decreases
      exact Nat.lt_of_lt_of_le decreased (by
        change ((Term.box cap walls).reindex sub).measure ≤ bound
        simpa only [Term.measure_reindex] using limited)
    · exact line.checkChartCoherent_reindex (selected.checkChartCoherent restricted) (CubeSub.close true)
  have joined := walls.checked_full_peak charts sub oldFirst oldSecond
  have advanced := joined.advance_left (confluent oldFirst) (fromA.reindex (CubeSub.close true))
  exact (advanced.symm.advance_left (confluent oldSecond) (fromB.reindex (CubeSub.close true))).symm

mutual
private theorem preserve_bounded (below : SmallerConfluent rank bound) :
    {first next : Term rank Γ d A} → Step rank first next →
      first.measure ≤ bound → first.checkChartCoherent = true → next.checkChartCoherent = true
  | _, _, .beta arg body, _, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good
    exact body.checkChartCoherent_subst good.1 (Environment.single arg) (Environment.ChartCoherent.single good.2)
  | _, _, .principal arg body, _, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good
    exact body.checkChartCoherent_subst good.2 (Environment.single arg) (Environment.ChartCoherent.single good.1)
  | _, _, .pathBeta body position, _, good =>
    body.checkChartCoherent_reindex good (specialize position)
  | _, _, .lam move, limited, good => by
    simpa only [Term.checkChartCoherent] using
      preserve_bounded below move (Nat.le_trans (Term.measure_lam_body _) limited) good
  | _, _, .fn arg move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨preserve_bounded below move (Nat.le_trans (Term.measure_app_fn _ arg) limited) good.1, good.2⟩
  | _, _, .arg fn move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨good.1, preserve_bounded below move (Nat.le_trans (Term.measure_app_arg fn _) limited) good.2⟩
  | _, _, .cutArg body move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨preserve_bounded below move (Nat.le_trans (Term.measure_cut_arg _ body) limited) good.1, good.2⟩
  | _, _, .cutBody arg move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨good.1, preserve_bounded below move (Nat.le_trans (Term.measure_cut_body arg _) limited) good.2⟩
  | _, _, .pathLam move, limited, good => by
    simpa only [Term.checkChartCoherent] using
      preserve_bounded below move (Nat.le_trans (Term.measure_pathLam_body _) limited) good
  | _, _, .pathApp position move, limited, good => by
    simpa only [Term.checkChartCoherent] using
      preserve_bounded below move (Nat.le_trans (Term.measure_pathApp_operand _ position) limited) good
  | _, _, .full _ selected, _, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good
    exact Term.checkChartCoherent_reindex _ (selected.checkChartCoherent good.2.1) (CubeSub.close true)
  | _, _, .cap walls move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨preserve_bounded below move (Nat.le_trans (Term.measure_box_cap _ walls) limited) good.1, good.2⟩
  | _, _, .walls cap move, limited, good => by
    simp only [Term.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨good.1, preserve_walls_bounded below move cap limited good.2.1,
      endpointCharts_after_wallStep move cap below limited good.2.1 good.2.2⟩

private theorem preserve_walls_bounded (below : SmallerConfluent rank bound) :
    {walls after : Walls rank Γ d} → WallStep rank walls after →
      (cap : Term rank Γ d rank) → (Term.box cap walls).measure ≤ bound →
      walls.checkChartCoherent = true → after.checkChartCoherent = true
  | _, _, .head guard rest move, cap, limited, good => by
    simp only [Walls.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨preserve_bounded below move (Nat.le_trans (Term.measure_box_head cap guard _ rest) limited) good.1, good.2⟩
  | _, _, .tail guard head move, cap, limited, good => by
    simp only [Walls.checkChartCoherent, Bool.and_eq_true] at good ⊢
    exact ⟨good.1, preserve_walls_bounded below move cap
      (Nat.le_trans (Term.measure_box_tail cap guard head _) limited) good.2⟩
end

private theorem preserve_paths_bounded (below : SmallerConfluent rank bound)
    {first next : Term rank Γ d A} (path : Steps first next)
    (limited : first.measure ≤ bound) (good : first.checkChartCoherent = true) :
    next.checkChartCoherent = true := by
  induction path with
  | refl => exact good
  | more move _ ih =>
    exact ih (Nat.le_trans (Nat.le_of_lt move.decreases) limited) (preserve_bounded below move limited good)

/-- A single recursive check at the source implies confluence modulo
the cubical equations. This check is preserved at every reduct. -/
theorem Term.checked_chart_confluent (term : Term rank Γ d A) (ready : term.checkChartCoherent = true) :
    CubeConfluentFrom term := by
  have measured (bound : Nat) :
      ∀ {Γ : List Shape} {d : Nat} {A : Shape} (source : Term rank Γ d A),
        source.measure = bound → source.checkChartCoherent = true → CubeConfluentFrom source := by
    induction bound using Nat.strongRecOn with
    | ind bound earlier =>
      intro Δ e B source size accepted
      apply ChartCoherentFrom.confluent
      intro _ path
      have below : SmallerConfluent rank bound :=
        fun term smaller good => earlier term.measure smaller term rfl good
      exact preserve_paths_bounded below path (Nat.le_of_eq size) accepted
  intro left right fromLeft fromRight
  exact measured term.measure term rfl ready fromLeft fromRight

theorem Steps.checkChartCoherent {first next : Term rank Γ d A} (path : Steps first next)
    (ready : first.checkChartCoherent = true) : next.checkChartCoherent = true :=
  preserve_paths_bounded (fun term _ checked => term.checked_chart_confluent checked) path (Nat.le_refl _) ready

theorem Term.checkChartCoherentFrom_iff_root (term : Term rank Γ d A) :
    term.checkChartCoherentFrom = true ↔ term.checkChartCoherent = true := by
  rw [Term.checkChartCoherentFrom_iff, ChartCoherentFrom]
  exact ⟨fun every => every term (.refl _), fun ready _ path => path.checkChartCoherent ready⟩

/-- A source certificate already guarantees confluence at every
signed specialization and the resumption law there. -/
theorem Term.checked_chart_resume (term : Term rank Γ d A) (ready : term.checkChartCoherent = true)
    (sub : CubeSub d e) :
    SameCube rank ((term.normalize.normal.reindex sub).normalize.normal) (term.reindex sub).normalize.normal :=
  term.checked_cube_resume sub ((term.reindex sub).checkCubeConfluence_iff.mpr
    ((term.reindex sub).checked_chart_confluent (term.checkChartCoherent_reindex ready sub)))

theorem CubeQuotient.confluent_of_checked (term : Term rank Γ d A) (ready : term.checkChartCoherent = true) :
    CubeQuotient.ConfluentFrom (CubeQuotient.quote term) :=
  (CubeQuotient.confluent_iff term).mpr (term.checked_chart_confluent ready)

namespace Examples

private abbrev scope := [Shape.path .nat, Shape.nat]
private def pathVariable : Term .nat scope d (.path .nat) := .var .here
private def cap : Term .nat scope d .nat := .var (.there .here)

private def line (position : Dimension d) : Term .nat scope d .nat :=
  .pathApp (.pathLam (.pathApp pathVariable (.literal 0 true))) position

private def x : Dimension 1 := .literal 0 true
private def raisedX : Dimension 2 := .literal 1 true

private def boxFrom (first second : Dimension 2) : Term .nat scope 1 .nat :=
  .box cap (.cons .top (line first) (.cons .top (.pathApp pathVariable second) .nil))

def absorbedApp : Term .nat scope 1 .nat := boxFrom (.join raisedX .bottom) raisedX

/-- One wall reduces through a signed application, while the second
already contains the corresponding neutral application. -/
theorem absorbedApp_confluent : CubeConfluentFrom absorbedApp :=
  absorbedApp.checked_chart_confluent (by decide +kernel)

theorem absorbedApp_restricted (sub : CubeSub 1 e) :
    CubeConfluentFrom (absorbedApp.reindex sub) :=
  (absorbedApp.reindex sub).checked_chart_confluent (absorbedApp.checkChartCoherent_reindex (by decide +kernel) sub)

private def contradictoryPosition : Dimension 2 := .meet raisedX (.literal 1 false)
private def incompatibleApp : Term .nat scope 1 .nat := boxFrom contradictoryPosition .bottom

/-- The meet of the two signs has empty face extent but carries a
nonzero dimension in the free De Morgan algebra. -/
theorem empty_face_positions_can_conflict : ¬ CubeConfluentFrom incompatibleApp := by
  intro confluent
  have accepted := incompatibleApp.checkCubeConfluence_iff.mpr confluent
  have rejected : incompatibleApp.checkCubeConfluence = false := by decide +kernel
  rw [rejected] at accepted
  contradiction

theorem absorbedApp_positions_differ_literally :
    (Term.pathApp pathVariable (.join x .bottom) : Term .nat scope 1 .nat) ≠ .pathApp pathVariable x := by
  intro equal
  cases equal

end Examples

end NatCubical.RankedPathWalls
