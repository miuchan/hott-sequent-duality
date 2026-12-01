import CubicalRankedPathWallJudgements

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections
open GeneratedGuard (clampClause)
open FibreAxes (specialize)

variable {rank : Shape}

/-- The section on each guarded wall agrees with the cap along its
lower end. Overlapping walls agree as whole lines. -/
structure Boundary (cap : Term rank Γ d rank) (walls : Walls rank Γ d) : Prop where
  lower : ∀ row ∈ walls.entries, ∀ {e} (sub : CubeSub d e),
    (Extent.formula row.1).holds sub →
    Conversion rank (cap.reindex sub) ((row.2.reindex sub.lift).reindex (CubeSub.close false))
  overlap : ∀ first ∈ walls.entries, ∀ next ∈ walls.entries, ∀ {e} (sub : CubeSub d e),
    (Extent.formula first.1).holds sub → (Extent.formula next.1).holds sub →
    Conversion rank (first.2.reindex sub.lift) (next.2.reindex sub.lift)

private theorem overall_wall_entries (walls : Walls rank Γ d) (sub : CubeSub d e)
    {wall : Term rank Γ (e+1) rank} (selected : Active rank (walls.reindex sub) wall) :
    ∃ row ∈ walls.entries, (Extent.formula row.1).holds sub ∧ row.2.reindex sub.lift = wall := by
  obtain ⟨guard, listed, active⟩ := selected.in_entries
  rw [walls.entries_reindex sub] at listed
  obtain ⟨⟨written, line⟩, original, paired⟩ := List.mem_map.mp listed
  cases paired
  rw [← Extent.formula_pull] at active
  change (Extent.formula written).holds (sub.thenDo CubeSub.identity) at active
  rw [cube_right_identity] at active
  exact ⟨(written, line), original, active, rfl⟩

theorem Boundary.form_box {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (capFormed : Formed rank cap) (wallsFormed : FormedWalls rank walls) :
    Formed rank (.box cap walls) := by
  apply Formed.box capFormed wallsFormed
  intro e sub left right first next
  obtain ⟨l, lIn, lOn, lRead⟩ := overall_wall_entries walls sub first
  obtain ⟨r, rIn, rOn, rRead⟩ := overall_wall_entries walls sub next
  exact lRead ▸ rRead ▸ (boundary.overlap l lIn r rIn sub lOn rOn).reindex (CubeSub.close true)

private theorem lift_factor (probe : CubeSub (d+1) e) :
    ((CubeSub.weaken : CubeSub d (d+1)).thenDo probe).lift.thenDo (specialize (probe 0)) = probe := by
  funext name
  refine Fin.cases rfl (fun prior => ?_) name
  change ((probe prior.succ).subst CubeSub.weaken).subst (specialize (probe 0)) = probe prior.succ
  rw [Dimension.subst_compose, FibreAxes.weaken_specialize, Dimension.subst_identity]

/-- Whole-line comparisons cover an arbitrary probe into the
extended cube, including probes that change the bound dimension. -/
theorem Boundary.whole_at_probe {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (first next : Dimension d × Term rank Γ (d+1) rank)
    (firstIn : first ∈ walls.entries) (nextIn : next ∈ walls.entries) (probe : CubeSub (d+1) e)
    (lOn : (Extent.formula first.1).holds (CubeSub.weaken.thenDo probe))
    (rOn : (Extent.formula next.1).holds (CubeSub.weaken.thenDo probe)) :
    Conversion rank (first.2.reindex probe) (next.2.reindex probe) := by
  have bound := (boundary.overlap first firstIn next nextIn _ lOn rOn).reindex (specialize (probe 0))
  simpa only [Term.reindex_comp, lift_factor] using bound

private def checkLineCharts (left right : Term rank Γ (d+1) A) (overlap : Dimension d) : Bool :=
  (FaceCharts.canonical overlap).all (fun chart =>
    (left.reindex (clampClause chart).lift).checkCubeJoin (right.reindex (clampClause chart).lift))

private theorem checkLineCharts_iff (left right : Term rank Γ (d+1) A) (overlap : Dimension d) :
    checkLineCharts left right overlap = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula overlap).holds sub →
        CubeJoin (left.reindex sub.lift) (right.reindex sub.lift) := by
  simp only [checkLineCharts, List.all_eq_true, Term.checkCubeJoin_iff]
  constructor
  · intro checked e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff overlap sub).mp active
    have reading := (checked chart listed).reindex sub.lift
    rw [Term.reindex_comp, Term.reindex_comp, CubeSub.lift_compose] at reading
    have absorbed := (FaceCharts.chart_absorbs onChart).lift
    exact reading.transport ((SameCube.refl left).reindex absorbed)
      ((SameCube.refl right).reindex absorbed)
  · intro all chart listed
    exact all _ (FaceCharts.canonical_active listed)

def Boundary.check (cap : Term rank Γ d rank) (walls : Walls rank Γ d) : Bool :=
  (walls.entries.all (fun row => checkChartJoin cap (row.2.reindex (CubeSub.close false)) row.1)) &&
  (walls.entries.all (fun first => walls.entries.all (fun next =>
    checkLineCharts first.2 next.2 (.meet first.1 next.1))))

theorem Boundary.check_iff {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (capFormed : Formed rank cap) (wallFormed : FormedWalls rank walls) :
    check cap walls = true ↔ Boundary cap walls := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, checkChartJoin_iff, checkLineCharts_iff]
  constructor
  · rintro ⟨lower, overlap⟩
    constructor
    · intro row listed e sub onGuard
      have reading := lower row listed sub onGuard
      have joined : CubeJoin (cap.reindex sub) ((row.2.reindex sub.lift).reindex (CubeSub.close false)) := by
        simpa only [Term.reindex_comp, CubeSub.lift_close] using reading
      exact Conversion.of_join (capFormed.reindex sub)
        (((wallFormed.at_entry listed).reindex sub.lift).reindex (CubeSub.close false)) joined
    · intro left inLeft right inRight e sub lOn rOn
      have forces : (Extent.formula (.meet left.1 right.1)).holds sub := by
        rw [← Extent.formula_intersection]
        exact ⟨lOn, rOn⟩
      exact Conversion.of_join ((wallFormed.at_entry inLeft).reindex sub.lift)
        ((wallFormed.at_entry inRight).reindex sub.lift) (overlap left inLeft right inRight sub forces)
  · intro boundary
    constructor
    · intro row listed e sub active
      have done := (boundary.lower row listed sub active).sound.2.2
      simpa only [Term.reindex_comp, CubeSub.lift_close] using done
    · intro left inLeft right inRight e sub active
      rw [← Extent.formula_intersection] at active
      exact (boundary.overlap left inLeft right inRight sub active.1 active.2).sound.2.2

theorem Boundary.reindex {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (sub : CubeSub d e) :
    Boundary (cap.reindex sub) (walls.reindex sub) := by
  have found (row : Dimension e × Term rank Γ (e+1) rank) (listed : row ∈ (walls.reindex sub).entries) :
      ∃ source ∈ walls.entries, (source.1.subst sub, source.2.reindex sub.lift) = row := by
    rw [walls.entries_reindex] at listed
    exact List.mem_map.mp listed
  constructor
  · intro row listed f further active
    obtain ⟨source, original, rfl⟩ := found row listed
    change (Extent.formula (source.1.subst sub)).holds further at active
    rw [← Extent.formula_pull] at active
    simpa only [Term.reindex_comp, CubeSub.lift_compose, CubeSub.lift_close, cube_compose] using
      boundary.lower source original (sub.thenDo further) active
  · intro left inLeft right inRight f further first next
    obtain ⟨l, lIn, rfl⟩ := found left inLeft
    obtain ⟨r, rIn, rfl⟩ := found right inRight
    change (Extent.formula (l.1.subst sub)).holds further at first
    change (Extent.formula (r.1.subst sub)).holds further at next
    rw [← Extent.formula_pull] at first next
    simpa only [Term.reindex_comp, CubeSub.lift_compose] using
      boundary.overlap l lIn r rIn (sub.thenDo further) first next

private theorem Walls.entries_rename (walls : Walls rank Γ d) (names : Renaming Γ Δ) :
    (walls.rename names).entries = walls.entries.map (fun row => (row.1, row.2.rename names)) :=
  match walls with
  | .nil => rfl
  | .cons guard side rest =>
    congrArg ((guard, side.rename names) :: ·) (rest.entries_rename names)

theorem Boundary.rename {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (names : Renaming Γ Δ) : Boundary (cap.rename names) (walls.rename names) := by
  constructor
  · intro row listed e sub forced
    rw [walls.entries_rename] at listed
    obtain ⟨source, original, rfl⟩ := List.mem_map.mp listed
    simpa only [Term.reindex_rename] using (boundary.lower source original sub forced).rename names
  · intro left inLeft right inRight e sub first next
    rw [walls.entries_rename] at inLeft inRight
    obtain ⟨l, lIn, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp inRight
    simpa only [Term.reindex_rename] using (boundary.overlap l lIn r rIn sub first next).rename names

private theorem line_reindex_subst (line : Term rank Γ (d+1) A)
    (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (line.subst (env.reindex CubeSub.weaken)).reindex sub.lift =
      (line.reindex sub.lift).subst (Environment.reindex (env.reindex sub) CubeSub.weaken) := by
  rw [Term.reindex_subst]
  apply congrArg (fun entries : Environment rank Γ Δ (e+1) => (line.reindex sub.lift).subst entries)
  funext B name
  change ((env name).reindex CubeSub.weaken).reindex sub.lift = ((env name).reindex sub).reindex CubeSub.weaken
  rw [Term.reindex_comp, Term.reindex_comp, weaken_lift]

private theorem lower_reindex_subst (line : Term rank Γ (d+1) A)
    (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    ((line.subst (env.reindex CubeSub.weaken)).reindex sub.lift).reindex (CubeSub.close false) =
      ((line.reindex sub.lift).reindex (CubeSub.close false)).subst (env.reindex sub) := by
  rw [line_reindex_subst]
  exact (specialize_subst (line.reindex sub.lift) .bottom (env.reindex sub)).symm

theorem Boundary.subst {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (env : Environment rank Γ Δ d)
    (written : ∀ {B} (name : Var Γ B), Formed rank (env name)) :
    Boundary (cap.subst env) (walls.subst env) := by
  constructor
  · intro row listed e sub forced
    rw [walls.entries_subst] at listed
    obtain ⟨source, original, rfl⟩ := List.mem_map.mp listed
    change Conversion rank ((cap.subst env).reindex sub)
      (((source.2.subst (env.reindex CubeSub.weaken)).reindex sub.lift).reindex (CubeSub.close false))
    rw [Term.reindex_subst, lower_reindex_subst]
    exact (boundary.lower source original sub forced).subst (env.reindex sub)
      (fun name => (written name).reindex sub)
  · intro left inLeft right inRight e sub first next
    rw [walls.entries_subst] at inLeft inRight
    obtain ⟨l, lIn, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨r, rIn, rfl⟩ := List.mem_map.mp inRight
    change Conversion rank ((l.2.subst (env.reindex CubeSub.weaken)).reindex sub.lift)
      ((r.2.subst (env.reindex CubeSub.weaken)).reindex sub.lift)
    rw [line_reindex_subst, line_reindex_subst]
    exact (boundary.overlap l lIn r rIn sub first next).subst
      (Environment.reindex (env.reindex sub) CubeSub.weaken)
      (fun name => ((written name).reindex sub).reindex CubeSub.weaken)

theorem Boundary.advance_cap {cap next : Term rank Γ d rank} {walls : Walls rank Γ d}
    (boundary : Boundary cap walls) (path : Steps cap next) : Boundary next walls where
  lower := by
    intro row listed e sub active
    have previous := boundary.lower row listed sub active
    exact (Conversion.of_steps (path.reindex sub) previous.formed_left).symm.trans previous
  overlap := boundary.overlap

private theorem WallStep.source_entry {walls next : Walls rank Γ d} (change : WallStep rank walls next) :
    (row : Dimension d × Term rank Γ (d+1) rank) → row ∈ next.entries →
      ∃ source : Term rank Γ (d+1) rank, (row.1, source) ∈ walls.entries ∧ Steps source row.2 :=
  match change with
  | .head guard rest move => fun row listed => by
    simp only [Walls.entries, List.mem_cons] at listed ⊢
    rcases listed with head | other
    · cases head
      exact ⟨_, Or.inl rfl, .single move⟩
    · exact ⟨row.2, Or.inr (Prod.eta row ▸ other), .refl _⟩
  | .tail guard side move => fun row listed => by
    simp only [Walls.entries, List.mem_cons] at listed ⊢
    rcases listed with atHead | other
    · cases atHead
      exact ⟨_, Or.inl rfl, .refl _⟩
    · obtain ⟨source, found, path⟩ := WallStep.source_entry move row other
      exact ⟨source, Or.inr found, path⟩

theorem Boundary.advance_walls {cap : Term rank Γ d rank} {walls next : Walls rank Γ d}
    (boundary : Boundary cap walls) (change : WallStep rank walls next) : Boundary cap next := by
  constructor
  · intro row listed e sub active
    obtain ⟨old, original, path⟩ := change.source_entry row listed
    have previous := boundary.lower (row.1, old) original sub active
    exact previous.trans (Conversion.of_steps ((path.reindex sub.lift).reindex (CubeSub.close false))
      previous.formed_right)
  · intro left inLeft right inRight e sub first next
    obtain ⟨l, lIn, movedL⟩ := change.source_entry left inLeft
    obtain ⟨r, rIn, movedR⟩ := change.source_entry right inRight
    have previous := boundary.overlap (left.1, l) lIn (right.1, r) rIn sub first next
    exact (Conversion.of_steps (movedL.reindex sub.lift) previous.formed_left).symm.trans
      (previous.trans (Conversion.of_steps (movedR.reindex sub.lift) previous.formed_right))

private theorem WallCube.source_entry {walls next : Walls rank Γ d} (comparison : WallCube rank walls next) :
    (row : Dimension d × Term rank Γ (d+1) rank) → row ∈ next.entries →
      ∃ source ∈ walls.entries, Extent.formula source.1 = Extent.formula row.1 ∧ SameCube rank source.2 row.2 :=
  match comparison with
  | .nil _ _ => fun _ listed => by simp [Walls.entries] at listed
  | .cons equal side rest => fun row listed => by
    simp only [Walls.entries, List.mem_cons] at listed ⊢
    rcases listed with head | other
    · cases head
      exact ⟨_, Or.inl rfl, equal, side⟩
    · obtain ⟨source, found, sameFace, sameLine⟩ := WallCube.source_entry rest row other
      exact ⟨source, Or.inr found, sameFace, sameLine⟩

theorem Boundary.cube {cap nextCap : Term rank Γ d rank} {walls nextWalls : Walls rank Γ d}
    (boundary : Boundary cap walls) (capEqual : SameCube rank cap nextCap)
    (wallEqual : WallCube rank walls nextWalls) : Boundary nextCap nextWalls := by
  constructor
  · intro row listed e sub active
    obtain ⟨source, original, face, line⟩ := wallEqual.source_entry row listed
    have previous := boundary.lower source original sub (face.symm ▸ active)
    exact previous.transport_cube (capEqual.reindex (fun _ _ => rfl))
      ((line.reindex (fun _ _ => rfl)).reindex (fun _ _ => rfl))
  · intro left inLeft right inRight e sub first next
    obtain ⟨l, lIn, lFace, lLine⟩ := wallEqual.source_entry left inLeft
    obtain ⟨r, rIn, rFace, rLine⟩ := wallEqual.source_entry right inRight
    exact (boundary.overlap l lIn r rIn sub (lFace.symm ▸ first) (rFace.symm ▸ next)).transport_cube
      (lLine.reindex (fun _ _ => rfl)) (rLine.reindex (fun _ _ => rfl))

end NatCubical.RankedPathWalls
