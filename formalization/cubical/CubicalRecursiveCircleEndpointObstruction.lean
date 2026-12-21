import CubicalRecursiveCircleAnchoredSimulation

namespace NatCubical.DependentVectors.RecursiveCircle
open BoundSides (Covers Profile signed)
open CCHMGeometry (Consistent)

private def guard : Profile 1 := [(0,false)]
private def cap : Expr 1 := .hcomp (.atom .base) (.cons [] (.atom .base) .empty)
private def line : Expr 2 :=
  .hcomp (.atom .base) (.cons [(1,false), (0,false)] (.atom .base) .empty)
private def blocked : Expr 1 := .hcomp cap (.cons guard line .empty)

theorem anchored_single_wall_projection_obstruction :
    ∃ (cap wrapper : Expr 1),
      SystemTyped wrapper ∧ wrapper.anchorDeep [] = wrapper ∧ wrapper.pruneDeep [] = wrapper ∧
      ReanchoredNormal [] wrapper ∧ ReanchoredStep [] cap (.atom .base) ∧
      (∃ face sides, wrapper = .hcomp cap (.cons face sides .empty)) := by
  have typed : SystemTyped blocked := by unfold SystemTyped; decide +kernel
  have capMove : ReanchoredStep [] cap (.atom .base) :=
    (mem_reanchoredCandidates_iff _ _ _).mp (by decide +kernel)
  have noMoves : reanchoredCandidates [] blocked = [] := by decide +kernel
  have normal : ReanchoredNormal [] blocked := by
    intro next step
    have member := (mem_reanchoredCandidates_iff _ _ _).mpr step
    rw [noMoves] at member
    exact nomatch member
  exact ⟨cap, blocked, typed, rfl, rfl, normal, capMove, guard, line, rfl⟩

theorem atomic_wall_iff_atomic_cap {chart : Profile d} {cap : Expr d} {line : Expr (d+1)}
    {rest : Rows d} (typed : SystemTyped (.hcomp cap (.cons chart line rest)))
    (consistent : Consistent (signed chart)) :
    (∃ atom, cap = .atom atom) ↔ (∃ atom, line = .atom atom) := by
  have lower := (((systemTyped_hcomp_iff _ _).mp typed).1.2 (chart, line) List.mem_cons_self).2
  cases cap with
  | atom value =>
    cases line with
    | atom line => simp
    | hcomp cap rows =>
      have contradiction : False := by
        change SystemEq chart (.atom value) (.hcomp _ _) at lower
        cases lower with | empty invalid => exact invalid consistent
      exact contradiction.elim
  | hcomp cap rows =>
    cases line with
    | hcomp lc lr => simp
    | atom value =>
      have contradiction : False := by
        change SystemEq chart (.hcomp cap rows) (.atom _) at lower
        cases lower with | empty invalid => exact invalid consistent
      exact contradiction.elim

#guard checkSystemTyped blocked
#guard (reanchoredCandidates [] blocked).isEmpty
#guard (reanchoredCandidates [] cap).contains (.atom .base)
private theorem rawAtomEq {chart : Profile d} {value : CircleAtom d} {next : Expr d}
    (step : RawSync chart (.atom value) next) : SystemEq chart (.atom value) next := by
  cases step with
  | keep => exact .atom (.refl _)
  | contract step => cases step with | atomic _ => exact .atom (value.observe_sound chart)

theorem atomic_singleton_interior_stutter {chart face : Profile d} {cap : CircleAtom d} {line : CircleAtom (d+1)}
    {next : Expr d}
    (move : ReanchoredInteriorStep chart (.hcomp (.atom cap) (.cons face (.atom line) .empty)) next) :
    SystemEq chart (.hcomp (.atom cap) (.cons face (.atom line) .empty)) next := by
  cases move with
  | @box _ nextCap _ nextRows caps sides _ typed nextTyped =>
    cases sides with
    | cons _ lineMove remaining =>
      cases remaining
      rename_i nextLine changed
      have beforeAnchoring : SystemEq chart (.hcomp (.atom cap) (.cons face (.atom line) .empty))
          (.hcomp nextCap (.cons face nextLine .empty)) := by
        refine .hcomp (rawAtomEq caps) ⟨?_, ?_⟩ ?_
        · intro row member _
          simp only [Rows.entries, List.mem_singleton] at member
          subst row
          exact ⟨_, List.mem_cons_self, BoundSides.covers_append_right _ _⟩
        · intro row member _
          simp only [Rows.entries, List.mem_singleton] at member
          subst row
          exact ⟨_, List.mem_cons_self, BoundSides.covers_append_right _ _⟩
        · intro l hl r hr
          simp only [Rows.entries, List.mem_singleton] at hl hr
          subst l r
          exact (rawAtomEq lineMove).refine (BoundSides.covers_append_left _ _).lift
      exact beforeAnchoring.trans (nextTyped.anchorDeep_equivalent chart)

theorem atomic_singleton_interior_peak {chart face : Profile d} {cap : CircleAtom d} {line : CircleAtom (d+1)}
    {left right : Expr d}
    (first : ReanchoredInteriorStep chart (.hcomp (.atom cap) (.cons face (.atom line) .empty)) left)
    (next : ReanchoredInteriorStep chart (.hcomp (.atom cap) (.cons face (.atom line) .empty)) right) :
    SystemEq chart left right :=
  (atomic_singleton_interior_stutter first).symm.trans (atomic_singleton_interior_stutter next)

end NatCubical.DependentVectors.RecursiveCircle
