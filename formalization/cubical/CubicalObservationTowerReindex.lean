import CubicalObservationTowers

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)
open SimpleFunctions (Environment Ty)

def ObservationTower.reindex (sub : CubeSub d e) : ObservationTower Γ d ctx → ObservationTower Γ e (ctx.reindex sub)
  | .return term => .return (term.reindex sub)
  | .bindOf index tail extension => .bindOf (index.reindex sub) (tail.reindex sub)
      ((ctx.weakenNat_reindex sub).symm.trans (congrArg (fun context => context.reindex sub) extension))

theorem ObservationTower.reindex_substOrdinary (tower : ObservationTower Γ d ctx) (env : Environment Γ Δ d)
    (sub : CubeSub d e) :
    HEq ((tower.substOrdinary env).reindex sub) ((tower.reindex sub).substOrdinary (reindexEnv sub env)) := by
  induction tower generalizing Δ e with
  | «return» term =>
    exact ObservationTower.return_heq (LocalContext.reindex_subst _ env sub) (Family.reindex_subst _ env sub)
      (term.reindex_substOrdinary env sub)
  | bindOf index tail extension ih =>
    simp only [ObservationTower.substOrdinary, ObservationTower.reindex]
    apply ObservationTower.bindOf_heq (LocalContext.reindex_subst _ env sub)
    · rw [LocalContext.reindex_subst, reindexEnv_lift]
    · exact index.reindex_substOrdinary env sub
    · rw [← reindexEnv_lift sub env]
      exact ih env.lift sub

theorem ObservationTower.reindex_castContext {ctx next : LocalContext Γ d} (tower : ObservationTower Γ d ctx)
    (same : ctx = next) (sub : CubeSub d e) : (tower.castContext same).reindex sub =
      (tower.reindex sub).castContext (congrArg (fun context => context.reindex sub) same) := by
  cases same
  rfl

theorem ObservationTower.headCut_reindex {ctx : LocalContext Γ d} (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat)
    (index : NatIndex Γ d) (sub : CubeSub d e) :
    (tail.headCut index).reindex sub =
      ((tail.reindex sub).castContext (ctx.weakenNat_reindex sub)).headCut (index.reindex sub) := by
  unfold ObservationTower.headCut
  erw [ObservationTower.reindex_castContext, ObservationTower.substOrdinary_castContext]
  apply eq_of_heq
  have substitution := tail.reindex_substOrdinary (Environment.single index) sub
  rw [reindexEnv_single sub index] at substitution
  exact (ObservationTower.castContext_heq _ _).trans
    (substitution.trans
      (((ObservationTower.castContext_heq _ _).trans (ObservationTower.castContext_heq _ _)).symm))

theorem ObservationTowerStep.reindex {first next : ObservationTower Γ d ctx}
    (step : ObservationTowerStep first next) (sub : CubeSub d e) :
    ObservationTowerStep (first.reindex sub) (next.reindex sub) := by
  induction step generalizing e with
  | returned move => exact .returned (move.reindex sub)
  | index move tail extension => exact .index (move.reindex sub) _ _
  | tail index move extension ih => exact .tail _ (ih sub) _
  | resolve index tail extension =>
    cases extension
    simp only [ObservationTower.reindex, LocalTerm.reindex, Term.reindex]
    change ObservationTowerStep
      (.bindOf (.inherited (.base (index.reindex sub))) (tail.reindex sub) _) ((tail.headCut index).reindex sub)
    rw [tail.headCut_reindex index sub]
    exact .resolve _ _ _

theorem observationTowerSteps_reindex {first next : ObservationTower Γ d ctx}
    (path : ObservationTowerSteps first next) (sub : CubeSub d e) :
    ObservationTowerSteps (first.reindex sub) (next.reindex sub) :=
  path.lift (ObservationTower.reindex sub) (fun step => .single (step.reindex sub))

theorem normalizeObservationTower_reindex (tower : ObservationTower Γ d ctx) (sub : CubeSub d e) :
    (normalizeObservationTower (tower.reindex sub)).result =
      (normalizeObservationTower ((normalizeObservationTower tower).result.reindex sub)).result :=
  observationTowerSteps_normalForms_eq (observationTowerSteps_reindex (normalizeObservationTower tower).reached sub)

private theorem substLocals_castTarget {source target next : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (arguments : LocalAssignment source target) (same : target = next) :
    tower.substLocals (arguments.castTarget same) = (tower.substLocals arguments).castContext same := by
  cases same
  rfl

private theorem reindex_bind {ctx : LocalContext Γ d} (index : LocalTerm Γ d ctx (.base .nat))
    (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat) (sub : CubeSub d e) :
    (ObservationTower.bind index tail).reindex sub =
      ObservationTower.bind (index.reindex sub) ((tail.reindex sub).castContext (ctx.weakenNat_reindex sub)) := by
  unfold ObservationTower.bind
  simp only [ObservationTower.reindex]
  apply eq_of_heq
  exact ObservationTower.bindOf_heq rfl (ctx.weakenNat_reindex sub) (HEq.rfl)
    ((ObservationTower.castContext_heq _ _).symm)

theorem ObservationTower.reindex_substLocals {source target : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (arguments : LocalAssignment source target) (sub : CubeSub d e) :
    (tower.substLocals arguments).reindex sub = (tower.reindex sub).substLocals (arguments.reindex sub) := by
  induction tower with
  | «return» term =>
    simp only [ObservationTower.substLocals, ObservationTower.reindex, LocalTerm.reindex_substLocals]
  | bindOf index tail extension ih =>
    simp only [ObservationTower.substLocals, ObservationTower.reindex, reindex_bind]
    erw [index.reindex_substLocals arguments sub]
    apply congrArg (ObservationTower.bind ((index.reindex sub).substLocals (arguments.reindex sub)))
    rw [ih (arguments.lift extension) sub, ← substLocals_castTarget, LocalAssignment.reindex_lift_cast]

def ObservationTower.cutLocal {head : Family Γ d} (tower : ObservationTower Γ d (head :: ctx))
    (argument : LocalTerm Γ d ctx head) : ObservationTower Γ d ctx :=
  tower.substLocals (LocalAssignment.single argument)

theorem ObservationTower.cutLocal_reindex {head : Family Γ d}
    (tower : ObservationTower Γ d (head :: ctx)) (argument : LocalTerm Γ d ctx head) (sub : CubeSub d e) :
    (tower.cutLocal argument).reindex sub = (tower.reindex sub).cutLocal (argument.reindex sub) := by
  unfold ObservationTower.cutLocal
  erw [ObservationTower.reindex_substLocals, LocalAssignment.reindex_single]
  rfl

end NatCubical.DependentVectors
