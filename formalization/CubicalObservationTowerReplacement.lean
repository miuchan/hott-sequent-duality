import CubicalObservationTowers
import CubicalLocalReplacement

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment)

private theorem ObservationTower.substLocals_castTarget {source target next : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (values : LocalAssignment source target) (same : target = next) :
    tower.substLocals (values.castTarget same) = (tower.substLocals values).castContext same := by
  cases same
  rfl

private theorem ObservationTower.substLocals_castSource {source next target : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (same : source = next) (values : LocalAssignment next target) :
    (tower.castContext same).substLocals values = tower.substLocals (values.castSource same.symm) := by
  cases same
  rfl

private theorem bindOf_eq_castContext {ctx : LocalContext Γ d} {lifted : LocalContext (.nat :: Γ) d}
    (index : LocalTerm Γ d ctx (.base .nat)) (tail : ObservationTower (.nat :: Γ) d lifted)
    (extension : ctx.weakenNat = lifted) :
    ObservationTower.bindOf index tail extension = ObservationTower.bind index (tail.castContext extension.symm) := by
  cases extension
  rfl

/-- Ordinary and local substitution commute through every observation. -/
theorem ObservationTower.substOrdinary_substLocals {source target : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (values : LocalAssignment source target) (env : Environment Γ Δ d) :
    (tower.substLocals values).substOrdinary env =
      (tower.substOrdinary env).substLocals (values.substOrdinary env) := by
  induction tower generalizing Δ with
  | «return» term => exact congrArg ObservationTower.return (term.substOrdinary_substLocals values env)
  | bindOf index tail extension ih =>
    simp only [ObservationTower.substLocals, ObservationTower.substOrdinary, ObservationTower.bind]
    rw [index.substOrdinary_substLocals values env]
    refine (bindOf_eq_castContext _ _ _).trans ?_
    apply congrArg (ObservationTower.bind _)
    rw [ih (values.lift extension) env.lift, ← ObservationTower.substLocals_castTarget,
      LocalAssignment.substOrdinary_lift_cast]

theorem ObservationTower.headCut_substLocals {source target : LocalContext Γ d}
    (tail : ObservationTower (.nat :: Γ) d source.weakenNat) (index : NatIndex Γ d)
    (values : LocalAssignment source target) :
    (tail.headCut index).substLocals values = (tail.substLocals (values.lift rfl)).headCut index := by
  unfold ObservationTower.headCut
  erw [ObservationTower.substLocals_castSource, ObservationTower.substOrdinary_substLocals,
    ← ObservationTower.substLocals_castTarget, LocalAssignment.lift_instantiate_cast]

/-- Every observation contraction survives arbitrary typed local
    substitution as a single contraction. -/
theorem ObservationTowerStep.substLocals {source target : LocalContext Γ d}
    {left right : ObservationTower Γ d source} (step : ObservationTowerStep left right)
    (values : LocalAssignment source target) :
    ObservationTowerStep (left.substLocals values) (right.substLocals values) := by
  induction step with
  | returned move => exact .returned (move.substLocals values)
  | index move tail extension => exact .index (move.substLocals values) (tail.substLocals (values.lift extension)) rfl
  | tail index move extension ih => exact .tail (index.substLocals values) (ih (values.lift extension)) rfl
  | resolve index tail extension =>
    cases extension
    change ObservationTowerStep _ ((tail.headCut index).substLocals values)
    rw [tail.headCut_substLocals index values]
    exact .resolve index _ rfl

theorem observationTowerSteps_substLocals {source target : LocalContext Γ d}
    {left right : ObservationTower Γ d source} (path : ObservationTowerSteps left right)
    (values : LocalAssignment source target) :
    ObservationTowerSteps (left.substLocals values) (right.substLocals values) :=
  path.lift (fun tower => tower.substLocals values) (fun move => .single (move.substLocals values))

theorem normalizeObservationTower_substLocals {source target : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (values : LocalAssignment source target) :
    (normalizeObservationTower (tower.substLocals values)).result =
      (normalizeObservationTower ((normalizeObservationTower tower).result.substLocals values)).result :=
  observationTowerSteps_normalForms_eq
    (observationTowerSteps_substLocals (normalizeObservationTower tower).reached values)

theorem normalizeObservationTower_substLocals_noRerun_iff {source target : LocalContext Γ d}
    (tower : ObservationTower Γ d source) (values : LocalAssignment source target) :
    (normalizeObservationTower (tower.substLocals values)).result =
      (normalizeObservationTower tower).result.substLocals values ↔
      nextObservationTowerStep ((normalizeObservationTower tower).result.substLocals values) = none := by
  constructor
  · intro same
    apply (nextObservationTowerStep_none_iff _).mpr
    rw [← same]
    exact (normalizeObservationTower (tower.substLocals values)).normal
  · intro noStep
    rw [normalizeObservationTower_substLocals]
    exact normalizeObservationTower_unique (.refl _) ((nextObservationTowerStep_none_iff _).mp noStep)

namespace Examples

private def neutralObservation : ObservationTower [] 0 [.base .nat] :=
  .bind (.var .here) (.return (.inherited (.base (.var .here))))

private def visibleZero : LocalTerm [] 0 [] (.base .nat) := .inherited (.base natZero)

example : nextObservationTowerStep neutralObservation = none := rfl
example : nextLocalContextStep visibleZero = none := rfl

-- Replacing a neutral observation by a visible index can expose a resolution.
#guard (nextObservationTowerStep (neutralObservation.substLocals (LocalAssignment.single visibleZero))).isSome

end Examples

end NatCubical.DependentVectors
