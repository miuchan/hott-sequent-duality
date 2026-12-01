import ReadyCutCertificates
import CubicalDirectedConversion

namespace NatCubical.DependentVectors

private def comparisonValues (left right : ObservationTower Γ d ctx) : Fin 3 → Type :=
  Fin.cases (ObservationTowerNormalization left)
    (Fin.cases (ObservationTowerNormalization right) (fun _ => Bool))

private def comparisonDependencies (node : Fin 3) : List (Fin 3) :=
  if node = 2 then [0, 1] else []

/-- The branches carry their own certified normalizer outputs. The join
    compares the stored normal forms without evaluating the branches again. -/
def compileTowerConversion (left right : ObservationTower Γ d ctx) : ReadyCuts.Program where
  count := 3
  Value := comparisonValues left right
  dependencies := comparisonDependencies
  earlier := by
    intro node dependency member
    by_cases root : node = 2
    · subst node
      have cases : dependency = 0 ∨ dependency = 1 := by
        simpa [comparisonDependencies] using member
      rcases cases with rfl | rfl <;> decide
    · simp [comparisonDependencies, root] at member
  evaluate := by
    intro node
    refine Fin.cases (fun _ => normalizeObservationTower left) ?_ node
    intro tail
    refine Fin.cases (fun _ => normalizeObservationTower right) ?_ tail
    intro last
    have only : last = 0 := Subsingleton.elim _ _
    subst last
    intro inputs
    exact decide ((inputs 0 (by decide)).result = (inputs 1 (by decide)).result)

private theorem comparisonLeft (left right : ObservationTower Γ d ctx) :
    ReadyCuts.canonical (compileTowerConversion left right) (0 : Fin 3) = normalizeObservationTower left := by
  erw [ReadyCuts.canonical.eq_def]
  rfl

private theorem comparisonRight (left right : ObservationTower Γ d ctx) :
    ReadyCuts.canonical (compileTowerConversion left right) (1 : Fin 3) = normalizeObservationTower right := by
  erw [ReadyCuts.canonical.eq_def]
  rfl

theorem compileTowerConversion_root (left right : ObservationTower Γ d ctx) :
    ReadyCuts.canonical (compileTowerConversion left right) (2 : Fin 3) = checkObservationTowerDirectedConversion left right := by
  erw [ReadyCuts.canonical.eq_def]
  change decide ((ReadyCuts.canonical (compileTowerConversion left right) (0 : Fin 3)).result =
    (ReadyCuts.canonical (compileTowerConversion left right) (1 : Fin 3)).result) =
      checkObservationTowerDirectedConversion left right
  rw [comparisonLeft, comparisonRight]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, checkObservationTowerDirectedConversion_iff,
    observationTowerDirectedConversion_iff_normalForms_eq]

theorem scheduledTowerConversion_output (left right : ObservationTower Γ d ctx)
    {finalState : ReadyCuts.State (compileTowerConversion left right)}
    {nodes : List (Fin (compileTowerConversion left right).count)}
    (trace : ReadyCuts.Trace (ReadyCuts.initial (compileTowerConversion left right)) nodes finalState)
    (terminal : ReadyCuts.Terminal finalState) :
    finalState.values (2 : Fin 3) = some (checkObservationTowerDirectedConversion left right) :=
  (ReadyCuts.final_values trace.reaches terminal (2 : Fin 3)).trans
    (congrArg some (compileTowerConversion_root left right))

theorem scheduledTowerConversion_accepts_iff (left right : ObservationTower Γ d ctx)
    {finalState : ReadyCuts.State (compileTowerConversion left right)}
    {nodes : List (Fin (compileTowerConversion left right).count)}
    (trace : ReadyCuts.Trace (ReadyCuts.initial (compileTowerConversion left right)) nodes finalState)
    (terminal : ReadyCuts.Terminal finalState) :
    finalState.values (2 : Fin 3) = some true ↔ ObservationTowerDirectedConversion left right := by
  rw [scheduledTowerConversion_output left right trace terminal]
  change ((some (checkObservationTowerDirectedConversion left right) : Option Bool) = some true) ↔ _
  simpa only [Option.some.injEq] using checkObservationTowerDirectedConversion_iff left right

def runTowerConversion (left right : ObservationTower Γ d ctx) :
    ReadyCuts.Run (ReadyCuts.initial (compileTowerConversion left right)) :=
  ReadyCuts.run _

theorem runTowerConversion_output (left right : ObservationTower Γ d ctx) :
    (runTowerConversion left right).target.values (2 : Fin 3) = some (checkObservationTowerDirectedConversion left right) :=
  scheduledTowerConversion_output left right (runTowerConversion left right).trace
    (runTowerConversion left right).terminal

namespace Examples

private def suspendedZero : ObservationTower [] 0 [] :=
  .bind (.inherited (.base natZero)) (.return (.inherited (.base (.var .here))))

private def returnedZero : ObservationTower [] 0 [] :=
  .return (.inherited (.base natZero))

private def program := compileTowerConversion suspendedZero returnedZero

private def replayRoot (nodes : List (Fin 3)) : Option Bool :=
  (ReadyCuts.replay (ReadyCuts.initial program) nodes).bind (fun run => run.val.values (2 : Fin 3))

private def scheduledRoot (left right : ObservationTower [] 0 []) : Option Bool :=
  (runTowerConversion left right).target.values (2 : Fin 3)

private def returnedOne : ObservationTower [] 0 [] :=
  .return (.inherited (.base (natSucc natZero)))

#guard scheduledRoot suspendedZero returnedZero == some true
#guard scheduledRoot suspendedZero returnedOne == some false
#guard replayRoot [0, 1, 2] == some true
#guard replayRoot [1, 0, 2] == some true
#guard (ReadyCuts.replay (ReadyCuts.initial program) ([0, 2, 1] : List (Fin 3))).isNone
#guard (ReadyCuts.replay (ReadyCuts.initial program) ([0, 0] : List (Fin 3))).isNone

end Examples

end NatCubical.DependentVectors
