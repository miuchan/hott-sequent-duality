import CubicalScheduledLocalEvaluation
import CubicalDirectedConversion

namespace NatCubical.DependentVectors

open ReadyCuts (Rooted)
open SimpleFunctions (OpenNativeCode SymbolicValuation Ty)

abbrev ObservationField (numbers : Fin v → Nat) (ctx : LocalContext Γ d) :=
  (ordinary : SymbolicValuation v d Γ) → LocalValuation numbers ordinary ctx → TowerValue

private def liftedField (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family) :
    Rooted (ULift.{1} (LocalField numbers ctx family)) :=
  (compileLocalFields numbers term).lift

private theorem liftedField_correct (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family) :
    (liftedField numbers term).canonical =
      ULift.up.{1} (fun ordinary locals => term.eval numbers ordinary locals : LocalField numbers ctx family) := by
  unfold liftedField
  rw [Rooted.canonical_lift, compileLocalFields_correct]

/-- Build a graph for every observation and its continuation. The binding
    handler supplies the computed index to the compiled tail closure. -/
def compileTowerFields (numbers : Fin v → Nat) :
    ObservationTower Γ d ctx → Rooted (ObservationField numbers ctx)
  | .return (family := family) term =>
    (liftedField numbers term).map fun field ordinary locals =>
      ⟨family.eval numbers ordinary, field.down ordinary locals⟩
  | .bindOf index tail extension =>
    (liftedField numbers index).map₂ (compileTowerFields numbers tail) fun field next ordinary locals =>
      let n := field.down ordinary locals
      next (ordinary.extend (A := .nat) n)
        (LocalValuation.castContext (LocalValuation.weaken locals n) extension)

theorem compileTowerFields_correct (numbers : Fin v → Nat) (tower : ObservationTower Γ d ctx) :
    (compileTowerFields numbers tower).canonical = fun ordinary locals => tower.eval numbers ordinary locals := by
  induction tower with
  | «return» term =>
    simp only [compileTowerFields, Rooted.canonical_map, liftedField_correct, ObservationTower.eval]
  | bindOf index tail extension ih =>
    simp only [compileTowerFields, Rooted.canonical_map₂, ObservationTower.eval, ih]
    erw [liftedField_correct numbers index]

theorem compileTowerFields_terminal (numbers : Fin v → Nat) (tower : ObservationTower Γ d ctx)
    {state : ReadyCuts.State (compileTowerFields numbers tower).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileTowerFields numbers tower).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileTowerFields numbers tower
    (state.values graph.root).map (cast graph.resultType) =
      some (fun ordinary locals => tower.eval numbers ordinary locals) :=
  ((compileTowerFields numbers tower).terminal_value reached terminal).trans
    (congrArg some (compileTowerFields_correct numbers tower))

theorem compileTowerFields_respects (numbers : Fin v → Nat)
    {left right : ObservationTower Γ d ctx} (same : ObservationTowerDirectedConversion left right) :
    (compileTowerFields numbers left).canonical = (compileTowerFields numbers right).canonical := by
  rw [compileTowerFields_correct, compileTowerFields_correct]
  exact funext fun ordinary => funext fun locals => same.eval_eq numbers ordinary locals

namespace Examples

private def source : LocalContext [] 0 := [.base .nat]

private def observedTwice : ObservationTower [] 0 source :=
  .bind (.var .here)
    (.bind (.inherited (.base (natSucc (.var .here))))
      (.return (.replicate (.var .here) (.inherited (.base (.var (.there .here)))))))

private def emptyOrdinary : SymbolicValuation 0 0 [] := fun {_} name => nomatch name

private def oneLocal : LocalValuation Fin.elim0 emptyOrdinary source :=
  fun {_} name => match name with
    | .here => (natSucc natZero : NatIndex [] 0).evalSymbolic emptyOrdinary

private def graph := compileTowerFields Fin.elim0 observedTwice

private def expected : TowerValue :=
  ⟨Fin 2 → OpenNativeCode 0 0, fun _ => (natSucc natZero : NatIndex [] 0).evalSymbolic emptyOrdinary⟩

example : graph.canonical emptyOrdinary oneLocal = expected := by
  unfold graph
  rw [compileTowerFields_correct]
  rfl

private def checkedReplay : Bool :=
  let initial := ReadyCuts.initial graph.program
  (ReadyCuts.replay initial (ReadyCuts.run initial).nodes).isSome

#guard checkedReplay

end Examples

end NatCubical.DependentVectors
