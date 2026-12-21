import ReadyCuts

namespace ReadyCuts

structure Ready {program : Program} (state : State program) (node : Fin program.count) : Prop where
  pending : node ∈ state.pending
  available : ∀ dependency, dependency ∈ program.dependencies node → state.values dependency ≠ none

def availableB {program : Program} (state : State program) (node : Fin program.count) : Bool :=
  (program.dependencies node).all (fun dependency => (state.values dependency).isSome)

theorem availableB_iff {program : Program} (state : State program) (node : Fin program.count) :
    availableB state node = true ↔
      ∀ dependency, dependency ∈ program.dependencies node → state.values dependency ≠ none := by
  simp [availableB, List.all_eq_true, Option.isSome_iff_ne_none]

instance {program : Program} (state : State program) (node : Fin program.count) :
    Decidable (Ready state node) :=
  decidable_of_iff (node ∈ state.pending ∧ availableB state node = true)
    ⟨fun ⟨pending, available⟩ => ⟨pending, (availableB_iff state node).mp available⟩,
      fun ready => ⟨ready.pending, (availableB_iff state node).mpr ready.available⟩⟩

def advance {program : Program} {state : State program} {node : Fin program.count}
    (ready : Ready state node) : State program :=
  (executeReady state node ready.pending ready.available).val

theorem advance_step {program : Program} {state : State program} {node : Fin program.count}
    (ready : Ready state node) : Step state (advance ready) :=
  (executeReady state node ready.pending ready.available).property

theorem advance_pending {program : Program} {state : State program} {node : Fin program.count}
    (ready : Ready state node) : (advance ready).pending = state.pending.erase node := rfl

theorem advance_values {program : Program} {state : State program} {node dependency : Fin program.count}
    (ready : Ready state node) (other : dependency ≠ node) :
    (advance ready).values dependency = state.values dependency := by
  simp [advance, executeReady, other]

private theorem state_eq {program : Program} {left right : State program}
    (pending : left.pending = right.pending) (values : left.values = right.values) : left = right := by
  cases left
  cases right
  rw [State.mk.injEq]
  exact ⟨pending, values⟩

private theorem pending_dependency_ne {program : Program} {state : State program}
    {pending node dependency : Fin program.count} (member : pending ∈ state.pending)
    (ready : Ready state node) (uses : dependency ∈ program.dependencies node) :
    dependency ≠ pending := by
  intro equal
  subst dependency
  exact ready.available pending uses ((state.pending_iff_missing pending).mp member)

private theorem ready_after {program : Program} {state : State program}
    {first second : Fin program.count} (a : Ready state first) (b : Ready state second) (distinct : second ≠ first) :
    Ready (advance a) second := by
  refine ⟨?_, ?_⟩
  · rw [advance_pending a, List.mem_erase_of_ne distinct]
    exact b.pending
  · intro dependency uses
    rw [advance_values a (pending_dependency_ne a.pending b uses)]
    exact b.available dependency uses

private theorem advance_result {program : Program} {state : State program} {node : Fin program.count}
    (ready : Ready state node) :
    (advance ready).values node = some (program.evaluate node (fun dependency uses =>
      (state.values dependency).get (Option.isSome_iff_ne_none.mpr (ready.available dependency uses)))) := by
  simp [advance, executeReady]

private theorem independent_result {program : Program} {state : State program}
    {first second : Fin program.count} (a : Ready state first) (b : Ready state second)
    (bAfter : Ready (advance a) second) :
    (advance bAfter).values second = (advance b).values second := by
  rw [advance_result bAfter, advance_result b]
  apply congrArg some
  apply congrArg (program.evaluate second)
  funext dependency uses
  apply Option.some.inj
  exact (Option.some_get _).trans
    ((advance_values a (pending_dependency_ne a.pending b uses)).trans (Option.some_get _).symm)

/-- A trace records the actual nodes consumed by a run, not just its end state. -/
inductive Trace {program : Program} :
    State program → List (Fin program.count) → State program → Prop
  | nil (state : State program) : Trace state [] state
  | cons {state finalState : State program} {node : Fin program.count} {rest : List (Fin program.count)}
      (ready : Ready state node) (tail : Trace (advance ready) rest finalState) :
      Trace state (node :: rest) finalState

theorem Trace.reaches {program : Program} {source target : State program} {nodes : List (Fin program.count)}
    (trace : Trace source nodes target) : Reaches source target := by
  induction trace with
  | nil => exact .refl
  | cons ready _ ih => exact (Reaches.refl.next (advance_step ready)).trans ih

theorem Trace.pending_length {program : Program} {source target : State program} {nodes : List (Fin program.count)}
    (trace : Trace source nodes target) : target.pending.length + nodes.length = source.pending.length := by
  induction trace with
  | nil => simp
  | cons ready _ ih =>
    rw [advance_pending ready, List.length_erase_of_mem ready.pending] at ih
    have := List.length_pos_of_mem ready.pending
    simp only [List.length_cons]
    omega

/-- Two distinct enabled nodes read the same inputs in either order. -/
theorem swap_ready {program : Program} {state : State program} {first second : Fin program.count}
    (a : Ready state first) (b : Ready state second) (distinct : first ≠ second) :
    ∃ target, Trace state [first, second] target ∧ Trace state [second, first] target := by
  let bAfter := ready_after a b (Ne.symm distinct)
  let aAfter := ready_after b a distinct
  have sameState : advance bAfter = advance aAfter := by
    apply state_eq
    · simp only [advance_pending]
      exact List.erase_comm first second
    · funext node
      by_cases hFirst : node = first
      · subst node
        exact (advance_values bAfter distinct).trans (independent_result b a aAfter).symm
      · by_cases hSecond : node = second
        · subst node
          exact (independent_result a b bAfter).trans (advance_values aAfter hFirst).symm
        · rw [advance_values bAfter hSecond, advance_values a hFirst,
              advance_values aAfter hFirst, advance_values b hSecond]
  refine ⟨advance bAfter, .cons a (.cons bAfter (.nil _)), ?_⟩
  rw [sameState]
  exact .cons b (.cons aAfter (.nil _))

theorem step_is_advance {program : Program} {source target : State program}
    (step : Step source target) : ∃ node, ∃ ready : Ready source node, target = advance ready := by
  obtain ⟨node, inputs, pending, available, pendingAfter, stored, unchanged⟩ := step.performed
  let ready : Ready source node := ⟨pending, fun dep member missing => by
    rw [available dep member] at missing
    cases missing⟩
  refine ⟨node, ready, ?_⟩
  have pendingEq : target.pending = (advance ready).pending :=
    pendingAfter.trans (advance_pending ready).symm
  have valuesEq : target.values = (advance ready).values := by
    funext i
    by_cases same : i = node
    · subst i
      have inputEq : (fun dep member => (source.values dep).get
            (Option.isSome_iff_ne_none.mpr (ready.available dep member))) = inputs := by
        funext dep member
        exact Option.some.inj ((Option.some_get _).trans (available dep member))
      simpa [advance, executeReady, inputEq] using stored
    · exact (unchanged i same).trans (advance_values ready same).symm
  exact state_eq pendingEq valuesEq

theorem Reaches.hasTrace {program : Program} {source target : State program}
    (reaches : Reaches source target) : ∃ nodes, Trace source nodes target := by
  have appendStep {start last next : State program} {nodes : List (Fin program.count)}
      (trace : Trace start nodes last) (step : Step last next) :
      ∃ node, Trace start (nodes ++ [node]) next := by
    induction trace with
    | nil state =>
      obtain ⟨node, ready, rfl⟩ := step_is_advance step
      exact ⟨node, .cons ready (.nil _)⟩
    | cons ready _ ih =>
      obtain ⟨node, tail⟩ := ih step
      exact ⟨node, .cons ready tail⟩
  induction reaches with
  | refl => exact ⟨[], .nil _⟩
  | next _ step ih =>
    obtain ⟨nodes, trace⟩ := ih
    obtain ⟨node, extended⟩ := appendStep trace step
    exact ⟨nodes ++ [node], extended⟩

/-- Replay a proposed schedule, rejecting a repeated, absent or blocked node. -/
def replay {program : Program} (state : State program) (nodes : List (Fin program.count)) :
    Option { target : State program // Trace state nodes target } :=
  match nodes with
  | [] => some ⟨state, .nil state⟩
  | node :: rest =>
    if ready : Ready state node then
      (replay (advance ready) rest).map (fun checked => ⟨checked.val, .cons ready checked.property⟩)
    else none

theorem Trace.replay_eq {program : Program} {source target : State program} {nodes : List (Fin program.count)}
    (trace : Trace source nodes target) : replay source nodes = some ⟨target, trace⟩ := by
  induction trace with
  | nil => rfl
  | cons ready _ ih =>
    simp only [replay, dite_eq_left ready, ih, Option.map_some]

private inductive ReadyChoice {program : Program} (state : State program) where
  | next (node : Fin program.count) (ready : Ready state node)
  | finished (terminal : Terminal state)

private def chooseReady {program : Program} (state : State program) : ReadyChoice state := by
  let candidate := state.pending.find? (availableB state)
  exact match result : candidate with
  | some node =>
    .next node ⟨List.mem_of_find?_eq_some result,
      (availableB_iff state node).mp (List.find?_some result)⟩
  | none => .finished (fun target step => by
    obtain ⟨node, ready, _⟩ := step_is_advance step
    exact (List.find?_eq_none.mp result) node ready.pending
      ((availableB_iff state node).mpr ready.available))

structure Run {program : Program} (source : State program) where
  nodes : List (Fin program.count)
  target : State program
  trace : Trace source nodes target
  terminal : Terminal target

/-- Find and execute ready nodes until no pending node remains. -/
def run {program : Program} (state : State program) : Run state :=
  match chooseReady state with
  | .next node ready =>
    let rest := run (advance ready)
    ⟨node :: rest.nodes, rest.target, .cons ready rest.trace, rest.terminal⟩
  | .finished terminal => ⟨[], state, .nil state, terminal⟩
termination_by state.pending.length
decreasing_by exact step_decreases (advance_step ready)

theorem Run.nodes_length {program : Program} {source : State program} (result : Run source) :
    result.nodes.length = source.pending.length := by
  have empty : result.target.pending = [] := List.eq_nil_iff_forall_not_mem.mpr fun node member =>
    terminal_completed result.target result.terminal node ((result.target.pending_iff_missing node).mp member)
  simpa [empty] using result.trace.pending_length

theorem Run.target_eq_finished {program : Program} {source : State program}
    (reached : Reaches (initial program) source) (result : Run source) :
    result.target = finished program :=
  terminal_eq_finished (reached.trans result.trace.reaches) result.terminal

end ReadyCuts
