import Std

namespace ReadyCuts

/-- A topologically ordered finite graph. Each node has its own result type. -/
structure Program where
  count : Nat
  Value : Fin count → Type u
  dependencies : Fin count → List (Fin count)
  earlier : ∀ i j, j ∈ dependencies i → j.val < i.val
  evaluate : (i : Fin count) → ((j : Fin count) → j ∈ dependencies i → Value j) → Value i

def canonical (program : Program) (i : Fin program.count) : program.Value i :=
  program.evaluate i (fun j _hj => canonical program j)
termination_by i.val
decreasing_by exact program.earlier i j _hj

structure State (program : Program) where
  pending : List (Fin program.count)
  values : (i : Fin program.count) → Option (program.Value i)
  nodup : pending.Nodup
  pending_iff_missing : ∀ i, i ∈ pending ↔ values i = none

def initial (program : Program) : State program where
  pending := List.finRange program.count
  values := fun _ => none
  nodup := List.nodup_finRange _
  pending_iff_missing := fun i => ⟨fun _ => rfl, fun _ => List.mem_finRange i⟩

/-- A move consumes one pending node after all its dependencies are available. -/
structure Step {program : Program} (source target : State program) : Prop where
  performed :
    ∃ (i : Fin program.count)
      (inputs : (j : Fin program.count) → j ∈ program.dependencies i → program.Value j),
      i ∈ source.pending ∧
      (∀ j hj, source.values j = some (inputs j hj)) ∧
      target.pending = source.pending.erase i ∧
      target.values i = some (program.evaluate i inputs) ∧
      (∀ j, j ≠ i → target.values j = source.values j)

inductive Reaches {program : Program} (source : State program) : State program → Prop
  | refl : Reaches source source
  | next {middle target} : Reaches source middle → Step middle target → Reaches source target

def Coherent {program : Program} (state : State program) : Prop :=
  ∀ i v, state.values i = some v → v = canonical program i

def Terminal {program : Program} (state : State program) : Prop :=
  ∀ target, ¬Step state target

theorem step_decreases {program : Program} {source target : State program}
    (step : Step source target) : target.pending.length < source.pending.length := by
  obtain ⟨i, _, hi, _, hp, _, _⟩ := step.performed
  rw [hp, List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

/-- The reverse step relation is well founded, so ready evaluation has no infinite run. -/
theorem strongly_normalizing (program : Program) :
    WellFounded (fun target source : State program => Step source target) :=
  Subrelation.wf (fun {_ _} step => step_decreases step)
    (measure (fun state : State program => state.pending.length)).wf

theorem step_preserves_values {program : Program} {source target : State program}
    (coherent : Coherent source) (step : Step source target) : Coherent target := by
  obtain ⟨node, inputs, _, available, _, result, unchanged⟩ := step.performed
  intro i v stored
  by_cases hi : i = node
  · subst i
    have correctInputs : inputs = (fun j _ => canonical program j) := by
      funext j hj
      exact coherent j (inputs j hj) (available j hj)
    rw [result, Option.some.injEq, correctInputs] at stored
    rw [canonical.eq_def]
    exact stored.symm
  · exact coherent i v ((unchanged i hi).symm.trans stored)

theorem reachable_coherent {program : Program} {state : State program}
    (reaches : Reaches (initial program) state) : Coherent state := by
  induction reaches with
  | refl => intro i v h; cases h
  | next _ step coherent => exact step_preserves_values coherent step

def executeReady {program : Program} (state : State program) (i : Fin program.count)
    (pending : i ∈ state.pending)
    (available : ∀ j, j ∈ program.dependencies i → state.values j ≠ none) :
    { target : State program // Step state target } := by
  let inputs : (j : Fin program.count) → j ∈ program.dependencies i → program.Value j :=
    fun j hj => (state.values j).get (Option.isSome_iff_ne_none.mpr (available j hj))
  let nextValues (j : Fin program.count) : Option (program.Value j) :=
    if h : j = i then some (h.symm ▸ program.evaluate i inputs) else state.values j
  let target : State program :=
    { pending := state.pending.erase i
      values := nextValues
      nodup := state.nodup.erase i
      pending_iff_missing := fun j => by
        rw [state.nodup.mem_erase_iff]
        by_cases h : j = i
        · subst j
          simp [nextValues]
        · simpa [nextValues, h] using state.pending_iff_missing j }
  refine ⟨target, ⟨i, inputs, pending, ?_, rfl, ?_, ?_⟩⟩
  · intro j hj
    exact (Option.some_get _).symm
  · simp [target, nextValues]
  · intro j hj
    simp [target, nextValues, hj]

theorem ready_step {program : Program} (state : State program) (i : Fin program.count)
    (pending : i ∈ state.pending)
    (available : ∀ j, j ∈ program.dependencies i → state.values j ≠ none) :
    ∃ target, Step state target :=
  ⟨(executeReady state i pending available).val, (executeReady state i pending available).property⟩

theorem terminal_completed {program : Program} (state : State program)
    (terminal : Terminal state) (i : Fin program.count) : state.values i ≠ none := by
  have completed (n : Nat) : ∀ h : n < program.count, state.values ⟨n, h⟩ ≠ none := by
    induction n using Nat.strongRecOn with
    | ind n earlier =>
      intro valid missing
      let node : Fin program.count := ⟨n, valid⟩
      have pending := (state.pending_iff_missing node).mpr missing
      have available (j : Fin program.count) (hj : j ∈ program.dependencies node) :
          state.values j ≠ none :=
        earlier j.val (program.earlier node j hj) j.isLt
      obtain ⟨target, step⟩ := ready_step state node pending available
      exact terminal target step
  exact completed i.val i.isLt

theorem final_values {program : Program} {state : State program}
    (reaches : Reaches (initial program) state) (terminal : Terminal state) (i : Fin program.count) :
    state.values i = some (canonical program i) := by
  cases h : state.values i with
  | none => exact (terminal_completed state terminal i h).elim
  | some value =>
    have correct := reachable_coherent reaches i value h
    exact congrArg some correct

theorem Reaches.trans {program : Program} {source middle target : State program}
    (first : Reaches source middle) (rest : Reaches middle target) : Reaches source target := by
  induction rest with
  | refl => exact first
  | next _ step reaches => exact reaches.next step

theorem reaches_terminal {program : Program} (state : State program) :
    ∃ target, Reaches state target ∧ Terminal target := by
  classical
  induction state using (strongly_normalizing program).induction with
  | h state earlier =>
    by_cases available : ∃ next, Step state next
    · obtain ⟨next, step⟩ := available
      obtain ⟨target, rest, finished⟩ := earlier next step
      exact ⟨target, (Reaches.refl.next step).trans rest, finished⟩
    · exact ⟨state, .refl, fun target step => available ⟨target, step⟩⟩

def finished (program : Program) : State program where
  pending := []
  values := fun i => some (canonical program i)
  nodup := List.nodup_nil
  pending_iff_missing := fun _ => by simp

theorem terminal_eq_finished {program : Program} {state : State program}
    (reaches : Reaches (initial program) state) (terminal : Terminal state) :
    state = finished program := by
  have hp : state.pending = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact terminal_completed state terminal i ((state.pending_iff_missing i).mp hi)
  have hv : state.values = (finished program).values := by
    funext i
    exact final_values reaches terminal i
  cases state
  simp only [finished] at hp hv ⊢
  cases hp
  cases hv
  rfl

/-- Two schedules from the initial state can both continue to the same finished state. -/
theorem confluent_from_initial {program : Program} {left right : State program}
    (left_reaches : Reaches (initial program) left) (right_reaches : Reaches (initial program) right) :
    Reaches left (finished program) ∧ Reaches right (finished program) := by
  obtain ⟨left_end, left_rest, left_terminal⟩ := reaches_terminal left
  obtain ⟨right_end, right_rest, right_terminal⟩ := reaches_terminal right
  rw [terminal_eq_finished (left_reaches.trans left_rest) left_terminal] at left_rest
  rw [terminal_eq_finished (right_reaches.trans right_rest) right_terminal] at right_rest
  exact ⟨left_rest, right_rest⟩

namespace Tape

private def previous (i : Fin count) : Fin count :=
  ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private def dependencies (i : Fin count) : List (Fin count) :=
  if i.val = 0 then [] else [previous i]

/-- Compile a chain of unary handlers to the ready-cut dependency graph. -/
def program (start : α) (handlers : List (α → α)) : Program where
  count := handlers.length + 1
  Value := fun _ => α
  dependencies := dependencies
  earlier := by
    intro i j member
    by_cases zero : i.val = 0
    · simp [dependencies, zero] at member
    · have predecessor : j = previous i := by simpa [dependencies, zero] using member
      subst j
      change i.val - 1 < i.val
      omega
  evaluate i input :=
    if h : i.val = 0 then start
    else
      let k := i.val - 1
      have valid : k < handlers.length := by have := i.isLt; dsimp [k]; omega
      handlers[k] (input (previous i) (by simp [dependencies, h]))

theorem value_at (start : α) (handlers : List (α → α)) (i : Fin (handlers.length + 1)) :
    canonical (program start handlers) i =
      (handlers.take i.val).foldl (fun state next => next state) start := by
  have prefix_value (k : Nat) (bound : k < handlers.length + 1) :
      canonical (program start handlers) ⟨k, bound⟩ =
        (handlers.take k).foldl (fun state next => next state) start := by
    induction k with
    | zero =>
      rw [canonical.eq_def]
      simp [program]
    | succ k ih =>
      have valid : k < handlers.length := by omega
      rw [canonical.eq_def]
      change handlers[k] (canonical (program start handlers) ⟨k, by
        change k < handlers.length + 1
        omega⟩) = _
      rw [ih (by omega), List.take_succ_eq_append_getElem valid, List.foldl_append]
      rfl
  exact prefix_value i.val i.isLt

end Tape

end ReadyCuts
