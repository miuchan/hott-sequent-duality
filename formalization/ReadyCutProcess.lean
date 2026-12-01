import ReadyCutDynamic
import CubicalParallelBeta

namespace ReadyCuts

open NatCubical.SimpleFunctions (ReductionPath)
open DynamicCut (Completed)

universe u v w

/-- A finite computation whose next preparation may depend on a value
actually read from a finished ready graph. -/
inductive Process (R : Type u) : Type (max u (v + 1)) where
  | done (value : R)
  | delay (prepare : Unit → Process R)
  | visit {A : Type v} (graph : Rooted A) (resume : A → Process R)

namespace Process

variable {R : Type u} {S : Type w}

def bind : Process.{u,v} R → (R → Process.{w,v} S) → Process.{w,v} S
  | .done value, next => next value
  | .delay prepare, next => .delay fun token => (prepare token).bind next
  | .visit graph resume, next => .visit graph fun value => (resume value).bind next

def checkedBind (first : Process.{u,v} (Option R)) (next : R → Process.{w,v} (Option S)) :
    Process.{w,v} (Option S) :=
  first.bind fun
    | none => .done none
    | some value => next value

/-- Denotation of the successful or rejecting normal result. -/
def result : Process.{u,v} R → R
  | .done value => value
  | .delay prepare => (prepare ()).result
  | .visit graph resume => (resume graph.canonical).result

theorem result_bind : (first : Process.{u,v} R) → (next : R → Process.{w,v} S) →
    (first.bind next).result = (next first.result).result
  | .done _, _ => rfl
  | .delay prepare, next => result_bind (prepare ()) next
  | .visit graph resume, next => result_bind (resume graph.canonical) next

theorem result_checkedBind (first : Process.{u,v} (Option R)) (next : R → Process.{w,v} (Option S)) :
    (first.checkedBind next).result = first.result.bind (fun value => (next value).result) := by
  unfold checkedBind
  rw [result_bind]
  cases first.result <;> rfl

def run : Process.{u,v} R → R
  | .done value => value
  | .delay prepare => (prepare ()).run
  | .visit graph resume =>
    let complete := Completed.ofRun (ReadyCuts.run (ReadyCuts.initial graph.program))
    (resume complete.read).run

theorem run_exact : (process : Process.{u,v} R) → process.run = process.result
  | .done _ => rfl
  | .delay prepare => run_exact (prepare ())
  | .visit graph resume => by
    let complete := Completed.ofRun (ReadyCuts.run (ReadyCuts.initial graph.program))
    change (resume complete.read).run = (resume graph.canonical).result
    rw [complete.read_exact]
    exact run_exact (resume graph.canonical)

inductive State (R : Type u) : Type (max u (v + 1)) where
  | prepare (process : Process.{u,v} R)
  | running {A : Type v} (graph : Rooted A) (resume : A → Process.{u,v} R)
      (store : ReadyCuts.State graph.program) (reached : Reaches (initial graph.program) store)
  | finished (value : R)

private def read {A : Type v} {graph : Rooted A} {store : ReadyCuts.State graph.program}
    (reached : Reaches (initial graph.program) store) (terminal : ReadyCuts.Terminal store) : A :=
  (Completed.mk store reached terminal).read

private theorem read_exact {A : Type v} {graph : Rooted A} {store : ReadyCuts.State graph.program}
    (reached : Reaches (initial graph.program) store) (terminal : ReadyCuts.Terminal store) :
    read reached terminal = graph.canonical :=
  (Completed.mk store reached terminal).read_exact

/-- Both preparation and the return to a continuation take a step.
The only nondeterministic rules are the allowed ready steps of the active graph. -/
inductive Step : State.{u,v} R → State.{u,v} R → Prop where
  | suspend (prepare : Unit → Process.{u,v} R) : Step (.prepare (.delay prepare)) (.prepare (prepare ()))
  | launch {A : Type v} (graph : Rooted A) (resume : A → Process.{u,v} R) :
      Step (.prepare (.visit graph resume)) (.running graph resume (initial graph.program) .refl)
  | node {A : Type v} {graph : Rooted A} {resume : A → Process.{u,v} R}
      {source target : ReadyCuts.State graph.program} {reached : Reaches (initial graph.program) source}
      (move : ReadyCuts.Step source target) :
      Step (.running graph resume source reached) (.running graph resume target (reached.next move))
  | resume {A : Type v} {graph : Rooted A} {next : A → Process.{u,v} R}
      {store : ReadyCuts.State graph.program} {reached : Reaches (initial graph.program) store}
      (terminal : ReadyCuts.Terminal store) :
      Step (.running graph next store reached) (.prepare (next (read reached terminal)))
  | finish (value : R) : Step (.prepare (.done value)) (.finished value)

/-- Count source preparation, graph steps, returns, and the final transition. -/
def budget : Process.{u,v} R → Nat
  | .done _ => 1
  | .delay prepare => (prepare ()).budget + 1
  | .visit graph resume => graph.program.count + (resume graph.canonical).budget + 2

def rank : State.{u,v} R → Nat
  | .prepare process => process.budget
  | .running graph resume store _ => store.pending.length + (resume graph.canonical).budget + 1
  | .finished _ => 0

theorem step_cost {first next : State.{u,v} R} (move : Step first next) : rank first = rank next + 1 := by
  cases move with
  | suspend => simp [rank, budget]
  | launch => simp [rank, budget, initial]
  | @node _ _ _ source target _ move =>
    obtain ⟨index, _, pending, _, erased, _, _⟩ := move.performed
    have exactSize : target.pending.length = source.pending.length - 1 := by
      rw [erased, List.length_erase_of_mem pending]
    have nonempty := List.length_pos_of_mem pending
    simp only [rank]
    omega
  | @resume _ graph _ store reached stopped =>
    have empty : store.pending = [] := congrArg ReadyCuts.State.pending (terminal_eq_finished reached stopped)
    simp [rank, read_exact _ stopped, empty]
  | finish => simp [rank, budget]

theorem stronglyNormalizing : WellFounded (fun next first : State.{u,v} R => Step first next) :=
  Subrelation.wf (fun {next first} move => by
    show rank next < rank first
    rw [step_cost move]
    exact Nat.lt_succ_self _) (measure rank).wf

def State.result : State.{u,v} R → R
  | .prepare process => process.result
  | .running graph resume _ _ => (resume graph.canonical).result
  | .finished value => value

theorem Step.result_exact {first next : State.{u,v} R} (move : Step first next) : next.result = first.result := by
  cases move with
  | resume stopped => simp only [State.result, read_exact _ stopped]
  | _ => rfl

abbrev Steps := ReductionPath (Step (R := R))

theorem steps_result_exact {first next : State.{u,v} R} (steps : Steps first next) : next.result = first.result := by
  induction steps with
  | refl => rfl
  | more move _ ih => exact ih.trans move.result_exact

def Terminal (state : State.{u,v} R) : Prop :=
  ∀ next, ¬Step state next

theorem terminal_iff_finished (state : State.{u,v} R) :
    Terminal state ↔ state = .finished state.result := by
  constructor
  · intro done
    cases state with
    | finished => rfl
    | prepare process =>
      cases process with
      | done value => exact (done _ (.finish value)).elim
      | delay prepare => exact (done _ (.suspend prepare)).elim
      | visit graph resume => exact (done _ (.launch graph resume)).elim
    | running graph resume store reached =>
      have stopped : ReadyCuts.Terminal store := fun _ move => done _ (.node move)
      exact (done _ (.resume stopped)).elim
  · intro equal next move
    rw [equal] at move
    cases move

private theorem first_ready {program : Program} {source target : ReadyCuts.State program} {nodes}
    (trace : Trace source nodes target) (stopped : ReadyCuts.Terminal target) :
    ReadyCuts.Terminal source ∨ ∃ next, ReadyCuts.Step source next := by
  cases trace with
  | nil => exact .inl stopped
  | cons ready _ => exact .inr ⟨_, advance_step ready⟩

theorem first_step (state : State.{u,v} R) :
    state = .finished state.result ∨ ∃ next, Step state next := by
  cases state with
  | finished => exact .inl rfl
  | prepare process =>
    cases process with
    | done value => exact .inr ⟨_, .finish value⟩
    | delay prepare => exact .inr ⟨_, .suspend prepare⟩
    | visit graph resume => exact .inr ⟨_, .launch graph resume⟩
  | running _ _ store _ =>
    let run := ReadyCuts.run store
    rcases first_ready run.trace run.terminal with stopped | ⟨_, move⟩
    · exact .inr ⟨_, .resume stopped⟩
    · exact .inr ⟨_, .node move⟩

theorem reaches_finished (state : State.{u,v} R) : Steps state (.finished state.result) := by
  induction state using stronglyNormalizing.induction with
  | h current earlier =>
    rcases first_step current with done | ⟨next, move⟩
    · rw [done]
      exact .refl _
    · exact .more move (move.result_exact ▸ earlier next move)

theorem confluent {state left right : State.{u,v} R} (first : Steps state left) (second : Steps state right) :
    ∃ target, Steps left target ∧ Steps right target := by
  refine ⟨.finished state.result, ?_, ?_⟩
  · rw [← steps_result_exact first]
    exact reaches_finished left
  · rw [← steps_result_exact second]
    exact reaches_finished right

theorem terminal_output {process : Process.{u,v} R} {state : State.{u,v} R}
    (path : Steps (.prepare process) state) (stopped : Terminal state) :
    state = .finished process.run :=
  ((terminal_iff_finished state).mp stopped).trans
    (congrArg State.finished ((steps_result_exact path).trans process.run_exact.symm))

inductive Counted : State.{u,v} R → Nat → State.{u,v} R → Prop where
  | refl (state : State.{u,v} R) : Counted state 0 state
  | more : Step first next → Counted next count final → Counted first (count + 1) final

theorem Steps.counted {first final : State.{u,v} R} (steps : Steps first final) :
    ∃ count, Counted first count final := by
  induction steps with
  | refl => exact ⟨0, .refl _⟩
  | more move _ ih =>
    obtain ⟨count, path⟩ := ih
    exact ⟨count + 1, .more move path⟩

private theorem Counted.cost {first final : State.{u,v} R} {count : Nat} (path : Counted first count final) :
    rank first = rank final + count := by
  induction path with
  | refl => simp
  | more move _ ih => rw [step_cost move, ih, Nat.add_assoc]

theorem terminal_cost {process : Process.{u,v} R} {final : State.{u,v} R} {count : Nat}
    (path : Counted (.prepare process) count final) (stopped : Terminal final) : count = process.budget := by
  have cost := path.cost
  rw [(terminal_iff_finished final).mp stopped] at cost
  simpa only [rank, Nat.zero_add] using cost.symm

end Process
end ReadyCuts
