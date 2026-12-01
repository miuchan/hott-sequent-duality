import ReadyCutRooted

namespace ReadyCuts.DynamicCut

universe u
variable {A : Type u} {B : A → Type u}

/-- A finished argument keeps its actual store, together with the
evidence that the store was reached by ready steps. -/
structure Completed (graph : Rooted A) where
  state : State graph.program
  reachable : ReadyCuts.Reaches (initial graph.program) state
  terminal : ReadyCuts.Terminal state

namespace Completed

def ofRun {graph : Rooted A} (executed : ReadyCuts.Run (initial graph.program)) : Completed graph :=
  ⟨executed.target, executed.trace.reaches, executed.terminal⟩

/-- Read the stored root. The certificate only establishes availability;
it is not used to construct the value. -/
def read {graph : Rooted A} (finished : Completed graph) : A :=
  cast graph.resultType ((finished.state.values graph.root).get
    (Option.isSome_iff_ne_none.mpr (terminal_completed finished.state finished.terminal graph.root)))

theorem read_exact {graph : Rooted A} (finished : Completed graph) :
    finished.read = graph.canonical := by
  have stored := final_values finished.reachable finished.terminal graph.root
  have actual := Option.some_get (Option.isSome_iff_ne_none.mpr
    (terminal_completed finished.state finished.terminal graph.root))
  exact congrArg (cast graph.resultType) (Option.some.inj (actual.trans stored))

theorem unique {graph : Rooted A} (left right : Completed graph) : left = right := by
  have same := (terminal_eq_finished left.reachable left.terminal).trans
    (terminal_eq_finished right.reachable right.terminal).symm
  cases left
  cases right
  cases same
  rfl

end Completed

variable (first : Rooted A) (choose : (a : A) → Rooted (B a))

/-- The continuation's store and node types are indexed by the stored
root of the completed first graph. No continuation store exists in the
argument phase. -/
inductive Configuration where
  | argument (state : State first.program) (history : ReadyCuts.Reaches (initial first.program) state)
  | continuation (head : Completed first) (state : State (choose head.read).program)
      (history : ReadyCuts.Reaches (initial (choose head.read).program) state)

def start : Configuration first choose :=
  .argument (initial first.program) .refl

inductive Step : Configuration first choose → Configuration first choose → Prop
  | argument {left right : State first.program}
      {history : ReadyCuts.Reaches (initial first.program) left} (move : ReadyCuts.Step left right) :
      Step (.argument left history) (.argument right (history.next move))
  | pivot {state : State first.program}
      {history : ReadyCuts.Reaches (initial first.program) state} (terminal : ReadyCuts.Terminal state) :
      Step (.argument state history)
        (.continuation ⟨state, history, terminal⟩ (initial (choose (Completed.read ⟨state, history, terminal⟩)).program) .refl)
  | continuation {head : Completed first} {left right : State (choose head.read).program}
      {history : ReadyCuts.Reaches (initial (choose head.read).program) left} (move : ReadyCuts.Step left right) :
      Step (.continuation head left history) (.continuation head right (history.next move))

def Terminal (state : Configuration first choose) : Prop :=
  ∀ next, ¬ Step first choose state next

private def remaining : Configuration first choose → Nat
  | .argument state _ => (choose first.canonical).program.count + (state.pending.length + 1)
  | .continuation _ state _ => state.pending.length

theorem step_decreases {before next : Configuration first choose} (move : Step first choose before next) :
    remaining first choose next < remaining first choose before := by
  cases move with
  | argument move =>
    exact Nat.add_lt_add_left (Nat.add_lt_add_right (ReadyCuts.step_decreases move) 1) _
  | @pivot state history terminal =>
    have same := Completed.read_exact (⟨state, history, terminal⟩ : Completed first)
    change (initial (choose (Completed.read ⟨state, history, terminal⟩)).program).pending.length <
      (choose first.canonical).program.count + (state.pending.length + 1)
    rw [same]
    simp [initial]
  | continuation move => exact ReadyCuts.step_decreases move

/-- No fixed continuation shape or uniform bound on its size is
required. The argument certificate suffices for the rank at the pivot. -/
theorem strongly_normalizing :
    WellFounded (fun next before => Step first choose before next) :=
  Subrelation.wf (fun {_ _} move => step_decreases first choose move) (measure (remaining first choose)).wf

private theorem argument_has_step (state : State first.program)
    (history : ReadyCuts.Reaches (initial first.program) state) :
    ∃ next, Step first choose (.argument state history) next := by
  classical
  by_cases finished : ReadyCuts.Terminal state
  · exact ⟨_, .pivot finished⟩
  · have edge : ∃ next, ReadyCuts.Step state next := by
      apply Classical.byContradiction
      intro missing
      exact finished (fun next move => missing ⟨next, move⟩)
    obtain ⟨next, move⟩ := edge
    exact ⟨_, .argument move⟩

theorem terminal_continuation (head : Completed first) (state : State (choose head.read).program)
    (history : ReadyCuts.Reaches (initial (choose head.read).program) state) :
    Terminal first choose (.continuation head state history) ↔ ReadyCuts.Terminal state := by
  constructor
  · intro finished next move
    exact finished _ (.continuation move)
  · intro finished next move
    cases move with
    | continuation move => exact finished _ move

inductive Reaches (source : Configuration first choose) : Configuration first choose → Prop
  | refl : Reaches source source
  | next {middle target} : Reaches source middle → Step first choose middle target → Reaches source target

theorem Reaches.trans {source middle target : Configuration first choose}
    (left : Reaches first choose source middle) (right : Reaches first choose middle target) :
    Reaches first choose source target := by
  induction right with
  | refl => exact left
  | next _ step ih => exact ih.next step

private theorem argument_steps {left right : State first.program}
    (history : ReadyCuts.Reaches (initial first.program) left)
    (moves : ReadyCuts.Reaches left right) :
    Reaches first choose (.argument left history) (.argument right (history.trans moves)) := by
  induction moves with
  | refl => exact .refl
  | next _ step ih => exact ih.next (.argument step)

private theorem continuation_steps (head : Completed first) {left right : State (choose head.read).program}
    (history : ReadyCuts.Reaches (initial (choose head.read).program) left)
    (moves : ReadyCuts.Reaches left right) :
    Reaches first choose (.continuation head left history) (.continuation head right (history.trans moves)) := by
  induction moves with
  | refl => exact .refl
  | next _ step ih => exact ih.next (.continuation step)

theorem terminal_unique {left right : Configuration first choose}
    (leftDone : Terminal first choose left) (rightDone : Terminal first choose right) : left = right := by
  cases left with
  | argument state history =>
    obtain ⟨next, move⟩ := argument_has_step first choose state history
    exact (leftDone next move).elim
  | continuation head state history =>
    cases right with
    | argument state history =>
      obtain ⟨next, move⟩ := argument_has_step first choose state history
      exact (rightDone next move).elim
    | continuation other state' history' =>
      have same := Completed.unique head other
      subst other
      have l := terminal_eq_finished history ((terminal_continuation first choose head state history).mp leftDone)
      have r := terminal_eq_finished history' ((terminal_continuation first choose head state' history').mp rightDone)
      cases l.trans r.symm
      rfl

/-- Complete a partial dynamic execution without replaying its
already completed segment. -/
def finish (current : Configuration first choose) :
    {target : Configuration first choose // Reaches first choose current target ∧ Terminal first choose target} :=
  match current with
  | .argument state history =>
    let l := ReadyCuts.run state
    let head : Completed first := ⟨l.target, history.trans l.trace.reaches, l.terminal⟩
    let r := ReadyCuts.run (initial (choose head.read).program)
    ⟨.continuation head r.target r.trace.reaches,
      Reaches.trans first choose
        ((argument_steps first choose history l.trace.reaches).next (.pivot l.terminal))
        (continuation_steps first choose head .refl r.trace.reaches),
      (terminal_continuation first choose head r.target r.trace.reaches).mpr r.terminal⟩
  | .continuation head state history =>
    let r := ReadyCuts.run state
    let tail := history.trans r.trace.reaches
    ⟨.continuation head r.target tail,
      continuation_steps first choose head history r.trace.reaches,
      (terminal_continuation first choose head r.target tail).mpr r.terminal⟩

/-- Arbitrary ready schedules join after the selected continuation.
Each intermediate configuration already certifies its own history. -/
theorem confluent (left right : Configuration first choose) :
    ∃ target, Reaches first choose left target ∧ Reaches first choose right target := by
  let l := finish first choose left
  let r := finish first choose right
  have same := terminal_unique first choose l.property.2 r.property.2
  exact ⟨l.val, l.property.1, same.symm ▸ r.property.1⟩

private theorem ready_one_less {program : Program} {before after : State program}
    (step : ReadyCuts.Step before after) : before.pending.length = after.pending.length + 1 := by
  obtain ⟨node, _, pending, _, erased, _, _⟩ := step.performed
  rw [erased, List.length_erase_of_mem pending]
  have positive := List.length_pos_of_mem pending
  omega

theorem step_cost_exact {before next : Configuration first choose} (move : Step first choose before next) :
    remaining first choose before = remaining first choose next + 1 := by
  cases move with
  | argument move =>
    simp only [remaining]
    rw [ready_one_less move]
    omega
  | @pivot state history terminal =>
    have read := Completed.read_exact (⟨state, history, terminal⟩ : Completed first)
    have pending := congrArg State.pending (terminal_eq_finished history terminal)
    change state.pending = [] at pending
    change (choose first.canonical).program.count + (state.pending.length + 1) =
      (initial (choose (Completed.read ⟨state, history, terminal⟩)).program).pending.length + 1
    rw [read, pending]
    simp [initial]
  | continuation move => exact ready_one_less move

/-- Count scheduler transitions, including the sole administrative
pivot. Individual graph executions are counted separately in Run. -/
inductive Counted : Configuration first choose → Nat → Configuration first choose → Prop
  | refl (state) : Counted state 0 state
  | next {source middle target count} : Counted source count middle →
      Step first choose middle target → Counted source (count + 1) target

theorem Counted.cost {source target : Configuration first choose} {count : Nat}
    (trace : Counted first choose source count target) :
    remaining first choose source = remaining first choose target + count := by
  induction trace with
  | refl => simp
  | next _ step ih =>
    rw [ih, step_cost_exact first choose step]
    omega

theorem terminal_count {state : Configuration first choose} {count : Nat}
    (trace : Counted first choose (start first choose) count state) (done : Terminal first choose state) :
    count = first.program.count + (choose first.canonical).program.count + 1 := by
  have zero : remaining first choose state = 0 := by
    cases state with
    | argument store history =>
      obtain ⟨next, move⟩ := argument_has_step first choose store history
      exact (done next move).elim
    | continuation head store history =>
      have pending := congrArg State.pending (terminal_eq_finished history
        ((terminal_continuation first choose head store history).mp done))
      change store.pending = [] at pending
      simp only [remaining, pending, List.length_nil]
  have counted := Counted.cost first choose trace
  rw [zero, Nat.zero_add] at counted
  simp only [start, remaining, initial, List.length_finRange] at counted
  omega

/-- The output retains its literal argument as a dependent pair. -/
def result {state : Configuration first choose} (done : Terminal first choose state) : (a : A) × B a :=
  match state with
  | .argument left history => False.elim (by
    obtain ⟨next, move⟩ := argument_has_step first choose left history
    exact done next move)
  | .continuation head store history =>
    let finished : Completed (choose head.read) :=
      ⟨store, history, (terminal_continuation first choose head store history).mp done⟩
    ⟨head.read, finished.read⟩

theorem result_exact {state : Configuration first choose} (done : Terminal first choose state) :
    result first choose done = ⟨first.canonical, (choose first.canonical).canonical⟩ := by
  cases state with
  | argument left history =>
    obtain ⟨next, move⟩ := argument_has_step first choose left history
    exact (done next move).elim
  | continuation head store history =>
    let finished : Completed (choose head.read) :=
      ⟨store, history, (terminal_continuation first choose head store history).mp done⟩
    exact (congrArg (Sigma.mk head.read) finished.read_exact).trans
      (congrArg (fun a => (⟨a, (choose a).canonical⟩ : Sigma B)) head.read_exact)

structure Run where
  head : Completed first
  firstNodes : List (Fin first.program.count)
  firstTrace : ReadyCuts.Trace (initial first.program) firstNodes head.state
  tail : Completed (choose head.read)
  nextNodes : List (Fin (choose head.read).program.count)
  nextTrace : ReadyCuts.Trace (initial (choose head.read).program) nextNodes tail.state

/-- Execute the argument first, read its stored value, and only then
instantiate and execute the selected graph. -/
def run : Run first choose :=
  let l := ReadyCuts.run (initial first.program)
  let head : Completed first := .ofRun l
  let r := ReadyCuts.run (initial (choose head.read).program)
  ⟨head, l.nodes, l.trace, .ofRun r, r.nodes, r.trace⟩

namespace Run

def state (executed : Run first choose) : Configuration first choose :=
  .continuation executed.head executed.tail.state executed.tail.reachable

theorem reachable (executed : Run first choose) :
    Reaches first choose (start first choose) executed.state := by
  exact Reaches.trans first choose
    ((argument_steps first choose .refl executed.head.reachable).next (.pivot executed.head.terminal))
    (continuation_steps first choose executed.head .refl executed.tail.reachable)

theorem terminal (executed : Run first choose) : Terminal first choose executed.state :=
  (terminal_continuation first choose executed.head executed.tail.state executed.tail.reachable).mpr
    executed.tail.terminal

def value (executed : Run first choose) : (a : A) × B a :=
  ⟨executed.head.read, executed.tail.read⟩

theorem value_exact (executed : Run first choose) :
    executed.value = ⟨first.canonical, (choose first.canonical).canonical⟩ :=
  result_exact first choose executed.terminal

/-- The recorded node counts include the executed argument and the
selected continuation. The administrative pivot is not a graph node. -/
theorem node_count (executed : Run first choose) :
    executed.firstNodes.length + executed.nextNodes.length =
      first.program.count + (choose executed.head.read).program.count := by
  have left := executed.firstTrace.pending_length
  have right := executed.nextTrace.pending_length
  rw [terminal_eq_finished executed.head.reachable executed.head.terminal] at left
  rw [terminal_eq_finished executed.tail.reachable executed.tail.terminal] at right
  simp only [finished, initial, List.length_nil, Nat.zero_add, List.length_finRange] at left right
  rw [left, right]

end Run

namespace Example

private def branchType (flag : Bool) : Type :=
  Fin (if flag then 2 else 4)

private def branch : (flag : Bool) → Rooted (branchType flag)
  | true => .atom (⟨1, by decide⟩ : Fin 2)
  | false => ((Rooted.atom (0 : Nat)).map Nat.succ).map (fun n =>
      (⟨n % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))

private def positive := run ((Rooted.atom false).map Bool.not) branch
private def negative := run ((Rooted.atom true).map Bool.not) branch

#guard positive.firstNodes.length == 2
#guard positive.nextNodes.length == 1
#guard negative.nextNodes.length == 3
#guard positive.value.1 && (positive.value.2.val == 1)
#guard !negative.value.1 && (negative.value.2.val == 1)

end Example
end ReadyCuts.DynamicCut
