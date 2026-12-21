import ReadyCutProcess

namespace ReadyCuts

open NatCubical.SimpleFunctions (ReductionPath)

universe u v

/-- Typed work with independent branches and value-dependent continuations. -/
inductive Task : Type u → Type (max (u + 1) (v + 1)) where
  | done {R : Type u} (value : R) : Task R
  | delay {R : Type u} (prepare : Unit → Task R) : Task R
  | sequential {R : Type u} (process : Process.{u,v} R) : Task R
  | bind {A R : Type u} (work : Task A) (next : A → Task R) : Task R
  | fork {A B R : Type u} (left : Task A) (right : Task B) (combine : A → B → Task R) : Task R

namespace Task

variable {R A B : Type u}

def checkedBind (work : Task.{u,v} (Option A)) (next : A → Task.{u,v} (Option R)) :
    Task.{u,v} (Option R) :=
  .bind work fun
    | none => .done none
    | some value => next value

def whenBoth (combine : A → B → Task.{u,v} (Option R)) : Option A → Option B → Task.{u,v} (Option R)
  | some a, some b => combine a b
  | _, _ => .done none

def checkedFork (left : Task.{u,v} (Option A)) (right : Task.{u,v} (Option B))
    (combine : A → B → Task.{u,v} (Option R)) : Task.{u,v} (Option R) :=
  .fork left right (whenBoth combine)

def read {G : Type} (graph : Rooted G) (next : G → Task.{u,0} R) : Task.{u,0} R :=
  .bind (.sequential (.visit graph (fun value => .done (ULift.up.{u} value)))) fun stored => next stored.down

def result : {R : Type u} → Task.{u,v} R → R
  | _, .done value => value
  | _, .delay prepare => (prepare ()).result
  | _, .sequential process => process.result
  | _, .bind work next => (next work.result).result
  | _, .fork left right combine => (combine left.result right.result).result

theorem result_checkedBind (work : Task.{u,v} (Option A)) (next : A → Task.{u,v} (Option R)) :
    (work.checkedBind next).result = work.result.bind (fun value => (next value).result) := by
  simp only [checkedBind, result]
  cases work.result <;> rfl

theorem result_checkedFork (left : Task.{u,v} (Option A)) (right : Task.{u,v} (Option B))
    (combine : A → B → Task.{u,v} (Option R)) :
    (left.checkedFork right combine).result =
      left.result.bind (fun a => right.result.bind (fun b => (combine a b).result)) := by
  simp only [checkedFork, result]
  cases left.result <;> cases right.result <;> rfl

theorem result_read {G : Type} (graph : Rooted G) (next : G → Task.{u,0} R) :
    (read graph next).result = (next graph.canonical).result := rfl

def run : {R : Type u} → Task.{u,v} R → R
  | _, .done value => value
  | _, .delay prepare => (prepare ()).run
  | _, .sequential process => process.run
  | _, .bind work next => (next work.run).run
  | _, .fork left right combine => (combine left.run right.run).run

theorem run_exact : {R : Type u} → (task : Task.{u,v} R) → task.run = task.result
  | _, .done _ => rfl
  | _, .delay prepare => run_exact (prepare ())
  | _, .sequential process => process.run_exact
  | _, .bind work next => by
    rw [run, result, run_exact work, run_exact (next work.result)]
  | _, .fork left right combine => by
    rw [run, result, run_exact left, run_exact right, run_exact (combine left.result right.result)]

inductive State : Type u → Type (max (u + 1) (v + 1)) where
  | prepare {R : Type u} (task : Task.{u,v} R) : State R
  | sequential {R : Type u} (state : Process.State.{u,v} R) : State R
  | binding {A R : Type u} (work : State A) (next : A → Task.{u,v} R) : State R
  | joining {A B R : Type u} (left : State A) (right : State B)
      (combine : A → B → Task.{u,v} R) : State R
  | finished {R : Type u} (value : R) : State R

inductive Step : {R : Type u} → State.{u,v} R → State.{u,v} R → Prop where
  | finish {R : Type u} (value : R) : Step (.prepare (.done value)) (.finished value)
  | expand {R : Type u} (prepare : Unit → Task.{u,v} R) : Step (.prepare (.delay prepare)) (.prepare (prepare ()))
  | enterSequence {R : Type u} (process : Process.{u,v} R) :
      Step (.prepare (.sequential process)) (.sequential (.prepare process))
  | inSequence {R : Type u} {before after : Process.State.{u,v} R} (move : Process.Step before after) :
      Step (.sequential before) (.sequential after)
  | exitSequence {R : Type u} (value : R) : Step (.sequential (.finished value)) (.finished value)
  | enterBind {A R : Type u} (work : Task.{u,v} A) (next : A → Task.{u,v} R) :
      Step (.prepare (.bind work next)) (.binding (.prepare work) next)
  | inBind {A R : Type u} {before after : State.{u,v} A} {next : A → Task.{u,v} R} (move : Step before after) :
      Step (.binding before next) (.binding after next)
  | exitBind {A R : Type u} (value : A) (next : A → Task.{u,v} R) :
      Step (.binding (.finished value) next) (.prepare (next value))
  | enterFork {A B R : Type u} (left : Task.{u,v} A) (right : Task.{u,v} B) (combine : A → B → Task.{u,v} R) :
      Step (.prepare (.fork left right combine)) (.joining (.prepare left) (.prepare right) combine)
  | inLeft {A B R : Type u} {before after : State.{u,v} A} {right : State.{u,v} B} {combine : A → B → Task.{u,v} R}
      (move : Step before after) : Step (.joining before right combine) (.joining after right combine)
  | inRight {A B R : Type u} {left : State.{u,v} A} {before after : State.{u,v} B} {combine : A → B → Task.{u,v} R}
      (move : Step before after) : Step (.joining left before combine) (.joining left after combine)
  | join {A B R : Type u} (left : A) (right : B) (combine : A → B → Task.{u,v} R) :
      Step (.joining (.finished left) (.finished right) combine) (.prepare (combine left right))

def State.result : {R : Type u} → State.{u,v} R → R
  | _, .prepare task => task.result
  | _, .sequential state => state.result
  | _, .binding work next => (next work.result).result
  | _, .joining left right combine => (combine left.result right.result).result
  | _, .finished value => value

theorem Step.result_exact {first next : State.{u,v} R} (move : Step first next) : next.result = first.result := by
  induction move with
  | inSequence move => exact move.result_exact
  | inBind _ ih | inLeft _ ih | inRight _ ih => simp only [State.result, ih]
  | _ => rfl

def budget : {R : Type u} → Task.{u,v} R → Nat
  | _, .done _ => 1
  | _, .delay prepare => (prepare ()).budget + 1
  | _, .sequential process => process.budget + 2
  | _, .bind work next => work.budget + (next work.result).budget + 2
  | _, .fork left right combine => left.budget + right.budget + (combine left.result right.result).budget + 2

def rank : {R : Type u} → State.{u,v} R → Nat
  | _, .prepare task => task.budget
  | _, .sequential state => Process.rank state + 1
  | _, .binding work next => rank work + (next work.result).budget + 1
  | _, .joining left right combine => rank left + rank right + (combine left.result right.result).budget + 1
  | _, .finished _ => 0

theorem step_cost {first next : State.{u,v} R} (move : Step first next) : rank first = rank next + 1 := by
  induction move with
  | inSequence move =>
    have cost := Process.step_cost move
    simp only [rank]
    omega
  | inBind move ih | inLeft move ih | inRight move ih =>
    have same := move.result_exact
    simp only [rank, same]
    omega
  | _ => simp [rank, budget, State.result, Process.rank]

theorem stronglyNormalizing : WellFounded (fun next first : State.{u,v} R => Step first next) :=
  Subrelation.wf (fun {next first} move => by
    show rank next < rank first
    rw [step_cost move]
    exact Nat.lt_succ_self _) (measure rank).wf

abbrev Steps := ReductionPath (Step (R := R))

theorem fork_swap {left nextLeft : State.{u,v} A} {right nextRight : State.{u,v} B}
    (first : Step left nextLeft) (second : Step right nextRight) (combine : A → B → Task.{u,v} R) :
    Steps (.joining nextLeft right combine) (.joining nextLeft nextRight combine) ∧
      Steps (.joining left nextRight combine) (.joining nextLeft nextRight combine) :=
  ⟨.single (.inRight second), .single (.inLeft first)⟩

theorem fork_successors_distinct {left nextLeft : State.{u,v} A} {right nextRight : State.{u,v} B}
    (first : Step left nextLeft) (combine : A → B → Task.{u,v} R) :
    (State.joining nextLeft right combine) ≠ (.joining left nextRight combine) := by
  intro equal
  let leftRank : State.{u,v} R → Nat
    | .joining work _ _ => rank work
    | _ => 0
  have same : rank nextLeft = rank left := congrArg leftRank equal
  have decreases := step_cost first
  omega

theorem steps_result_exact {first next : State.{u,v} R} (steps : Steps first next) : next.result = first.result := by
  induction steps with
  | refl => rfl
  | more move _ ih => exact ih.trans move.result_exact

def Terminal (state : State.{u,v} R) : Prop := ∀ next, ¬Step state next

theorem first_step : {R : Type u} → (state : State.{u,v} R) →
    state = .finished state.result ∨ ∃ next, Step state next
  | _, .prepare task => by
    cases task with
    | done value => exact .inr ⟨_, .finish value⟩
    | delay prepare => exact .inr ⟨_, .expand prepare⟩
    | sequential work => exact .inr ⟨_, .enterSequence work⟩
    | bind work next => exact .inr ⟨_, .enterBind work next⟩
    | fork l r next => exact .inr ⟨_, .enterFork l r next⟩
  | _, .sequential work => by
    rcases Process.first_step work with equal | ⟨_, move⟩
    · rw [equal]
      exact .inr ⟨_, .exitSequence _⟩
    · exact .inr ⟨_, .inSequence move⟩
  | _, .binding work next => by
    rcases first_step work with equal | ⟨_, move⟩
    · rw [equal]
      exact .inr ⟨_, .exitBind _ next⟩
    · exact .inr ⟨_, .inBind move⟩
  | _, .joining left right combine => by
    rcases first_step left with leftDone | ⟨_, move⟩
    · rcases first_step right with rightDone | ⟨_, move⟩
      · rw [leftDone, rightDone]
        exact .inr ⟨_, .join _ _ combine⟩
      · exact .inr ⟨_, .inRight move⟩
    · exact .inr ⟨_, .inLeft move⟩
  | _, .finished _ => .inl rfl

theorem terminal_iff_finished (state : State.{u,v} R) :
    Terminal state ↔ state = .finished state.result := by
  constructor
  · intro stopped
    rcases first_step state with equal | ⟨_, move⟩
    · exact equal
    · exact (stopped _ move).elim
  · intro equal next move
    rw [equal] at move
    cases move

theorem reaches_finished (state : State.{u,v} R) : Steps state (.finished state.result) := by
  induction state using stronglyNormalizing.induction with
  | h current earlier =>
    rcases first_step current with equal | ⟨next, move⟩
    · rw [equal]
      exact .refl _
    · exact .more move (move.result_exact ▸ earlier next move)

theorem confluent {source left right : State.{u,v} R} (l : Steps source left) (r : Steps source right) :
    ∃ goal, Steps left goal ∧ Steps right goal := by
  refine ⟨.finished source.result, ?_, ?_⟩
  · rw [← steps_result_exact l]
    exact reaches_finished left
  · rw [← steps_result_exact r]
    exact reaches_finished right

theorem terminal_output {task : Task.{u,v} R} {final : State.{u,v} R}
    (path : Steps (.prepare task) final) (stopped : Terminal final) :
    final = .finished task.run :=
  ((terminal_iff_finished final).mp stopped).trans
    (congrArg State.finished ((steps_result_exact path).trans task.run_exact.symm))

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

theorem terminal_cost {task : Task.{u,v} R} {final : State.{u,v} R} {count : Nat}
    (path : Counted (.prepare task) count final) (stopped : Terminal final) : count = task.budget := by
  have cost := path.cost
  rw [(terminal_iff_finished final).mp stopped] at cost
  simpa only [rank, Nat.zero_add] using cost.symm

end Task
end ReadyCuts
