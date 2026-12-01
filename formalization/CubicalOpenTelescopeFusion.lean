import CubicalFiniteOpenDependentTelescope

namespace NatCubical.Glue.Sections.OpenTelescopeFusion

open BoundSides (CubeSub)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (capture graph)
open OpenDependentResult (Motive Result)
open FiniteOpenDependentTelescope (Plan Trace Output executeAfter checkedResult storedResult attach)
open ReadyCuts (Process)

/-- The final ordinary context and the last total family of the plan. -/
def endpoint : {Γ : List Family} → {domain : Family} → {d n : Nat} →
    Plan Γ domain d n → List Family × Family
  | Γ, domain, _, _, .done => (Γ, domain)
  | _, _, _, _, .next _ _ next => endpoint next

/-- The suffix is typed over the precise context and last family
of the prefix. The order of addition makes recursion definitional. -/
def append : {Γ : List Family} → {domain : Family} → {d n m : Nat} →
    (first : Plan Γ domain d n) → Plan (endpoint first).1 (endpoint first).2 d m → Plan Γ domain d (m + n)
  | _, _, _, _, _, .done, tail => tail
  | _, _, _, _, _, .next motive body rest, tail => .next motive body (append rest tail)

/-- The saved evaluator boundary carries the open environment and the
actual member in the last total family, with its original code. -/
structure Boundary (Γ : List Family) (domain : Family) (e : Nat) where
  env : Environment Γ e
  checked : CheckedTerm domain e
  stored : Motive.Stored checked.code

namespace Boundary

def advance {Γ : List Family} {domain : Family} {motive : Motive domain}
    (start : Boundary Γ domain e) (result : Result motive e) : Boundary (domain :: Γ) motive.family e :=
  ⟨Environment.extend start.env (capture start.checked start.stored), checkedResult result, storedResult result⟩

end Boundary

/-- Recover the captured boundary from a prefix trace. At each step,
the written argument is the previous verified actual read. -/
def resume : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    (plan : Plan Γ domain d n) → (start : Boundary Γ domain e) →
    Trace plan e start.stored.val → Boundary (endpoint plan).1 (endpoint plan).2 e
  | _, _, _, _, _, .done, start, .done => start
  | _, _, _, _, _, .next _ _ tail, start, .next result _ after =>
    resume tail (start.advance result) after

def joinTrace : {Γ : List Family} → {domain : Family} → {d n m e : Nat} →
    (first : Plan Γ domain d n) → (tail : Plan (endpoint first).1 (endpoint first).2 d m) →
    (start : Boundary Γ domain e) → (read : Trace first e start.stored.val) →
    Trace tail e (resume first start read).stored.val → Trace (append first tail) e start.stored.val
  | _, _, _, _, _, _, .done, _, _, .done, last => last
  | _, _, _, _, _, _, .next _ _ rest, tail, start, .next result named read, last =>
    .next result named (joinTrace rest tail (start.advance result) read last)

theorem joined_codes : {Γ : List Family} → {domain : Family} → {d n m e : Nat} →
    (first : Plan Γ domain d n) → (tail : Plan (endpoint first).1 (endpoint first).2 d m) →
    (start : Boundary Γ domain e) → (read : Trace first e start.stored.val) →
    (last : Trace tail e (resume first start read).stored.val) →
    (joinTrace first tail start read last).codes = read.codes ++ last.codes
  | _, _, _, _, _, _, .done, _, _, .done, _ => rfl
  | _, _, _, _, _, _, .next motive _ rest, tail, start, .next result _ read, last =>
    congrArg (fun remaining => (motive.selected result.argument).type :: remaining)
      (joined_codes rest tail (start.advance result) read last)

def startPlan {Γ : List Family} {domain : Family} (plan : Plan Γ domain d n)
    (sub : CubeSub d e) (start : Boundary Γ domain e) : Process.{1,0} (Option (Trace plan e start.stored.val)) :=
  executeAfter plan sub start.env start.checked start.stored

/-- Evaluate the prefix once and continue with its captured values.
The suffix does not get a copy of any earlier computation graph. -/
def splitRun {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m) (sub : CubeSub d e) (start : Boundary Γ domain e) :
    Process.{1,0} (Option (Trace (append first tail) e start.stored.val)) :=
  (startPlan first sub start).checkedBind fun initial =>
    (startPlan tail sub (resume first start initial)).checkedBind fun last =>
      .done (some (joinTrace first tail start initial last))

namespace ProcessLaws

universe u v w z

theorem bind_assoc {A : Type u} {B : Type w} {C : Type z}
    (p : Process.{u,v} A) (q : A → Process.{w,v} B) (r : B → Process.{z,v} C) :
    (p.bind q).bind r = p.bind (fun value => (q value).bind r) := by
  induction p with
  | done _ => rfl
  | delay prepare ih =>
    exact congrArg Process.delay (funext fun _ => ih _)
  | visit graph resume ih =>
    exact congrArg (Process.visit graph) (funext fun value => ih value)

theorem checked_assoc {A : Type u} {B : Type w} {C : Type z}
    (p : Process.{u,v} (Option A)) (q : A → Process.{w,v} (Option B)) (r : B → Process.{z,v} (Option C)) :
    (p.checkedBind q).checkedBind r = p.checkedBind (fun value => (q value).checkedBind r) := by
  unfold Process.checkedBind
  rw [bind_assoc]
  apply congrArg p.bind
  funext step
  cases step <;> rfl

theorem checked_return {A : Type u} (p : Process.{u,v} (Option A)) :
    p.checkedBind (fun value => .done (some value)) = p := by
  induction p with
  | done value => cases value <;> rfl
  | delay prepare ih => exact congrArg Process.delay (funext fun token => ih token)
  | visit graph resume ih => exact congrArg (Process.visit graph) (funext fun value => ih value)

end ProcessLaws

/-- Fusion is literal equality of the two processes, not only equality
of their final readings. Thus it includes every actual graph visit. -/
theorem after_fuses : {Γ : List Family} → {domain : Family} → {d n m e : Nat} →
    (first : Plan Γ domain d n) → (tail : Plan (endpoint first).1 (endpoint first).2 d m) →
    (sub : CubeSub d e) → (start : Boundary Γ domain e) →
    startPlan (append first tail) sub start = splitRun first tail sub start
  | _, _, _, _, _, _, .done, tail, sub, start =>
    (ProcessLaws.checked_return (startPlan tail sub start)).symm
  | Γ, domain, _, _, _, e, .next motive body rest, tail, sub, start => by
    change Plan (endpoint rest).1 (endpoint rest).2 _ _ at tail
    let extended : Environment (domain :: Γ) e := Environment.extend start.env (capture start.checked start.stored)
    let openBody := body.process sub extended
    change openBody.checkedBind (fun checked =>
      (attach motive start.checked start.stored checked).checkedBind fun result =>
        (startPlan (append rest tail) sub (start.advance result.val)).checkedBind fun read =>
          .done (some (Trace.next result.val result.property read))) = _
    unfold splitRun
    change _ =
      (openBody.checkedBind (fun checked =>
        (attach motive start.checked start.stored checked).checkedBind fun result =>
          (startPlan rest sub (start.advance result.val)).checkedBind fun read =>
            .done (some (Trace.next result.val result.property read)))).checkedBind _
    erw [ProcessLaws.checked_assoc]
    apply congrArg openBody.checkedBind
    funext checked
    erw [ProcessLaws.checked_assoc]
    apply congrArg (attach motive start.checked start.stored checked).checkedBind
    funext result
    erw [after_fuses rest tail sub (start.advance result.val)]
    unfold splitRun
    repeat erw [ProcessLaws.checked_assoc]
    apply congrArg (startPlan rest sub (start.advance result.val)).checkedBind
    funext read
    erw [ProcessLaws.checked_assoc]
    rfl

/-- Prepare and read the initial open argument once, then resume the
two typed pieces with its actual boundary. -/
def executeSplit {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{1,0} (Option (Output (append first tail) e)) :=
  let current : Environment Γ e := Environment.reindex env sub
  (argument.process sub current).checkedBind fun checked =>
    .visit (graph checked) fun stored =>
      (splitRun first tail sub ⟨current, checked, stored⟩).checkedBind fun trace =>
        .done (some ⟨checked.code, stored, trace⟩)

theorem execute_fuses {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    FiniteOpenDependentTelescope.execute (append first tail) argument env sub =
      executeSplit first tail argument env sub := by
  let current : Environment Γ e := Environment.reindex env sub
  apply congrArg (argument.process sub current).checkedBind
  funext checked
  apply congrArg (Process.visit (graph checked))
  funext stored
  change (startPlan (append first tail) sub (⟨current, checked, stored⟩ : Boundary Γ domain e)).checkedBind _ =
    (splitRun first tail sub ⟨current, checked, stored⟩).checkedBind _
  rw [after_fuses]

/-- The resumed actual evaluator has the same lexical fusion β as the
unsplit evaluator. -/
theorem beta {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) :
    (executeSplit first tail argument env sub).run.map Output.read =
      FiniteOpenDependentTelescope.principal (append first tail) argument env sub := by
  rw [← execute_fuses]
  exact FiniteOpenDependentTelescope.beta _ _ _ _

theorem codes_length : {Γ : List Family} → {domain : Family} → {d n e : Nat} →
    {plan : Plan Γ domain d n} → {root : domain.At e} → (trace : Trace plan e root) →
    trace.codes.length = n
  | _, _, _, _, _, _, _, .done => rfl
  | _, _, _, _, _, _, _, .next _ _ rest => congrArg Nat.succ (codes_length rest)

/-- Both pieces of a successful split computation have genuine runs,
and the second starts in the typed boundary recovered from the first. -/
structure SplitReading {Γ : List Family} {domain : Family} {d n m e : Nat}
    (first : Plan Γ domain d n) (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (sub : CubeSub d e) (output : Output (append first tail) e) where
  start : Boundary Γ domain e
  head : Trace first e start.stored.val
  last : Trace tail e (resume first start head).stored.val
  head_run : (startPlan first sub start).run = some head
  last_run : (startPlan tail sub (resume first start head)).run = some last
  joined : output = ⟨start.checked.code, start.stored, joinTrace first tail start head last⟩

theorem SplitReading.codes {Γ : List Family} {domain : Family} {d n m e : Nat}
    {first : Plan Γ domain d n} {tail : Plan (endpoint first).1 (endpoint first).2 d m}
    {sub : CubeSub d e} {output : Output (append first tail) e}
    (reading : SplitReading first tail sub output) :
    output.tail.codes = reading.head.codes ++ reading.last.codes :=
  (congrArg (fun trace : Output (append first tail) e => trace.tail.codes) reading.joined).trans
    (joined_codes first tail reading.start reading.head reading.last)

theorem read_split {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e)
    {output : Output (append first tail) e} (found : (executeSplit first tail argument env sub).run = some output) :
    Nonempty (SplitReading first tail sub output) := by
  let current : Environment Γ e := Environment.reindex env sub
  rw [Process.run_exact, executeSplit, Process.result_checkedBind] at found
  obtain ⟨checked, _, reached⟩ := Option.bind_eq_some_iff.mp found
  let stored := (graph checked).canonical
  let start : Boundary Γ domain e := ⟨current, checked, stored⟩
  change ((splitRun first tail sub start).checkedBind _).result = some output at reached
  rw [Process.result_checkedBind] at reached
  obtain ⟨joined, split, eqOutput⟩ := Option.bind_eq_some_iff.mp reached
  change some (⟨checked.code, stored, joined⟩ : Output (append first tail) e) = some output at eqOutput
  have actual : (⟨checked.code, stored, joined⟩ : Output (append first tail) e) = output :=
    Option.some.inj eqOutput
  unfold splitRun at split
  rw [Process.result_checkedBind] at split
  obtain ⟨head, headResult, completed⟩ := Option.bind_eq_some_iff.mp split
  rw [Process.result_checkedBind] at completed
  obtain ⟨last, lastResult, eqJoined⟩ := Option.bind_eq_some_iff.mp completed
  change some (joinTrace first tail start head last) = some joined at eqJoined
  have joinedOutput := actual.symm.trans (congrArg
    (fun trace : Trace (append first tail) e start.stored.val => (⟨checked.code, stored, trace⟩ : Output (append first tail) e))
    (Option.some.inj eqJoined).symm)
  exact ⟨⟨start, head, last, (Process.run_exact _).trans headResult, (Process.run_exact _).trans lastResult,
    joinedOutput⟩⟩

/-- Signed rechecking of a split run preserves the actual values of the
full run and restricts separately the whole code lists of both pieces. -/
theorem signed_resume {Γ : List Family} {domain : Family} (first : Plan Γ domain d n)
    (tail : Plan (endpoint first).1 (endpoint first).2 d m)
    (argument : OpenExpr Γ domain d) (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {output : Output (append first tail) e} (found : (executeSplit first tail argument env sub).run = some output)
    (old : SplitReading first tail sub output) :
    ∃ next : Output (append first tail) f,
      (executeSplit first tail argument env (sub.thenDo probe)).run = some next ∧
      next.stored.val = domain.restrict output.stored.val probe ∧
      next.tail.read = FiniteOpenDependentTelescope.restrictValues (append first tail) probe output.tail.read ∧
      ∃ new : SplitReading first tail (sub.thenDo probe) next,
        new.head.codes = old.head.codes.map (fun code => code.reindex (cubeMap probe)) ∧
        new.last.codes = old.last.codes.map (fun code => code.reindex (cubeMap probe)) := by
  have source := (congrArg Process.run (execute_fuses first tail argument env sub)).trans found
  obtain ⟨next, checked, sameRoot, sameValues, sameCodes⟩ :=
    FiniteOpenDependentTelescope.recheck (append first tail) argument env sub probe source
  rw [execute_fuses] at checked
  obtain ⟨new⟩ := read_split first tail argument env (sub.thenDo probe) checked
  rw [old.codes, new.codes, List.map_append] at sameCodes
  have headSize : new.head.codes.length = (old.head.codes.map (fun code => code.reindex (cubeMap probe))).length := by
    rw [List.length_map, codes_length new.head, codes_length old.head]
  exact ⟨next, checked, sameRoot, sameValues, new, List.append_inj sameCodes headSize⟩

end NatCubical.Glue.Sections.OpenTelescopeFusion
