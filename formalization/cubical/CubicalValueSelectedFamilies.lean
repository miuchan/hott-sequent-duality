import CubicalComposedKanInference
import ReadyCutDynamic
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ValueSelectedFamilies

open ComposedKanInference (Family Term)
open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)
open ReadyCuts (Rooted)

structure Observation (family : Family) (d : Nat) : Type 1 where
  point : family.context.family.At d
  member : family.At d
  atPoint : family.type.family.projection.apply member = point

abbrev Result (d : Nat) := (family : Family) × Observation family d

def Observation.reindex (observed : Observation family d) (sub : CubeSub d e) :
    Observation family e :=
  ⟨family.context.family.restrict observed.point sub, family.restrict observed.member sub, by
    rw [← family.type.family.projection.natural, observed.atPoint]⟩

theorem Observation.ext_member {first second : Observation family d}
    (same : first.member = second.member) : first = second := by
  obtain ⟨_, _, rfl⟩ := first
  obtain ⟨_, _, rfl⟩ := second
  cases same
  rfl

def Result.reindex (result : Result d) (sub : CubeSub d e) : Result e :=
  ⟨result.1, result.2.reindex sub⟩

theorem Result.reindex_compose (result : Result d) (sub : CubeSub d e) (next : CubeSub e f) :
    (result.reindex sub).reindex next = result.reindex (sub.thenDo next) := by
  exact congrArg (fun observed : Observation result.1 f => (⟨result.1, observed⟩ : Result f))
    (Observation.ext_member (result.1.type.family.total.compose result.2.member sub next))

/-- Each stage has its own formed family and finite typed term. A
continuation need only supply its next stage after seeing the member. -/
structure Job (d : Nat) where
  family : Family
  term : Term family d

private def observe {family : Family} {point : family.context.family.At d} {chosen : family.At d}
    (ready : JudgementCompiler.JudgementResult point chosen) : Observation family d :=
  ⟨point, cast (congrArg (fun formed : ScheduledRussellProducts.Small family.context.family =>
      formed.family.total.At d) ready.atType) ready.member, by
    obtain ⟨_, _, atPoint, rfl, _⟩ := ready
    exact atPoint⟩

def Job.prepare (job : Job d) : Option (Rooted (Observation job.family d)) :=
  job.term.compile.map fun ⟨_, _, graph⟩ => graph.map (observe (family := job.family))

theorem Job.prepare_accepted (job : Job d) :
    job.prepare.isSome = true ↔ job.term.inferCode.isSome = true := by
  rw [Job.prepare, Option.isSome_map, job.term.compile_accepted]

/-- Compute by code inference, without allocating a ready graph. The
next family still receives an actual indexed member. -/
def Job.inferred (job : Job d) : Option (Observation job.family d) :=
  job.term.inferCode.map fun code =>
    ⟨job.family.context.denote (job.family.codes.encode code),
      job.family.codes.denote code, (job.family.codes.sound code).symm⟩

theorem Job.inferred_exact (job : Job d) :
    job.prepare.map Rooted.canonical = job.inferred := by
  rw [Job.inferred, Term.inferCode_exact]
  unfold Job.prepare Term.compile
  cases job.term.infer with
  | none => rfl
  | some field =>
    simp only [Option.map_some, Rooted.canonical_map]
    unfold RecursiveKanJudgements.compileField
    rw [JudgementCompiler.judgement_canonical]
    rfl

abbrev Job.reindex (job : Job d) (sub : CubeSub d e) : Job e :=
  ⟨job.family, job.term.reindex sub⟩

theorem Job.reindex_inferred (job : Job d) (sub : CubeSub d e)
    {observed : Observation job.family d} (checked : job.inferred = some observed) :
    (job.reindex sub).inferred = some (observed.reindex sub) := by
  rw [Job.inferred, Option.map_eq_some_iff] at checked
  obtain ⟨code, found, rfl⟩ := checked
  obtain ⟨pulled, rechecked, same⟩ := job.term.inferCode_reindex sub found
  unfold Job.inferred Job.reindex
  rw [rechecked, Option.map_some]
  exact congrArg some (Observation.ext_member same)

inductive Plan (d : Nat) : Type 1
  | last (job : Job d) : Plan d
  | next (job : Job d) (chooseNext : Observation job.family d → Plan d) : Plan d

def Plan.job : Plan d → Job d
  | .last job | .next job _ => job

def Plan.result : Plan d → Option (Result d)
  | .last job => job.prepare.map fun graph => ⟨job.family, graph.canonical⟩
  | .next job chooseNext =>
    match job.prepare with
    | none => none
    | some graph => (chooseNext graph.canonical).result

/-- Read each actual stored root before choosing the next family. -/
def Plan.run : Plan d → Option (Result d)
  | .last job => job.prepare.map fun graph =>
    ⟨job.family, (ReadyCuts.DynamicCut.Completed.ofRun (ReadyCuts.run (ReadyCuts.initial graph.program))).read⟩
  | .next job chooseNext =>
    match job.prepare with
    | none => none
    | some graph =>
      let complete := ReadyCuts.DynamicCut.Completed.ofRun (ReadyCuts.run (ReadyCuts.initial graph.program))
      (chooseNext complete.read).run

theorem Plan.run_exact (plan : Plan d) : plan.run = plan.result := by
  induction plan with
  | last job =>
    cases prepared : job.prepare <;>
      simp [Plan.run, Plan.result, prepared, ReadyCuts.DynamicCut.Completed.read_exact]
  | next job choose ih =>
    cases prepared : job.prepare <;>
      simp [Plan.run, Plan.result, prepared, ReadyCuts.DynamicCut.Completed.read_exact, ih]

def Plan.codeResult : Plan d → Option (Result d)
  | .last job => job.inferred.map fun observed => ⟨job.family, observed⟩
  | .next job chooseNext =>
    match job.inferred with
    | none => none
    | some observed => (chooseNext observed).codeResult

theorem Plan.codeResult_exact (plan : Plan d) : plan.codeResult = plan.run := by
  rw [Plan.run_exact]
  induction plan with
  | last job =>
    rw [Plan.codeResult, ← Job.inferred_exact, Option.map_map]
    rfl
  | next job choose exactness =>
    rw [Plan.codeResult, ← Job.inferred_exact]
    cases prepared : job.prepare with
    | none => simp [Plan.result, prepared]
    | some graph => simpa [Plan.result, prepared] using exactness graph.canonical

/-- Substitution requires only agreement of subsequent choices at
restricted observations. The reindexed plan can have additional
choices at observations that do not arise by this restriction. -/
inductive Plan.Reindexed (sub : CubeSub d e) : Plan d → Plan e → Prop
  | last (job : Job d) : Reindexed sub (.last job) (.last (job.reindex sub))
  | next (job : Job d) (choose : Observation job.family d → Plan d)
      (pulled : Observation job.family e → Plan e)
      (stable : ∀ observed, Reindexed sub (choose observed) (pulled (observed.reindex sub))) :
      Reindexed sub (.next job choose) (.next (job.reindex sub) pulled)

theorem Plan.Reindexed.success {source : Plan d} {target : Plan e} {sub : CubeSub d e}
    (stable : Plan.Reindexed sub source target) {output : Result d}
    (checked : source.run = some output) : target.run = some (output.reindex sub) := by
  rw [← Plan.codeResult_exact] at checked ⊢
  induction stable generalizing output with
  | last job =>
    simp only [Plan.codeResult, Option.map_eq_some_iff] at checked
    obtain ⟨observed, found, rfl⟩ := checked
    simp [Plan.codeResult, Job.reindex_inferred job sub found, Result.reindex]
  | next job choose pulled stable ih =>
    cases found : job.inferred with
    | none => simp [Plan.codeResult, found] at checked
    | some observed =>
      simp only [Plan.codeResult, found] at checked
      rw [Plan.codeResult, Job.reindex_inferred job sub found]
      exact ih observed checked

theorem Plan.Reindexed.success_compose {source : Plan d} {middle : Plan e} {indirect direct : Plan f}
    {sub : CubeSub d e} {next : CubeSub e f} (first : Plan.Reindexed sub source middle)
    (second : Plan.Reindexed next middle indirect) (once : Plan.Reindexed (sub.thenDo next) source direct)
    {output : Result d} (checked : source.run = some output) : indirect.run = direct.run := by
  rw [second.success (first.success checked), once.success checked, Result.reindex_compose]

private inductive Earlier : Option (Plan d) → Option (Plan d) → Prop
  | finish (plan : Plan d) : Earlier none (some plan)
  | branch (job : Job d) (choose : Observation job.family d → Plan d) (actual : Observation job.family d) :
      Earlier (some (choose actual)) (some (.next job choose))

private theorem earlier_wf : WellFounded (Earlier (d := d)) := by
  have stopped : Acc (Earlier (d := d)) none := ⟨_, fun _ no => by cases no⟩
  have progressing : ∀ plan : Plan d, Acc Earlier (some plan) := by
    intro plan
    induction plan with
    | last job =>
      apply Acc.intro
      intro older step
      cases step
      exact stopped
    | next job choose ih =>
      apply Acc.intro
      intro older step
      cases step with
      | finish => exact stopped
      | branch _ _ actual => exact ih actual
  exact ⟨fun node => Option.casesOn node stopped progressing⟩

inductive State (d : Nat) : Type 2
  | pending (plan : Plan d)
  | running (plan : Plan d) (graph : Rooted (Observation plan.job.family d))
      (accepted : plan.job.prepare = some graph)
      (store : ReadyCuts.State graph.program) (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) store)
  | finished (outcome : Option (Result d))

private def actual {graph : Rooted (Observation family d)} {store : ReadyCuts.State graph.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) store) (terminal : ReadyCuts.Terminal store) :
    Observation family d :=
  (ReadyCuts.DynamicCut.Completed.mk store reached terminal).read

private theorem actual_exact {graph : Rooted (Observation family d)} {store : ReadyCuts.State graph.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) store) (terminal : ReadyCuts.Terminal store) :
    actual reached terminal = graph.canonical :=
  ReadyCuts.DynamicCut.Completed.read_exact ⟨store, reached, terminal⟩

/-- All graph steps run on the current actual store. The next job
is selected only after a read from the completed current store. -/
inductive Step : State d → State d → Prop
  | launch (plan : Plan d) (graph : Rooted (Observation plan.job.family d))
      (accepted : plan.job.prepare = some graph) :
      Step (.pending plan) (.running plan graph accepted (ReadyCuts.initial graph.program) .refl)
  | reject (plan : Plan d) (invalid : plan.job.prepare = none) :
      Step (.pending plan) (.finished none)
  | evaluate {plan : Plan d} {graph : Rooted (Observation plan.job.family d)}
      {accepted : plan.job.prepare = some graph}
      {left right : ReadyCuts.State graph.program}
      {reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) left} (move : ReadyCuts.Step left right) :
      Step (.running plan graph accepted left reached)
        (.running plan graph accepted right (reached.next move))
  | returnResult {job : Job d} {graph : Rooted (Observation job.family d)}
      {accepted : job.prepare = some graph} {store : ReadyCuts.State graph.program}
      {reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) store} (terminal : ReadyCuts.Terminal store) :
      Step (.running (.last job) graph accepted store reached)
        (.finished (some ⟨job.family, actual reached terminal⟩))
  | advance {job : Job d} {choose : Observation job.family d → Plan d}
      {graph : Rooted (Observation job.family d)} {accepted : job.prepare = some graph}
      {store : ReadyCuts.State graph.program}
      {reached : ReadyCuts.Reaches (ReadyCuts.initial graph.program) store} (terminal : ReadyCuts.Terminal store) :
      Step (.running (.next job choose) graph accepted store reached)
        (.pending (choose (actual reached terminal)))

private def rank : State d → Option (Plan d) × Nat
  | .pending plan => (some plan, (plan.job.prepare.map (fun graph => graph.program.count)).getD 0 + 1)
  | .running plan _ _ store _ => (some plan, store.pending.length)
  | .finished _ => (none, 0)

private theorem Step.decreases {first next : State d} (move : Step first next) :
    Prod.Lex Earlier Nat.lt (rank next) (rank first) := by
  cases move with
  | launch plan graph started =>
    apply Prod.Lex.right
    simp [started, ReadyCuts.initial]
  | reject plan _ => exact Prod.Lex.left _ _ (.finish plan)
  | evaluate move => exact Prod.Lex.right _ (ReadyCuts.step_decreases move)
  | returnResult terminal => exact Prod.Lex.left _ _ (.finish _)
  | advance terminal => exact Prod.Lex.left _ _ (.branch _ _ _)

/-- Both arbitrarily many value-selected stages and all ready schedules
within a stage terminate. -/
theorem stronglyNormalizing (d : Nat) :
    WellFounded (fun later current : State d => Step current later) :=
  Subrelation.wf (fun move => Step.decreases move)
    (InvImage.wf rank (Prod.lex ⟨Earlier, earlier_wf⟩ Nat.lt_wfRel).wf)

def State.result : State d → Option (Result d)
  | .pending plan | .running plan _ _ _ _ => plan.result
  | .finished outcome => outcome

theorem Step.result_exact {first next : State d} (move : Step first next) :
    next.result = first.result := by
  cases move with
  | launch => rfl
  | evaluate => rfl
  | reject plan invalid =>
    cases plan with
    | last job =>
      change job.prepare = none at invalid
      simp [State.result, Plan.result, invalid]
    | next job choose =>
      change job.prepare = none at invalid
      simp [State.result, Plan.result, invalid]
  | @returnResult job graph accepted store reached terminal =>
    simp [State.result, Plan.result, accepted, actual_exact reached terminal]
  | @advance job choose graph accepted store reached terminal =>
    simp [State.result, Plan.result, accepted, actual_exact reached terminal]

abbrev Steps {d : Nat} := ReductionPath (Step (d := d))

theorem steps_result_exact {first next : State d} (steps : Steps first next) :
    next.result = first.result := by
  induction steps with
  | refl => rfl
  | more move _ equality => exact equality.trans move.result_exact

def Terminal (state : State d) : Prop := ∀ next, ¬Step state next

theorem terminal_iff_finished (state : State d) :
    Terminal state ↔ state = .finished state.result := by
  constructor
  · intro terminal
    cases state with
    | finished outcome => rfl
    | pending plan =>
      cases check : plan.job.prepare with
      | none => exact (terminal _ (.reject plan check)).elim
      | some graph => exact (terminal _ (.launch plan graph check)).elim
    | running plan graph accepted store reached =>
      have stopped : ReadyCuts.Terminal store := fun next move => terminal _ (.evaluate move)
      cases plan with
      | last job => exact (terminal _ (.returnResult stopped)).elim
      | next job choose => exact (terminal _ (.advance stopped)).elim
  · intro equal next move
    rw [equal] at move
    cases move

theorem reaches_finished (state : State d) : Steps state (.finished state.result) := by
  classical
  induction state using (stronglyNormalizing d).induction with
  | h current earlier =>
    by_cases done : Terminal current
    · rw [(terminal_iff_finished current).mp done]
      exact .refl _
    · obtain ⟨next, move⟩ : ∃ next, Step current next := by
        apply Classical.byContradiction
        intro absent
        exact done (fun next move => absent ⟨next, move⟩)
      exact .more move (move.result_exact ▸ earlier next move)

theorem confluent {source first next : State d} (l : Steps source first) (r : Steps source next) :
    ∃ together, Steps first together ∧ Steps next together := by
  refine ⟨.finished source.result, ?_, ?_⟩
  · rw [← steps_result_exact l]
    exact reaches_finished first
  · rw [← steps_result_exact r]
    exact reaches_finished next

/-- Every full process returns the same actual family and indexed
member as the executable series of selected jobs. -/
theorem terminal_output (plan : Plan d) {final : State d}
    (path : Steps (.pending plan) final) (terminal : Terminal final) :
    final = .finished plan.run :=
  ((terminal_iff_finished final).mp terminal).trans
    (congrArg State.finished ((steps_result_exact path).trans plan.run_exact.symm))

namespace Example

open ComposedKanInference.Example (discreteFamily)

private def keep [BEq a] [LawfulBEq a] (value : a) : Job 1 :=
  ⟨discreteFamily a, .compose () (.given value) (.cons (.literal 0 true) (.given value) .nil)⟩

private theorem keep_inferred [BEq a] [LawfulBEq a] (value : a) :
    (keep value).inferred = some ⟨(), ⟨(), value⟩, rfl⟩ := by
  let family := discreteFamily a
  let raw : AnnotatedJudgementCheck.RawBox family.codes.language family.context 1 :=
    ⟨(), value, [⟨.literal 0 true, value⟩]⟩
  have valid : raw.Valid family.codes.projection := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro row listed
      have eq := List.mem_singleton.mp listed
      subst row
      exact fun {_} _ _ => rfl
    · intro row listed
      have eq := List.mem_singleton.mp listed
      subst row
      exact fun {_} _ _ => rfl
    · exact List.pairwise_singleton _ _
  have checked := (raw.check_iff family.codes.projection).mpr valid
  simp [Job.inferred, keep, Term.inferCode, ComposedKanInference.Rows.inferCode, raw, family] at checked ⊢
  exact checked

private def successive (n : Nat) : Plan 1 :=
  .next (keep n) fun observed =>
    let actual : Nat := observed.member.2
    let label : Fin (actual + 1) := ⟨actual, Nat.lt_succ_self _⟩
    .next (keep label) fun observedLabel =>
      let chosen : Nat := observedLabel.member.2.val
      let successor : Fin (chosen + 2) := ⟨chosen + 1, Nat.lt_succ_self _⟩
      .last (keep successor)

/-- Both dependent families are selected from actual scheduled box
outputs. Changing the first cap changes the final family and member. -/
theorem successive_run (n : Nat) :
    (successive n).run =
      some ⟨discreteFamily (Fin (n + 2)), (), ⟨(), ⟨n + 1, Nat.lt_succ_self _⟩⟩, rfl⟩ := by
  rw [← Plan.codeResult_exact]
  simp [successive, Plan.codeResult, keep_inferred]
  exact ⟨rfl, HEq.rfl⟩

private def badBoundary : Job 1 :=
  ⟨discreteFamily Nat, .compose () (.given 2) (.cons (.literal 0 true) (.given 0) .nil)⟩

#guard (successive 2).run.isSome
#guard (successive 4).run.isSome
#guard (Plan.next (keep (2 : Nat)) (fun _ => .last badBoundary)).run.isNone

end Example

end NatCubical.Glue.Sections.ValueSelectedFamilies
