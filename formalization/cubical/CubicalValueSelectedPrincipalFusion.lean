import CubicalValueSelectedFamilies
import CubicalComposedPrincipalCost

namespace NatCubical.Glue.Sections.ValueSelectedFamilies

open ComposedKanInference (Family Term)
open ReadyCuts (Rooted)
open RecursiveKanJudgements (compileField_readyCost)

/-- A successful job is compiled at its principal atom. Keep the
original rejected job so failure still occurs at the same stage. -/
def Job.principal (job : Job d) : Job d :=
  ⟨job.family, job.term.cutNormal.getD job.term⟩

theorem Job.principal_inferCode (job : Job d) :
    job.principal.term.inferCode = job.term.inferCode := by
  cases inferred : job.term.inferCode <;> simp [Job.principal, Term.cutNormal, inferred, Term.inferCode]

theorem Job.principal_inferred (job : Job d) : job.principal.inferred = job.inferred := by
  unfold Job.inferred
  change job.principal.term.inferCode.map _ = job.term.inferCode.map _
  rw [Job.principal_inferCode]
  rfl

theorem Job.principal_cut {job : Job d} {code : job.family.Code d}
    (checked : job.term.inferCode = some code) :
    job.term.CutSteps job.principal.term ∧ job.principal.term.CutTerminal := by
  have atom : job.principal.term = .given code := by simp [Job.principal, Term.cutNormal, checked]
  rw [atom]
  exact ⟨job.term.cutNormal_reaches checked, Term.cutAtom_terminal rfl⟩

/-- Normalize each job, retaining its actual family and the original
function that selects the next job from a stored observation. -/
def Plan.principal : Plan d → Plan d
  | .last job => .last job.principal
  | .next job choose => .next job.principal (fun observed => (choose observed).principal)

theorem Plan.principal_codeResult (plan : Plan d) : plan.principal.codeResult = plan.codeResult := by
  induction plan with
  | last job => simp only [Plan.principal, Plan.codeResult, Job.principal_inferred]; rfl
  | next job choose ih =>
    simp only [Plan.principal, Plan.codeResult, Job.principal_inferred]
    cases job.inferred with
    | none => rfl
    | some observed => exact ih observed

theorem Plan.principal_run (plan : Plan d) : plan.principal.run = plan.run := by
  simpa only [Plan.codeResult_exact] using plan.principal_codeResult

theorem Job.principal_prepare_none (job : Job d) (rejected : job.prepare = none) :
    job.principal.prepare = none := by
  have failure : job.inferred = none := by rw [← job.inferred_exact, rejected]; rfl
  have stillFails : job.principal.inferred = none := job.principal_inferred.trans failure
  rw [← job.principal.inferred_exact] at stillFails
  cases found : job.principal.prepare with
  | none => rfl
  | some graph => simp [found] at stillFails

private theorem Job.prepare_cost {job : Job d}
    {graph : Rooted (Observation job.family d)} (prepared : job.prepare = some graph)
    {field : job.family.Field d} (checked : job.term.infer = some field) :
    graph.program.count = job.family.formation.prepare.size + field.readyCost + 2 := by
  unfold Job.prepare Term.compile at prepared
  simp only [checked, Option.map_some, Option.some.injEq] at prepared
  subst graph
  change (RecursiveKanJudgements.compileField job.family.formation field).program.count + 1 = _
  rw [compileField_readyCost]

/-- Recompiling a checked job preserves its complete actual observation
and saves exactly the original value graph minus its one residual atom. -/
theorem Job.principal_prepare {job : Job d}
    {graph : Rooted (Observation job.family d)} (prepared : job.prepare = some graph) :
    ∃ packed : Rooted (Observation job.family d),
      job.principal.prepare = some packed ∧ packed.canonical = graph.canonical ∧
      packed.program.count = job.family.formation.prepare.size + 3 ∧
      packed.program.count + (job.term.readyCost - 1) = graph.program.count := by
  cases checked : job.term.infer with
  | none => simp [Job.prepare, Term.compile, checked] at prepared
  | some field =>
    have code : job.term.inferCode = some field.code := by rw [Term.inferCode_exact, checked]; rfl
    have before := Job.prepare_cost prepared checked
    have atom : job.principal.term = .given field.code := by simp [Job.principal, Term.cutNormal, code]
    let atomicField : job.family.Field d := ⟨field.code, .given (job.family.codes.denote field.code)⟩
    have afterChecked : job.principal.term.infer = some atomicField := by rw [atom]; rfl
    have available : job.principal.prepare.isSome = true := by
      apply job.principal.prepare_accepted.mpr
      rw [job.principal_inferCode, code]
      rfl
    obtain ⟨packed, packedReady⟩ := Option.isSome_iff_exists.mp available
    have after := Job.prepare_cost packedReady afterChecked
    have actualRead : some packed.canonical = some graph.canonical := by
      rw [← show job.principal.prepare.map Rooted.canonical = some packed.canonical by simp [packedReady],
        ← show job.prepare.map Rooted.canonical = some graph.canonical by simp [prepared],
        job.principal.inferred_exact, job.inferred_exact, job.principal_inferred]
    change packed.program.count = job.family.formation.prepare.size + 1 + 2 at after
    have sourceCount := job.term.infer_readyCost checked
    have positive := job.term.readyCost_pos
    exact ⟨packed, packedReady, Option.some.inj actualRead, by omega, by omega⟩

/-- The selected observation is identical even when the two ready
graphs are independently run to terminal stores. -/
theorem Job.principal_read {job : Job d}
    {old packed : Rooted (Observation job.family d)}
    (before : job.prepare = some old) (after : job.principal.prepare = some packed)
    (first : ReadyCuts.DynamicCut.Completed old) (second : ReadyCuts.DynamicCut.Completed packed) :
    second.read = first.read := by
  obtain ⟨actual, accepted, same, _, _⟩ := Job.principal_prepare before
  have equal := Option.some.inj (accepted.symm.trans after)
  subst packed
  rw [first.read_exact, second.read_exact, same]

private def runGraph {family : Family} (graph : Rooted (Observation family d)) :
    Observation family d × Nat :=
  let executed := ReadyCuts.run (ReadyCuts.initial graph.program)
  ⟨(ReadyCuts.DynamicCut.Completed.ofRun executed).read, executed.nodes.length⟩

private theorem runGraph_exact {family : Family} (graph : Rooted (Observation family d)) :
    runGraph graph = (graph.canonical, graph.program.count) := by
  simp only [runGraph, ReadyCuts.DynamicCut.Completed.read_exact, ReadyCuts.Run.nodes_length,
    ReadyCuts.initial, List.length_finRange]

/-- A stage trace records the actual terminal read and ready steps
from its executed graph. A rejected check contributes no such entry. -/
def Job.execute (job : Job d) : Option (Observation job.family d × Nat) :=
  job.prepare.map runGraph

theorem Job.principal_execute (job : Job d) :
    job.principal.execute = job.execute.map (fun entry => (entry.1, job.family.formation.prepare.size + 3)) := by
  cases prepared : job.prepare with
  | none =>
    have rejected := job.principal_prepare_none prepared
    simp only [Job.execute, prepared, rejected, Option.map_none]
    rfl
  | some graph =>
    obtain ⟨packed, checked, actual, count, _⟩ := Job.principal_prepare prepared
    simp only [Job.execute, prepared, checked, Option.map_some]
    change some (runGraph (family := job.family) packed) =
      some ((runGraph graph).1, job.family.formation.prepare.size + 3)
    rw [runGraph_exact, runGraph_exact]
    exact congrArg some (Prod.ext actual count)

theorem Job.execute_cost (job : Job d) {entry : Observation job.family d × Nat}
    (executed : job.execute = some entry) :
    entry.2 = job.family.formation.prepare.size + 3 + (job.term.readyCost - 1) := by
  cases prepared : job.prepare with
  | none => simp [Job.execute, prepared] at executed
  | some graph =>
    obtain ⟨packed, _, _, size, savings⟩ := Job.principal_prepare prepared
    have actual : (graph.canonical, graph.program.count) = entry := by
      simpa [Job.execute, prepared, runGraph_exact] using executed
    rw [← actual, ← savings, size]

def Plan.executedStages : Plan d → List (Result d × Nat)
  | .last job =>
    match job.execute with
    | none => []
    | some (observed, cost) => [(⟨job.family, observed⟩, cost)]
  | .next job choose =>
    match job.execute with
    | none => []
    | some (observed, cost) => (⟨job.family, observed⟩, cost) :: (choose observed).executedStages

/-- Every selected stage is preserved with its actual observed family,
parameter, and member. Only the recorded ready cost is replaced. -/
theorem Plan.principal_executedStages (plan : Plan d) :
    plan.principal.executedStages = plan.executedStages.map (fun entry =>
      (entry.1, entry.1.1.formation.prepare.size + 3)) := by
  induction plan with
  | last job =>
    cases checked : job.execute with
    | none => simp [Plan.principal, Plan.executedStages, job.principal_execute, checked]
    | some entry =>
      obtain ⟨observed, cost⟩ := entry
      simp only [Plan.principal, Plan.executedStages, job.principal_execute, checked, Option.map_some, List.map_cons, List.map_nil]
      rfl
  | next job choose ih =>
    cases checked : job.execute with
    | none => simp [Plan.principal, Plan.executedStages, job.principal_execute, checked]
    | some entry =>
      obtain ⟨observed, cost⟩ := entry
      simp only [Plan.principal, Plan.executedStages, job.principal_execute, checked, Option.map_some, List.map_cons]
      exact congrArg (List.cons _) (ih observed)

namespace PrincipalFusionExample

open ComposedKanInference.Example (discreteFamily)

private def enclose [BEq a] [LawfulBEq a] (label : a) : Nat → Term (discreteFamily a) 1
  | 0 => .given label
  | n+1 => .compose () (enclose label n) .nil

private def stage [BEq a] [LawfulBEq a] (value : a) (depth : Nat) : Job 1 :=
  ⟨discreteFamily a, enclose value depth⟩

private def dependentRun (n : Nat) : Plan 1 :=
  .next (stage n 1) fun observed =>
    let m : Nat := observed.member.2
    let value : Fin (m+1) := ⟨m, Nat.lt_succ_self _⟩
    .next (stage value (if m < 3 then 2 else 3)) fun next =>
      let r : Nat := (show Fin (m+1) from next.member.2).val
      let successor : Fin (r+2) := ⟨r+1, Nat.lt_succ_self _⟩
      .last (stage successor 1)

private def costs (plan : Plan 1) := plan.executedStages.map Prod.snd

#guard costs (dependentRun 2) == [7, 10, 7]
#guard costs (dependentRun 4) == [7, 13, 7]
#guard costs (dependentRun 2).principal == [4, 4, 4]
#guard costs (dependentRun 4).principal == [4, 4, 4]

theorem final_index :
    (dependentRun 2).principal.run =
      some ⟨discreteFamily (Fin 4), (), ⟨(), ⟨3, by decide⟩⟩, rfl⟩ := by
  rw [← Plan.codeResult_exact, Plan.principal_codeResult]
  rfl

private def bad : Job 1 :=
  ⟨discreteFamily Nat, .compose () (.given 3) (.cons .top (.given 2) .nil)⟩

private def rejects : Plan 1 := .next (stage (2 : Nat) 1) (fun _ => .last bad)

#guard costs rejects == [7]
#guard costs rejects.principal == [4]
#guard rejects.principal.run.isNone

end PrincipalFusionExample
end NatCubical.Glue.Sections.ValueSelectedFamilies
