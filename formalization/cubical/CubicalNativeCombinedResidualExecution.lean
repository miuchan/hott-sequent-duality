import CubicalNativeFuellessOrdinaryNormalization
import CubicalNativeScopedOrdinaryNormalization
import CubicalNativeConversionStackNormalization
import CubicalNativeFiniteResidualExecution
import CubicalNativeResidualGapNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CombinedResidualExecution

open NativeCutProof.NatNormalization
open NativeCutProof (endpointSkeletonRank endpointReplayRank EndpointSkeletonOrder)
open NativeJudgement (Rule RuleTree)
open ResidualReceiptDiscovery (Hints)
open GeneratedFormation (Names Resolver)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

mutual
private def logicalWeight : RuleTree → Nat
  | .node _ children => 2 + childWeight children
termination_by tree => sizeOf tree
decreasing_by
  simp only [RuleTree.node.sizeOf_spec]
  omega

private def childWeight : List RuleTree → Nat
  | [] => 1
  | child :: rest => 1 + logicalWeight child + childWeight rest
termination_by children => sizeOf children
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]; omega
end

private theorem ruleWeight (rule : Rule) : sizeOf rule = 1 := by cases rule <;> rfl

mutual
private theorem logicalWeight_eq : ∀ tree, logicalWeight tree = sizeOf tree
  | .node rule children => by
    rw [logicalWeight, RuleTree.node.sizeOf_spec, ruleWeight, childWeight_eq]
termination_by tree => sizeOf tree
decreasing_by
  simp only [RuleTree.node.sizeOf_spec]
  omega

private theorem childWeight_eq : ∀ children, childWeight children = sizeOf children
  | [] => by rw [childWeight, List.nil.sizeOf_spec]
  | child :: rest => by
    rw [childWeight, List.cons.sizeOf_spec, logicalWeight_eq, childWeight_eq]
termination_by children => sizeOf children
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]; omega
end

/-- A computable copy of the same native rank, used to distinguish an
    empty pass from strict progress without equality of semantic payloads. -/
def rank (proof : NativeCutProof scope) : ((Nat × Nat) × Nat) × Nat :=
  (((logicalWeight proof.proof.tree, proof.proof.explicitCuts), proof.proof.conversionCount), proof.proof.skeleton.number)

theorem rank_eq (proof : NativeCutProof scope) : rank proof = proof.endpointSkeletonRank := by
  unfold rank endpointSkeletonRank endpointReplayRank
  rw [logicalWeight_eq]

private abbrev Earlier (scope : Telescope c n) :=
  Relation.TransGen (fun next first : NativeCutProof scope => Integrated.Exact first next)

private theorem trace_stationary_or_earlier {first last : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact first last) : last = first ∨ Earlier scope last first := by
  induction trace with
  | refl => exact .inl rfl
  | more edge _ tail =>
    rcases tail with rfl | smaller
    · exact .inr (.single edge)
    · exact .inr (.tail smaller edge)

private theorem ranks_follow {first last : NativeCutProof scope} (earlier : Earlier scope last first) :
    Relation.TransGen EndpointSkeletonOrder (rank last) (rank first) := by
  induction earlier with
  | single step => exact .single (by simpa only [rank_eq] using Integrated.exact_rank step)
  | tail _ step ih => exact .tail ih (by simpa only [rank_eq] using Integrated.exact_rank step)

private theorem rankPaths_wf : WellFounded (Relation.TransGen EndpointSkeletonOrder) :=
  (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf.transGen

private theorem no_rank_cycle (value : ((Nat × Nat) × Nat) × Nat) :
    ¬ Relation.TransGen EndpointSkeletonOrder value value := by
  have accessible := rankPaths_wf.apply value
  induction accessible with
  | intro node _ smaller => exact fun edge => smaller node edge edge

private theorem stationary {first last : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first last)
    (same : rank last = rank first) : last = first := by
  rcases trace_stationary_or_earlier trace with equal | earlier
  · exact equal
  · have lowered := ranks_follow earlier
    rw [same] at lowered
    exact (no_rank_cycle _ lowered).elim

private theorem earlier_of_rank_ne {first last : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first last)
    (different : rank last ≠ rank first) : Earlier scope last first :=
  (trace_stationary_or_earlier trace).resolve_left (fun same => different (congrArg rank same))

private theorem before_of_return {first middle last : NativeCutProof scope}
    (firstPass : ReductionPath Integrated.Exact first middle) (suffix : ReductionPath Integrated.Exact middle last)
    (same : last = first) : middle = first := by
  rcases trace_stationary_or_earlier firstPass with equal | earlier
  · exact equal
  · rcases trace_stationary_or_earlier suffix with equal | later
    · exact equal.symm.trans same
    · have cycle := later.trans earlier
      rw [same] at cycle
      exact (no_rank_cycle _ (ranks_follow cycle)).elim

abbrev Probes := Integrated.ConversionDecision.ProbeLookup

variable {names : Names} (forms : Resolver names) (probes : Probes)
  (hints : Hints) (checks : Integrated.Partial.Query)

/-- Try the scoped evaluator first and retain the weak-body evaluator
    when a registered head is unavailable inside an abstraction. -/
def attemptOrdinary (source : NativeCutProof scope) : Option (FiniteOrdinaryNormalization.Execution source.proof) :=
  (ScopedOrdinaryNormalization.execute forms source).orElse fun _ => FuellessOrdinaryNormalization.execute forms source

private structure OrdinaryPass (source : NativeCutProof scope) where
  last : NativeCutProof scope
  trace : ReductionPath Integrated.Exact source last
  selected : ∀ answer, attemptOrdinary forms source = some answer → pack answer.reduct = last

private def prepareOrdinary (source : NativeCutProof scope) (answer : Option (FiniteOrdinaryNormalization.Execution source.proof))
    (found : attemptOrdinary forms source = answer) : OrdinaryPass forms source :=
  match answer with
  | none => ⟨source, .refl _, fun _ accepted => by rw [found] at accepted; contradiction⟩
  | some ordinary => ⟨pack ordinary.reduct, ordinary.exactTrace, fun _ accepted =>
      congrArg (fun result => pack result.reduct) (Option.some.inj (accepted.symm.trans found))⟩

private def ordinaryPass (source : NativeCutProof scope) : OrdinaryPass forms source :=
  prepareOrdinary forms source _ rfl

private theorem ordinaryPass_eq {source : NativeCutProof scope}
    {answer : FiniteOrdinaryNormalization.Execution source.proof}
    (chosen : attemptOrdinary forms source = some answer) :
    ordinaryPass forms source = prepareOrdinary forms source (some answer) chosen := by
  let prepare (answer : {value // attemptOrdinary forms source = value}) :=
    prepareOrdinary forms source answer.val answer.property
  let first : {value // attemptOrdinary forms source = value} := ⟨_, rfl⟩
  let next : {value // attemptOrdinary forms source = value} := ⟨some answer, chosen⟩
  have same : first = next := Subtype.ext (by exact chosen)
  exact congrArg prepare same

private theorem same_ordinary_step {before after : NativeCutProof scope} (pass : OrdinaryPass forms before)
    (returned : after = before) (atPass : after = pass.last) :
    ∀ answer, attemptOrdinary forms after = some answer → pack answer.reduct = after := by
  subst after
  intro answer accepted
  exact (pass.selected answer accepted).trans atPass.symm

abbrev localChecks : Integrated.Partial.Query := NativeCutProof.ConstructorTerminals.withTerminals checks

/-- A stalled result retains the real exact trace and the unresolved
    local-reader data. Each of the three engines has stopped advancing
    this particular proof. -/
structure Stalled (source : NativeCutProof scope) where
  search : ResidualReceiptDiscovery.Result hints (localChecks checks) source
  terminalMissing : FiniteResidualExecution.readTerminal (localChecks checks) search.search = none
  conversionMissing : NativeCutProof.ConversionStackNormalization.run forms probes search.search.last = none
  ordinaryStationary : ∀ answer, attemptOrdinary forms search.search.last = some answer →
    pack answer.reduct = search.search.last

private theorem terminal_read_prepend (checks : Integrated.Partial.Query) {source target : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact source target) (searched : Integrated.Partial.Run checks target) :
    FiniteResidualExecution.readTerminal checks (searched.prepend trace) =
      FiniteResidualExecution.readTerminal checks searched := by
  cases searched with
  | mk last steps stopped exhausted reads =>
    cases stopped <;> rfl

private def Stalled.prepend {source target : NativeCutProof scope} (trace : ReductionPath Integrated.Exact source target)
    (stalled : Stalled forms probes hints checks target) : Stalled forms probes hints checks source :=
  ⟨stalled.search.prepend hints (localChecks checks) trace,
    (terminal_read_prepend (localChecks checks) trace stalled.search.search).trans stalled.terminalMissing,
    stalled.conversionMissing, stalled.ordinaryStationary⟩

inductive Result (source : NativeCutProof scope) where
  | terminal (normal : Integrated.Result source)
  | stalled (ending : Stalled forms probes hints checks source)

def Result.last {source : NativeCutProof scope} : Result forms probes hints checks source → NativeCutProof scope
  | .terminal normal => normal.last
  | .stalled ending => ending.search.search.last

theorem Result.trace {source : NativeCutProof scope} (result : Result forms probes hints checks source) :
    ReductionPath Integrated.Exact source result.last := by
  cases result with
  | terminal normal => exact normal.trace
  | stalled ending => exact ending.search.search.trace

theorem Result.reads {source : NativeCutProof scope} (result : Result forms probes hints checks source) :
    result.last.inferredMember = source.inferredMember := (Integrated.trace_reads result.trace).symm

/-- Preserve the original combined prefix when a later reader supplies
    additional certified decisions at its residual. -/
def Result.prepend {source target : NativeCutProof scope} (trace : ReductionPath Integrated.Exact source target) :
    Result forms probes hints checks target → Result forms probes hints checks source
  | .terminal normal => .terminal (normal.prepend trace)
  | .stalled ending => .stalled (ending.prepend forms probes hints checks trace)

theorem Result.prepend_last {source target : NativeCutProof scope} (trace : ReductionPath Integrated.Exact source target)
    (tail : Result forms probes hints checks target) :
    (tail.prepend forms probes hints checks trace).last = tail.last := by
  cases tail <;> rfl

private def runCycle (before : NativeCutProof scope) (ordinary : OrdinaryPass forms before)
    (recurse : ∀ last, Earlier scope last before → Result forms probes hints checks last) :
    Result forms probes hints checks before :=
  match converted : NativeCutProof.ConversionStackNormalization.run forms probes ordinary.last with
  | some normal => .terminal (normal.prepend ordinary.trace)
  | none =>
    let residual := ResidualReceiptDiscovery.run hints (localChecks checks) ordinary.last
    let trace := ordinary.trace.trans residual.search.trace
    match stopped : FiniteResidualExecution.readTerminal (localChecks checks) residual.search with
    | some finished => .terminal ⟨residual.search.last, trace, finished.down, (Integrated.trace_reads trace).symm⟩
    | none =>
      if same : rank residual.search.last = rank before then
        have unchanged := stationary trace same
        have ordinarySame := before_of_return ordinary.trace residual.search.trace unchanged
        have atOrdinary : residual.search.last = ordinary.last := unchanged.trans ordinarySame.symm
        let ending : Stalled forms probes hints checks ordinary.last :=
          ⟨residual, stopped, atOrdinary.symm ▸ converted,
            same_ordinary_step forms ordinary unchanged atOrdinary⟩
        .stalled (ending.prepend forms probes hints checks ordinary.trace)
      else (recurse residual.search.last (earlier_of_rank_ne trace same)).prepend forms probes hints checks trace

/-- Alternate the independent ordinary, conversion and local receipt
    readers. Restart on the actual residual only after strict progress
    of the combined pass. Unavailable semantic comparisons stay pending. -/
def run (source : NativeCutProof scope) : Result forms probes hints checks source :=
  Integrated.exact_stronglyNormalizing.transGen.fix (C := Result forms probes hints checks)
    (fun before recurse => runCycle forms probes hints checks before (ordinaryPass forms before) recurse) source

private theorem run_eq (source : NativeCutProof scope) :
    run forms probes hints checks source =
      runCycle forms probes hints checks source (ordinaryPass forms source) (fun last _ => run forms probes hints checks last) := by
  unfold run
  rw [WellFounded.fix_eq]

/-- When the ordinary and conversion phases finish on the initial pass,
    the combined normalizer uses precisely that conversion result and
    retains the entire original ordinary trace. -/
theorem run_of_first_pass (source : NativeCutProof scope)
    {ordinary : FiniteOrdinaryNormalization.Execution source.proof}
    (chosen : attemptOrdinary forms source = some ordinary)
    {normal : Integrated.Result (pack ordinary.reduct)}
    (converted : NativeCutProof.ConversionStackNormalization.run forms probes (pack ordinary.reduct) = some normal) :
    run forms probes hints checks source = .terminal (normal.prepend ordinary.exactTrace) := by
  have samePass := congrArg
    (fun pass => runCycle forms probes hints checks source pass (fun last _ => run forms probes hints checks last))
    (ordinaryPass_eq forms chosen)
  refine (run_eq forms probes hints checks source).trans (samePass.trans ?_)
  unfold runCycle
  dsimp only [prepareOrdinary]
  split
  · rename_i actual returned
    have same := Option.some.inj (returned.symm.trans converted)
    cases same
    rfl
  · rename_i unavailable
    rw [converted] at unavailable
    contradiction

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CombinedResidualExecution
