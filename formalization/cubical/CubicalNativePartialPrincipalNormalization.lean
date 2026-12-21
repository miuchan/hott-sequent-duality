import CubicalNativeNatReductionSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization

open NativeJudgement (CompatibleStep innermostCutRoots)
open NativeJudgement.StepSearch (Answer Inspection RootQuery inspect cutQuery)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open RecursiveSystemTerms (pack)

namespace PartialPrincipalSearch

/-- A local implementation can reject a head with a proof, contract it with a witness,
    or leave the exact eligible head without a decision. -/
abbrev Query :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a), principalHead before = true → Option (Inspection strategyRoots.moves before)

def inspectHead (query : Query) {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true s a) : Option (Inspection strategyRoots.moves before) :=
  if eligible : principalHead before = true then query before eligible
  else some (.absent fun _ move => eligible (principalHead_required move))

def chosenRoots (query : Query) : NativeJudgement.RootRelation where
  moves before after := ∃ moves : strategyRoots.moves before after,
    inspectHead query before = some (.found ⟨after, moves⟩)

abbrev available (query : Query) := innermostCutRoots.union (chosenRoots query)

private def principal (query : Query) : RootQuery (chosenRoots query) := fun before =>
  match check : inspectHead query before with
  | some (.found ⟨target, move⟩) => .found ⟨target, move, check⟩
  | some (.absent noMove) => .absent fun target ⟨move, _⟩ => noMove target move
  | none => .absent fun _ ⟨_, positive⟩ => by rw [check] at positive; contradiction

def availableQuery (query : Query) : RootQuery (available query) := fun before =>
  match cutQuery before with
  | .found ⟨target, move⟩ => .found ⟨target, .inl move⟩
  | .absent noCut =>
    match principal query before with
    | .found ⟨target, move⟩ => .found ⟨target, .inr move⟩
    | .absent noRoot => .absent fun target move => move.elim (noCut target) (noRoot target)

/-- These self-edges are markers for missing evidence. They are searched independently and do not enter the reduction trace. -/
def pendingRoots (query : Query) : NativeJudgement.RootRelation where
  moves before after := inspectHead query before = none ∧ before = after

def pendingQuery (query : Query) : RootQuery (pendingRoots query) := fun before =>
  match check : inspectHead query before with
  | none => .found ⟨before, check, rfl⟩
  | some _ => .absent fun _ ⟨noneAt, _⟩ => by rw [check] at noneAt; contradiction

private theorem available_includes (query : Query) : (available query).Subset (innermostCutRoots.union strategyRoots) :=
  fun move => move.imp id (fun chosen => chosen.1)

private theorem inspectHead_covers {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (query : Query) {before after : NativeJudgement true s a} (move : strategyRoots.moves before after) :
    ∃ target, CompatibleStep ((available query).union (pendingRoots query)) before target := by
  cases check : inspectHead query before with
  | none => exact ⟨_, .root (.inr ⟨check, rfl⟩)⟩
  | some inspected =>
    cases inspected with
    | found candidate => exact ⟨_, .root (.inl (.inr ⟨candidate.property, check⟩))⟩
    | absent noMove => exact (noMove after move).elim

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

theorem noMove_of_checked (query : Query) (first : NativeCutProof s)
    (noAvailable : ∀ next, ¬ CompatibleStep (available query) first.proof next)
    (noPending : ∀ next, ¬ CompatibleStep (pendingRoots query) first.proof next) :
    ∀ next, ¬ ContextualNatBoundaryComputation first next := by
  intro next step
  obtain ⟨target, admitted⟩ := strategy_progress step
  have selected := contextualComputation_iff_compatible.mp admitted
  cases selected with
  | atProof selected =>
    obtain ⟨node, move⟩ := redirect_compatible (fromRules := innermostCutRoots.union strategyRoots)
      (into := (available query).union (pendingRoots query))
      (fun root => root.elim (fun cut => ⟨_, .root (.inl (.inl cut))⟩) (inspectHead_covers query)) selected
    exact move.splitUnion.elim (noAvailable node) (noPending node)

inductive Stop (query : Query) (first : NativeCutProof s) where
  | normal (terminal : ∀ next, ¬ ContextualNatBoundaryComputation first next)
  | pending (unresolved : NativeJudgement true s first.member)
      (locates : CompatibleStep (pendingRoots query) first.proof unresolved)

structure Run (query : Query) (first : NativeCutProof s) where
  last : NativeCutProof s
  trace : SimpleFunctions.ReductionPath Strategy first last
  stop : Stop query last
  reads : last.inferredMember = first.inferredMember

/-- Execute the decreasing certified steps. Remaining undecided heads stay distinct from verified terminal proofs. -/
def run (query : Query) (first : NativeCutProof s) : Run query first :=
  strategy_stronglyNormalizing.fix (C := Run query) (fun current recurse =>
    match inspect (availableQuery query) current.proof with
    | .found ⟨proof, actual⟩ =>
      let next := pack proof
      have step : Strategy current next := contextualComputation_iff_compatible.mpr (by
        cases current
        exact .atProof (actual.weakenRoots (available_includes query)))
      let result := recurse next step
      ⟨result.last, .more step result.trace, result.stop, result.reads.trans
        (natBoundary_trace_reads (.single (strategy_includes step))).symm⟩
    | .absent noAvailable =>
      match inspect (pendingQuery query) current.proof with
      | .found ⟨target, missing⟩ => ⟨current, .refl _, .pending target missing, rfl⟩
      | .absent noPending => ⟨current, .refl _, .normal (noMove_of_checked query current noAvailable noPending), rfl⟩) first

theorem terminal_of_no_pending {query : Query} {first : NativeCutProof s} (result : Run query first)
    (covered : ∀ target, ¬ CompatibleStep (pendingRoots query) result.last.proof target) :
    ∀ next, ¬ ContextualNatBoundaryComputation result.last next := by
  cases result.stop with
  | normal terminal => exact terminal
  | pending target missing => exact (covered target missing).elim

/-- New head evidence can resume the search at its actual residual proof.
The previously certified reductions are retained as part of the final trace. -/
def resume {query : Query} {first : NativeCutProof s} (earlier : Run query first) (nextQuery : Query) : Run nextQuery first :=
  let later := run nextQuery earlier.last
  ⟨later.last, earlier.trace.trans later.trace, later.stop, later.reads.trans earlier.reads⟩

theorem resume_retains {query : Query} {first : NativeCutProof s} (earlier : Run query first) (nextQuery : Query) :
    SimpleFunctions.ReductionPath ContextualNatBoundaryComputation first (resume earlier nextQuery).last :=
  (resume earlier nextQuery).trace.lift id (fun step => .single (strategy_includes step))

end PartialPrincipalSearch
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization
