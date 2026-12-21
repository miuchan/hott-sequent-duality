import CubicalFaithfulSourceSimulation

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms
open BoundSides (CubeSub)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {Γ Δ : List Family} {original : Family} {d e : Nat}

def sourceSetoid (Γ : List Family) (original : Family) (d : Nat) :
    Setoid (OpenExpr Γ original d) where
  r first next := quoteOpen first = quoteOpen next
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev SourceQuotient (Γ : List Family) (original : Family) (d : Nat) :=
  Quotient (sourceSetoid Γ original d)

namespace SourceQuotient

def present (term : OpenExpr Γ original d) : SourceQuotient Γ original d := Quotient.mk _ term

def written (term : SourceQuotient Γ original d) :
    OpenExpr (Γ.map family) (family original) d :=
  Quotient.lift quoteOpen (fun _ _ same => same) term

theorem written_present (term : OpenExpr Γ original d) : (present term).written = quoteOpen term := rfl

theorem written_injective {first next : SourceQuotient Γ original d}
    (same : first.written = next.written) : first = next := by
  revert same
  refine Quotient.inductionOn₂ first next ?_
  intro a b same
  exact Quotient.sound same

def Step (first next : SourceQuotient Γ original d) : Prop :=
  SourceComputationStep first.written next.written

abbrev Steps {Γ : List Family} {original : Family} {d : Nat} :=
  ReductionPath (Step (Γ := Γ) (original := original) (d := d))

theorem step_reflect {first : OpenExpr Γ original d} {next : SourceQuotient Γ original d}
    (move : Step (present first) next) :
    ∃ term, SourceComputationStep first term ∧ present term = next := by
  obtain ⟨term, step, quoted⟩ := quote_reflect_step move
  exact ⟨term, step, written_injective quoted⟩

theorem Step.stronglyNormalizing :
    WellFounded (fun next first : SourceQuotient Γ original d => Step first next) :=
  InvImage.wf written SourceComputationStep.stronglyNormalizing

private theorem lift_written {first next : OpenExpr (Γ.map family) (family original) d}
    (path : SourceComputationSteps first next) (start : SourceQuotient Γ original d)
    (same : start.written = first) :
    ∃ finish, Steps start finish ∧ finish.written = next := by
  induction path generalizing start with
  | refl => exact ⟨start, .refl _, same⟩
  | more step _ ih =>
    revert same step
    refine Quotient.inductionOn start ?_
    intro term step same
    rw [← same] at step
    obtain ⟨nextTerm, _, quoted⟩ := quote_reflect_step step
    obtain ⟨finish, tail, result⟩ := ih (present nextTerm) quoted
    have move : Step (present term) (present nextTerm) := by
      change SourceComputationStep (quoteOpen term) (quoteOpen nextTerm)
      rw [quoted]
      exact step
    exact ⟨finish, .more move tail, result⟩

theorem steps_iff_written {first next : SourceQuotient Γ original d} :
    Steps first next ↔ SourceComputationSteps first.written next.written := by
  constructor
  · intro path
    exact path.lift written (fun move => .single move)
  · intro path
    obtain ⟨finish, reduced, result⟩ := lift_written path first rfl
    exact written_injective result ▸ reduced

theorem paths_present {first next : OpenExpr Γ original d} (path : SourceComputationSteps first next) :
    Steps (present first) (present next) :=
  steps_iff_written.mpr (quote_computation_paths path)

theorem confluent {first left right : SourceQuotient Γ original d}
    (l : Steps first left) (r : Steps first right) : ReductionJoin Step left right := by
  revert l r
  refine Quotient.inductionOn first ?_
  intro term l r
  obtain ⟨joined, toLeft, toRight⟩ := quote_open_confluent term
    (steps_iff_written.mp l) (steps_iff_written.mp r)
  obtain ⟨finish, leftPath, writtenLeft⟩ := lift_written toLeft left rfl
  exact ⟨finish, leftPath, steps_iff_written.mpr (writtenLeft.symm ▸ toRight)⟩

/-- The original executable normalizer computes on classes without
choosing a representative of a denotation. -/
def normalize (term : SourceQuotient Γ original d) : SourceQuotient Γ original d :=
  Quotient.lift (fun term => present term.normalizeComputations.normal)
    (fun first next same => written_injective (by
      rw [written_present, written_present, ← quote_normal first, ← quote_normal next]
      exact congrArg (fun term : OpenExpr (Γ.map family) (family original) d =>
        term.normalizeComputations.normal) same)) term

theorem normalize_reduces (term : SourceQuotient Γ original d) : Steps term term.normalize := by
  refine Quotient.inductionOn term ?_
  intro original
  exact paths_present original.normalizeComputations.path

theorem normalize_terminal (term : SourceQuotient Γ original d) : ∀ next, ¬ Step term.normalize next := by
  refine Quotient.inductionOn term ?_
  intro original next move
  exact quote_terminal original.normalizeComputations.terminal next.written move

theorem normalize_unique (term : SourceQuotient Γ original d) {next : SourceQuotient Γ original d}
    (path : Steps term next) (terminal : ∀ other, ¬ Step next other) : term.normalize = next := by
  obtain ⟨_, left, right⟩ := confluent term.normalize_reduces path
  exact (left.eq_of_normal term.normalize_terminal).trans (right.eq_of_normal terminal).symm

theorem terminal_representative_cutFree (term : OpenExpr Γ original d)
    (terminal : ∀ next, ¬ Step (present term) next) : term.cutFree = true := by
  apply term.cutFree_iff_terminal.mpr
  intro next cut
  exact terminal (present next) (.inl (quote_cut_step cut))

theorem normalized_representative_cutFree (term : SourceQuotient Γ original d)
    (representative : OpenExpr Γ original d) (represents : present representative = term.normalize) :
    representative.cutFree = true :=
  terminal_representative_cutFree representative (represents.symm ▸ term.normalize_terminal)

def inferAt (term : SourceQuotient Γ original d) (env : Environment Γ d) (probe : CubeSub d e) :
    Option ((family original).Code e) :=
  term.written.inferAt (quoteEnvironment Γ env) probe

theorem inferAt_present (term : OpenExpr Γ original d) (env : Environment Γ d) (probe : CubeSub d e) :
    (present term).inferAt env probe = (term.inferAt env probe).map (quote original.codes.language) :=
  quote_open_infer term env probe

theorem Steps.inferAt_eq {first next : SourceQuotient Γ original d}
    (path : Steps first next) (env : Environment Γ d) (probe : CubeSub d e) :
    first.inferAt env probe = next.inferAt env probe := by
  have meanings := (sourceComputationSteps_sound (steps_iff_written.mp path)).observe
    (quoteEnvironment Γ env) probe
  change (first.inferAt env probe).map (family original).codes.denote =
    (next.inferAt env probe).map (family original).codes.denote at meanings
  cases left : first.inferAt env probe <;> cases right : next.inferAt env probe <;>
    rw [left, right] at meanings
  · cases meanings
  · cases meanings
  · exact congrArg some (family_faithful original e (Option.some.inj meanings))

theorem normalize_inferAt (term : SourceQuotient Γ original d) (env : Environment Γ d) (probe : CubeSub d e) :
    term.normalize.inferAt env probe = term.inferAt env probe :=
  (term.normalize_reduces.inferAt_eq env probe).symm

def act (substitution : MixedSubstitution Γ Δ d e) (term : SourceQuotient Γ original d) :
    SourceQuotient Δ original e :=
  Quotient.lift (fun term => present (substitution.act term))
    (fun first next same => written_injective (by
      rw [written_present, written_present, quote_mixed_act, quote_mixed_act]
      exact congrArg (quoteMixed substitution).act same)) term

theorem mixed_paths (substitution : MixedSubstitution Γ Δ d e)
    {first next : SourceQuotient Γ original d} (path : Steps first next) :
    Steps (act substitution first) (act substitution next) := by
  revert path
  refine Quotient.inductionOn₂ first next ?_
  intro first next path
  obtain ⟨term, reduced, quoted⟩ := quote_reflect_paths (steps_iff_written.mp path)
  change quoteOpen term = quoteOpen next at quoted
  have moved := quote_mixed_paths reduced substitution
  rw [quote_mixed_act substitution term, quoted, ← quote_mixed_act substitution next] at moved
  exact steps_iff_written.mpr moved

theorem normalize_act (substitution : MixedSubstitution Γ Δ d e) (term : SourceQuotient Γ original d) :
    (act substitution term.normalize).normalize = (act substitution term).normalize := by
  let acted := act substitution term.normalize
  exact ((act substitution term).normalize_unique
    ((mixed_paths substitution term.normalize_reduces).trans acted.normalize_reduces)
    acted.normalize_terminal).symm

end SourceQuotient
end NatCubical.Glue.Sections.FaithfulCodeQuotient
