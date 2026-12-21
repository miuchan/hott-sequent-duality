import CubicalOpenSourceComputationNormalizer

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)
open ReadyCuts (Task)

variable {Γ : List Family} {family : Family} {d e f : Nat}

def PartialEnvironment.merge (first next : PartialEnvironment Γ d) : PartialEnvironment Γ d :=
  fun {_} name => (first name).orElse (fun _ => next name)

theorem PartialEnvironment.complete_merge (first next : PartialEnvironment Γ d) (fallback : Environment Γ d) :
    (PartialEnvironment.complete (first.merge next) fallback : Environment Γ d) =
      (first.complete (next.complete fallback) : Environment Γ d) := by
  funext family name
  change ((first name).orElse (fun _ => next name)).getD (fallback name) =
    (first name).getD ((next name).getD (fallback name))
  cases first name <;> rfl

theorem PartialEnvironment.complete_reindex (known : PartialEnvironment Γ d) (fallback : Environment Γ d)
    (sub : CubeSub d e) :
    (Environment.reindex (known.complete fallback) sub : Environment Γ e) =
      (PartialEnvironment.complete (known.reindex sub) (fallback.reindex sub) : Environment Γ e) := by
  funext family name
  change ((known name).getD (fallback name)).reindex sub =
    ((known name).map (fun entry => entry.reindex sub)).getD ((fallback name).reindex sub)
  cases known name <;> rfl

def PartialEnvironment.asSubstitution (known : PartialEnvironment Γ d) : OrdinarySubstitution Γ Γ d :=
  fun {_} name => match known name with
  | none => .var name
  | some value => .closed value

theorem PartialEnvironment.asSubstitution_instantiates (known : PartialEnvironment Γ d)
    (fallback : Environment Γ d) :
    (OrdinarySubstitution.instantiate known.asSubstitution fallback : Environment Γ d) =
      (known.complete fallback : Environment Γ d) := by
  funext family name
  change ((known.asSubstitution name).instantiate fallback) = (known name).getD (fallback name)
  simp only [PartialEnvironment.asSubstitution]
  cases known name <;> rfl

theorem PartialEnvironment.asSubstitution_reindex (known : PartialEnvironment Γ d) (sub : CubeSub d e) :
    (OrdinarySubstitution.reindex known.asSubstitution sub : OrdinarySubstitution Γ Γ e) =
      (PartialEnvironment.asSubstitution (known.reindex sub) : OrdinarySubstitution Γ Γ e) := by
  funext family name
  change (known.asSubstitution name).reindex sub = (PartialEnvironment.asSubstitution (known.reindex sub) name)
  simp only [PartialEnvironment.asSubstitution, PartialEnvironment.reindex]
  cases known name <;> rfl

/-- Install known ordinary computations while leaving the other
variable occurrences in the same typed context. -/
def OpenExpr.install (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d) : OpenExpr Γ family d :=
  term.substVars known.asSubstitution

theorem OpenExpr.install_exact (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (fallback : Environment Γ d) (probe : CubeSub d e) :
    ((term.install known).inferAt fallback probe).map family.codes.denote =
      (term.inferAt (known.complete fallback) probe).map family.codes.denote := by
  have staged := term.inferAt_after_subst known.asSubstitution fallback probe
  rwa [known.asSubstitution_instantiates fallback] at staged

theorem OpenExpr.install_reindex (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (sub : CubeSub d e) :
    ((term.install known).reindex sub).Same ((term.reindex sub).install (known.reindex sub)) := by
  have compared := term.reindex_subst known.asSubstitution sub
  rwa [known.asSubstitution_reindex sub] at compared

def OpenExpr.specialize (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d) :
    SourceComputationNormal (term.install known) :=
  (term.install known).normalizeComputations

theorem OpenExpr.specialize_after_install_reindex (term : OpenExpr Γ family d)
    (known : PartialEnvironment Γ d) (sub : CubeSub d e) :
    ((term.install known).reindex sub).Same ((term.reindex sub).specialize (known.reindex sub)).normal :=
  (term.install_reindex known sub).trans ((term.reindex sub).specialize (known.reindex sub)).sound

theorem OpenExpr.specialize_exact (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (fallback : Environment Γ d) (probe : CubeSub d e) :
    ((term.specialize known).normal.inferAt fallback probe).map family.codes.denote =
      (term.inferAt (known.complete fallback) probe).map family.codes.denote :=
  ((term.specialize known).sound.observe fallback probe).symm.trans (term.install_exact known fallback probe)

/-- An assigned entry can be supplied by any representation that has
the same accepted observations at every signed probe. -/
def PartialEnvironment.CompletedBy (known : PartialEnvironment Γ d) (env : Environment Γ d) : Prop :=
  ∀ {family} (name : Variable Γ family) {entry : Expr family d}, known name = some entry →
    ∀ {e} (sub : CubeSub d e), (entry.inferAt sub).map family.codes.denote =
      ((env name).inferAt sub).map family.codes.denote

theorem PartialEnvironment.CompletedBy.compare {known : PartialEnvironment Γ d} {env : Environment Γ d}
    (agrees : PartialEnvironment.CompletedBy known env) :
    Environment.Same (known.complete env) env := by
  intro family name e sub
  cases h : known name with
  | none => simp only [PartialEnvironment.complete, h, Option.getD_none]
  | some entry =>
    simpa only [PartialEnvironment.complete, h, Option.getD_some] using agrees name h sub

theorem OpenExpr.specialize_completed (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (env : Environment Γ d) (agrees : PartialEnvironment.CompletedBy known env) (probe : CubeSub d e) :
    ((term.specialize known).normal.inferAt env probe).map family.codes.denote =
      (term.inferAt env probe).map family.codes.denote :=
  (term.specialize_exact known env probe).trans (term.inferAt_environment agrees.compare probe)

/-- Staged assignment consumes only previously unassigned entries. -/
theorem OpenExpr.specialize_merge (term : OpenExpr Γ family d) (first next : PartialEnvironment Γ d) :
    (((term.specialize first).normal).specialize next).normal.Same (term.specialize (first.merge next)).normal := by
  apply OpenExpr.Same.of_observe
  intro env e sub
  rw [OpenExpr.specialize_exact, OpenExpr.specialize_exact, OpenExpr.specialize_exact,
    first.complete_merge next env]

/-- Residual evaluation commutes with staged signed observations on
the pulled environment. The unnormalized installation also compares
the two orders in independently supplied target environments. -/
theorem OpenExpr.specialize_reindex (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (fallback : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f) :
    ((((term.specialize known).normal).reindex sub).inferAt (fallback.reindex sub) probe).map family.codes.denote =
      (((term.reindex sub).specialize (known.reindex sub)).normal.inferAt
        (fallback.reindex sub) probe).map family.codes.denote := by
  rw [OpenExpr.inferAt_after_reindex, OpenExpr.specialize_exact, OpenExpr.specialize_exact,
    ← known.complete_reindex fallback sub, OpenExpr.inferAt_after_reindex]

theorem OpenExpr.specialize_execution (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
    (fallback : Environment Γ d) (probe : CubeSub d e) :
    ((term.specialize known).normal.parallelExecution fallback probe).run.down =
      (term.parallelExecution (known.complete fallback) probe).run.down := by
  rw [Task.run_exact, Task.run_exact, OpenExpr.parallelExecution_exact, OpenExpr.parallelExecution_exact]
  exact term.specialize_exact known fallback probe

/-- The initial transition installs the known entries exactly once.
Thereafter every contextual source contraction is available. -/
inductive SpecializationState (Γ : List Family) (family : Family) (d : Nat) where
  | initial (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d)
  | residual (term : OpenExpr Γ family d)

namespace SpecializationState

inductive Step : SpecializationState Γ family d → SpecializationState Γ family d → Prop where
  | install (term : OpenExpr Γ family d) (known : PartialEnvironment Γ d) :
      Step (.initial term known) (.residual (term.install known))
  | contract {first next : OpenExpr Γ family d} (move : SourceComputationStep first next) :
      Step (.residual first) (.residual next)

abbrev Steps {Γ : List Family} {family : Family} {d : Nat} := ReductionPath (Step (Γ := Γ) (family := family) (d := d))

private def rank : SpecializationState Γ family d → Nat × (Nat × Nat)
  | .initial _ _ => (1, 0, 0)
  | .residual term => (0, term.computationRank)

theorem stronglyNormalizing :
    WellFounded (fun next first : SpecializationState Γ family d => Step first next) := by
  apply Subrelation.wf
    (r := fun next first => Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (rank next) (rank first))
  · intro next first move
    cases move with
    | install => exact Prod.Lex.left _ _ (Nat.zero_lt_succ 0)
    | contract move => exact Prod.Lex.right _ (SourceComputationStep.decreases move)
  · exact InvImage.wf rank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

def observe (state : SpecializationState Γ family d) (fallback : Environment Γ d) (probe : CubeSub d e) :
    Option (family.At e) :=
  match state with
  | .initial term known => (term.inferAt (known.complete fallback) probe).map family.codes.denote
  | .residual term => (term.inferAt fallback probe).map family.codes.denote

theorem Step.preserves {first next : SpecializationState Γ family d} (move : Step first next)
    (fallback : Environment Γ d) (probe : CubeSub d e) : next.observe fallback probe = first.observe fallback probe := by
  cases move with
  | install term known => exact term.install_exact known fallback probe
  | contract step => exact ((SourceComputationStep.sound step).observe fallback probe).symm

theorem Steps.preserves {first next : SpecializationState Γ family d} (path : Steps first next)
    (fallback : Environment Γ d) (probe : CubeSub d e) : next.observe fallback probe = first.observe fallback probe := by
  induction path with
  | refl => rfl
  | more move _ tail => exact tail.trans (move.preserves fallback probe)

theorem reaches_normal (state : SpecializationState Γ family d) :
    ∃ term, Steps state (.residual term) ∧ term.computationTerminal := by
  have liftPath {first next : OpenExpr Γ family d} (path : SourceComputationSteps first next) :
      Steps (.residual first) (.residual next) :=
    path.lift SpecializationState.residual (fun step => .single (.contract step))
  cases state with
  | initial term known =>
    let normal := term.specialize known
    exact ⟨normal.normal, .more (.install term known) (liftPath normal.path), normal.terminal⟩
  | residual term =>
    let normal := term.normalizeComputations
    exact ⟨normal.normal, liftPath normal.path, normal.terminal⟩

theorem confluent_observed {source left right : SpecializationState Γ family d}
    (first : Steps source left) (next : Steps source right) :
    ∃ result nextResult, Steps left (.residual result) ∧ Steps right (.residual nextResult) ∧
      result.computationTerminal ∧ nextResult.computationTerminal ∧ result.Same nextResult := by
  obtain ⟨result, l, lDone⟩ := reaches_normal left
  obtain ⟨nextResult, r, rDone⟩ := reaches_normal right
  exact ⟨result, nextResult, l, r, lDone, rDone, OpenExpr.Same.of_observe (fun env {_} sub =>
    (Steps.preserves (first.trans l) env sub).trans (Steps.preserves (next.trans r) env sub).symm)⟩

end SpecializationState

namespace SourceSpecializationExample

open ComposedKanInference.Example (discreteFamily)

private abbrev scalar := discreteFamily Nat
private abbrev context := [scalar, scalar]

private def add : Binary scalar scalar scalar where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate x y _ := ⟨(), x.2 + y.2⟩
  code x y _ := x + y
  sound _ _ _ := rfl
  valid_restrict _ _ := True.intro
  natural _ _ := rfl

private def source : OpenExpr context scalar 1 :=
  .binary add
    (.compose () (.var (.there .here))
      (.cons (.literal 0 true) (.var (.there .here)) .nil))
    (.var .here)

private def known : PartialEnvironment context d := by
  intro family name
  cases name with
  | here => exact none
  | there previous =>
    cases previous with
    | here => exact some (.ordinary (.given 7))
    | there impossible => nomatch impossible

private def assignments (value : Nat) : Environment context d := by
  intro family name
  cases name with
  | here => exact .ordinary (.given value)
  | there previous =>
    cases previous with
    | here => exact .ordinary (.given 100)
    | there impossible => nomatch impossible

private def shape : Bool :=
  match (source.specialize known).normal with
  | .binary _ (.closed (.ordinary (.given _))) (.var .here) => true
  | _ => false

private def later (value : Nat) : PartialEnvironment context d :=
  PartialEnvironment.extend PartialEnvironment.empty (.ordinary (.given value))

#guard shape
#guard ((source.specialize known).normal.inferAt (assignments 3) CubeSub.identity : Option Nat) == some 10
#guard ((source.specialize known).normal.inferAt (assignments 12) CubeSub.identity : Option Nat) == some 19
#guard (((source.specialize known).normal.specialize (later 3)).normal.closedRead : Option Nat) == some 10

theorem parametric_residual (value : Nat) (probe : CubeSub 1 e) :
    ((source.specialize known).normal.inferAt (assignments value) probe).map scalar.codes.denote =
      (source.inferAt (known.complete (assignments value)) probe).map scalar.codes.denote :=
  source.specialize_exact known (assignments value) probe

end SourceSpecializationExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
