import CubicalPrincipalMatchingCanonicalTheory

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- Each substitution entry has the sort and cube of the variable it replaces. -/
abbrev DemandSubstitution (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (source target : DemandScope.{m,m,m} J) :=
  ∀ name : source.Variable, DemandTerm R target (source.sort name) (source.cube name)

namespace DemandTerm

variable {Γ Δ : DemandScope.{m,m,m} J}

def substitutePositive (entries : DemandSubstitution R Γ Δ) :
    ∀ {i d}, DemandTerm R Γ i d → DemandTerm R Δ i d
  | _, _, .var name => entries name
  | _, _, .restrict sub child => .restrict sub (substitutePositive entries child)
  | _, _, .project arrow child => .project arrow (substitutePositive entries child)
  | _, _, .call op input => .call op (fun slot => substitutePositive entries (input slot))

variable {Y : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {source : Γ.Env Y} {target : Δ.Env Y} {entries : DemandSubstitution R Γ Δ}

/-- Replace variables by certified computations without changing any evaluated member. -/
theorem Eval.substitutePositive {i d} {term : DemandTerm R Γ i d} {value : (Y.carrier i).At d}
    (evaluation : Eval records source term value)
    (entryEval : ∀ name, Eval records target (entries name) (source name)) :
    Eval records target (term.substitutePositive entries) value := by
  induction evaluation with
  | var name => exact entryEval name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact .call (fun slot => (arguments slot).substitutePositive entries) row ih

/-- At a functional target, evaluating substituted syntax and supplying the
evaluated arguments directly give the same witnesses of computation. -/
theorem eval_substitutePositive_iff
    (entryEval : ∀ name, Eval records target (entries name) (source name)) (functional : LedgerIteration.TargetEvaluation.Functional records)
    {i d} (term : DemandTerm R Γ i d) (value : (Y.carrier i).At d) :
    Eval records target (term.substitutePositive entries) value ↔ Eval records source term value := by
  refine ⟨?_, fun evaluate => evaluate.substitutePositive entryEval⟩
  intro evaluate
  induction term with
  | var name =>
    have same := LedgerIteration.TargetEvaluation.unique records target functional (entries name)
      (entryEval name) evaluate
    exact same ▸ Eval.var name
  | restrict sub child ih =>
    obtain ⟨entry, evaluated, same⟩ := LedgerIteration.TargetEvaluation.inspect records target evaluate
    exact same ▸ Eval.restrict sub (ih entry evaluated)
  | project arrow child ih =>
    obtain ⟨entry, evaluated, same⟩ := LedgerIteration.TargetEvaluation.inspect records target evaluate
    exact same ▸ Eval.project arrow (ih entry evaluated)
  | call op arguments ih =>
    obtain ⟨row, evaluated, same⟩ := LedgerIteration.TargetEvaluation.inspect records target evaluate
    exact same ▸ Eval.call arguments row (fun slot => ih slot _ (evaluated slot))

end DemandTerm

namespace DemandTest

variable {Γ Δ : DemandScope.{m,m,m} J}

def substitutePositive (entries : DemandSubstitution R Γ Δ) : DemandTest R Γ → DemandTest R Δ
  | .defined term => .defined (term.substitutePositive entries)
  | .equal first next => .equal (first.substitutePositive entries) (next.substitutePositive entries)

theorem holds_substitutePositive_iff {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    {source : Γ.Env Y} {target : Δ.Env Y} (entries : DemandSubstitution R Γ Δ)
    (entryEval : ∀ name, DemandTerm.Eval records target (entries name) (source name))
    (functional : LedgerIteration.TargetEvaluation.Functional records) (test : DemandTest R Γ) :
    (test.substitutePositive entries).Holds records target ↔ test.Holds records source := by
  cases test with
  | defined term =>
    exact exists_congr fun value => DemandTerm.eval_substitutePositive_iff entryEval functional term value
  | equal first next =>
    exact exists_congr fun value => and_congr
      (DemandTerm.eval_substitutePositive_iff entryEval functional first value)
      (DemandTerm.eval_substitutePositive_iff entryEval functional next value)

end DemandTest

namespace DemandTerm

variable {Γ : DemandScope.{m,m,m} J}

/-- Formation of an evaluable side of a constructor equation. A call can be
formed when its instantiated template tests occur among the hypotheses. -/
inductive Licensed (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (assumed : DemandTest R Γ → Prop) : ∀ {i d}, DemandTerm R Γ i d → Prop where
  | var (name : Γ.Variable) : Licensed templates assumed (.var name)
  | restrict {i d e} (sub : BoundSides.CubeSub d e) {term : DemandTerm R Γ i d} :
      Licensed templates assumed term → Licensed templates assumed (.restrict sub term)
  | project {i k d} (arrow : J.Hom i k) {term : DemandTerm R Γ i d} :
      Licensed templates assumed term → Licensed templates assumed (.project arrow term)
  | call (op : R.Operation) (arguments : DemandSubstitution R (R.scopeOf op) Γ) :
      (∀ slot, Licensed templates assumed (arguments slot)) →
      (∀ check, assumed ((templates.test op check).substitutePositive arguments)) →
      Licensed templates assumed (.call op arguments)
  | hypothesis {i d} (term : DemandTerm R Γ i d) :
      assumed (.defined term) → Licensed templates assumed term

theorem Licensed.evaluate {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumed : DemandTest R Γ → Prop} {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (full : LedgerIteration.FullTarget records templates) (env : Γ.Env Y)
    (premises : ∀ test, assumed test → test.Holds records env)
    {i d} {term : DemandTerm R Γ i d} (typed : Licensed templates assumed term) :
    ∃ value, Eval records env term value := by
  induction typed with
  | var name => exact ⟨env name, .var name⟩
  | restrict sub _ ih =>
    obtain ⟨entry, evaluation⟩ := ih
    exact ⟨_, .restrict sub evaluation⟩
  | project arrow _ ih =>
    obtain ⟨entry, evaluation⟩ := ih
    exact ⟨_, .project arrow evaluation⟩
  | call op arguments _ demands ih =>
    let input : (R.scopeOf op).Env Y := fun slot => Classical.choose (ih slot)
    have evaluated : ∀ slot, Eval records env (arguments slot) (input slot) :=
      fun slot => Classical.choose_spec (ih slot)
    obtain ⟨row, actual⟩ := full.eligible (op := op) input fun check =>
      (DemandTest.holds_substitutePositive_iff arguments evaluated full.functional
        (templates.test op check)).mp (premises _ (demands check))
    exact ⟨records.output row, .call arguments row fun slot => (actual slot).symm ▸ evaluated slot⟩
  | hypothesis term present => exact premises (.defined term) present

end DemandTerm

namespace ConstructorCharts

/-- A typed declaration keeps its written premises and independently
certifies that the two sides can be evaluated from those premises. -/
structure LicensedTheory (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) where
  theory : Theory R
  left : ∀ {i d} (rule : theory.Rule i d), DemandTerm.Licensed templates
    (fun test => ∃ part, (theory.declare rule).test part = test) (theory.declare rule).left
  right : ∀ {i d} (rule : theory.Rule i d), DemandTerm.Licensed templates
    (fun test => ∃ part, (theory.declare rule).test part = test) (theory.declare rule).right

theorem LicensedTheory.definedSides {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    (presentation : LicensedTheory templates) {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (full : LedgerIteration.FullTarget records templates) :
    presentation.theory.DefinedSides records := by
  intro i d rule env premises
  have holds : ∀ test, (∃ part, (presentation.theory.declare rule).test part = test) →
      test.Holds records env := by
    rintro _ ⟨part, rfl⟩
    exact premises part
  exact ⟨(presentation.left rule).evaluate full env holds,
    (presentation.right rule).evaluate full env holds⟩

/-- The canonical scheduled source models the original unguarded
declarations. No external definedness hypothesis is required. -/
theorem LicensedTheory.canonical_models (seed : LedgerIteration.State R)
    (presentation : LicensedTheory seed.live.templates) :
    presentation.theory.Models (presentation.theory.canonicalRecords seed) :=
  presentation.theory.canonical_source_models seed
    (presentation.definedSides (presentation.theory.canonical_full seed))

end ConstructorCharts

end NatCubical.Glue.Sections.PrincipalMatching
