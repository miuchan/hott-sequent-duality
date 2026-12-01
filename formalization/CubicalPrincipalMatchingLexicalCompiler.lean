import CubicalPrincipalMatchingPositiveCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace DemandScope

/-- Add a fresh lexical variable with a specified sort and cube. -/
def bindValue (scope : DemandScope.{m,m,m} J) (i : J.Obj) (d : Nat) :
    DemandScope.{m,m,m} J where
  Variable := Sum PUnit scope.Variable
  sort
    | .inl _ => i
    | .inr name => scope.sort name
  cube
    | .inl _ => d
    | .inr name => scope.cube name

def Env.bindValue {Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J} {i d}
    (env : Γ.Env Y) (value : (Y.carrier i).At d) : (Γ.bindValue i d).Env Y
  | .inl _ => value
  | .inr name => env name

end DemandScope

namespace DemandSubstitution

def bindValue {Γ : DemandScope.{m,m,m} J} {i d} (bound : DemandTerm R Γ i d) :
    DemandSubstitution R (Γ.bindValue i d) Γ
  | .inl _ => bound
  | .inr name => .var name

theorem bindValue_eval {Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    {env : Γ.Env Y} {i d} {bound : DemandTerm R Γ i d} {value : (Y.carrier i).At d}
    (evaluated : DemandTerm.Eval records env bound value) :
    ∀ name, DemandTerm.Eval records env (bindValue bound name) (env.bindValue value name)
  | .inl _ => evaluated
  | .inr name => .var name

end DemandSubstitution

/-- Positive surface expressions have precisely scoped and sorted arguments.
The let body sees the new value in addition to all previous variables. -/
inductive PositiveExpr (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) :
    DemandScope.{m,m,m} J → J.Obj → Nat → Type (m + 1) where
  | term {Γ} {i d} : DemandTerm R Γ i d → PositiveExpr R Γ i d
  | restrict {Γ} {i d e} (sub : CubeSub d e) : PositiveExpr R Γ i d → PositiveExpr R Γ i e
  | project {Γ} {i k d} (arrow : J.Hom i k) : PositiveExpr R Γ i d → PositiveExpr R Γ k d
  | call {Γ} (op : R.Operation) (arguments : ∀ slot : R.Slot op,
      PositiveExpr R Γ (R.inputSort op slot) (R.inputCube op slot)) :
      PositiveExpr R Γ (R.outputSort op) (R.outputCube op)
  | letValue {Γ} {i d k e} (bound : PositiveExpr R Γ i d)
      (body : PositiveExpr R (Γ.bindValue i d) k e) : PositiveExpr R Γ k e

namespace PositiveExpr

def compile : ∀ {Γ i d}, PositiveExpr R Γ i d → DemandTerm R Γ i d
  | _, _, _, .term atom => atom
  | _, _, _, .restrict sub child => .restrict sub child.compile
  | _, _, _, .project arrow child => .project arrow child.compile
  | _, _, _, .call op arguments => .call op (fun slot => (arguments slot).compile)
  | _, _, _, .letValue bound body => body.compile.substitutePositive (DemandSubstitution.bindValue bound.compile)

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

/-- Evaluation is strict at a let, also when the body has no fresh-variable occurrences. -/
inductive Eval : ∀ {Γ i d}, Γ.Env Y → PositiveExpr R Γ i d → (Y.carrier i).At d → Prop where
  | term {Γ i d} {env : Γ.Env Y} {term : DemandTerm R Γ i d} {value} :
      DemandTerm.Eval records env term value → Eval env (.term term) value
  | restrict {Γ i d e} (sub : CubeSub d e) {env : Γ.Env Y} {child : PositiveExpr R Γ i d} {value} :
      Eval env child value → Eval env (.restrict sub child) ((Y.carrier i).restrict value sub)
  | project {Γ i k d} (arrow : J.Hom i k) {env : Γ.Env Y} {child : PositiveExpr R Γ i d} {value} :
      Eval env child value → Eval env (.project arrow child) ((Y.arrow arrow).apply value)
  | call {Γ op} {env : Γ.Env Y} (arguments : ∀ slot : R.Slot op,
      PositiveExpr R Γ (R.inputSort op slot) (R.inputCube op slot))
      (row : records.Row op) (inputs : ∀ slot, Eval env (arguments slot) (records.input row slot)) :
      Eval env (.call op arguments) (records.output row)
  | letValue {Γ i d k e} {env : Γ.Env Y} {bound : PositiveExpr R Γ i d}
      {body : PositiveExpr R (Γ.bindValue i d) k e} {value result} :
      Eval env bound value → Eval (env.bindValue value) body result → Eval env (.letValue bound body) result

variable {records} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env Y}

theorem Eval.compile {i d} {expr : PositiveExpr R Γ i d} {value : (Y.carrier i).At d}
    (evaluated : Eval records env expr value) : DemandTerm.Eval records env expr.compile value := by
  induction evaluated with
  | term evaluation => exact evaluation
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih => exact .call (fun slot => (arguments slot).compile) row ih
  | letValue _ _ fromBound fromBody =>
    exact fromBody.substitutePositive (DemandSubstitution.bindValue_eval fromBound)

/-- In a lexical body the available hypotheses are pulled back by the
substitution for the fresh variable. The bound itself always needs a derivation. -/
inductive Licensed (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    ∀ {Γ i d}, (DemandTest R Γ → Prop) → PositiveExpr R Γ i d → Prop where
  | term {Γ i d} {assumed : DemandTest R Γ → Prop} (term : DemandTerm R Γ i d) :
      DemandTerm.Licensed templates assumed term → Licensed templates assumed (.term term)
  | restrict {Γ i d e} {assumed : DemandTest R Γ → Prop} (sub : CubeSub d e) {child : PositiveExpr R Γ i d} :
      Licensed templates assumed child → Licensed templates assumed (.restrict sub child)
  | project {Γ i k d} {assumed : DemandTest R Γ → Prop} (arrow : J.Hom i k) {child : PositiveExpr R Γ i d} :
      Licensed templates assumed child → Licensed templates assumed (.project arrow child)
  | call {Γ : DemandScope.{m,m,m} J} {assumed : DemandTest R Γ → Prop} (op : R.Operation) (arguments : ∀ slot : R.Slot op,
      PositiveExpr R Γ (R.inputSort op slot) (R.inputCube op slot)) :
      (∀ slot, Licensed templates assumed (arguments slot)) →
      (∀ check, assumed ((templates.test op check).substitutePositive (fun slot => (arguments slot).compile))) →
      Licensed templates assumed (.call op arguments)
  | letValue {Γ i d k e} {assumed : DemandTest R Γ → Prop} {bound : PositiveExpr R Γ i d}
      {body : PositiveExpr R (Γ.bindValue i d) k e} :
      Licensed templates assumed bound →
      Licensed templates (fun test => assumed (test.substitutePositive (DemandSubstitution.bindValue bound.compile))) body →
      Licensed templates assumed (.letValue bound body)

theorem Licensed.evaluate {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumed : DemandTest R Γ → Prop} (full : LedgerIteration.FullTarget records templates)
    {i d} {expr : PositiveExpr R Γ i d} (typed : Licensed templates assumed expr)
    (env : Γ.Env Y) (premises : ∀ test, assumed test → test.Holds records env) :
    ∃ value, Eval records env expr value := by
  induction typed with
  | term term typed =>
    obtain ⟨value, evaluated⟩ := typed.evaluate full env premises
    exact ⟨value, .term evaluated⟩
  | restrict sub _ ih =>
    obtain ⟨value, evaluated⟩ := ih env premises
    exact ⟨_, .restrict sub evaluated⟩
  | project arrow _ ih =>
    obtain ⟨value, evaluated⟩ := ih env premises
    exact ⟨_, .project arrow evaluated⟩
  | call op arguments _ demanded ih =>
    let input : (R.scopeOf op).Env Y := fun slot => Classical.choose (ih slot env premises)
    have evaluated : ∀ slot, Eval records env (arguments slot) (input slot) :=
      fun slot => Classical.choose_spec (ih slot env premises)
    obtain ⟨row, actual⟩ := full.eligible (op := op) input fun check =>
      (DemandTest.holds_substitutePositive_iff (fun slot => (arguments slot).compile)
        (fun slot => (evaluated slot).compile) full.functional (templates.test op check)).mp
        (premises _ (demanded check))
    exact ⟨records.output row, .call arguments row fun slot => (actual slot).symm ▸ evaluated slot⟩
  | letValue _ _ fromBound fromBody =>
    obtain ⟨value, boundEval⟩ := fromBound env premises
    obtain ⟨result, bodyEval⟩ := fromBody (env.bindValue value) (fun test assumed =>
      (DemandTest.holds_substitutePositive_iff _ (DemandSubstitution.bindValue_eval boundEval.compile)
        full.functional test).mp (premises _ assumed))
    exact ⟨result, .letValue boundEval bodyEval⟩

/-- The compiled expression returns exactly the strict lexical result.
Licensing prevents lowering from silently dropping an undefined bound expression. -/
theorem Licensed.compile_iff {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {assumed : DemandTest R Γ → Prop} (full : LedgerIteration.FullTarget records templates)
    {i d} {expr : PositiveExpr R Γ i d} (typed : Licensed templates assumed expr)
    (env : Γ.Env Y) (premises : ∀ test, assumed test → test.Holds records env)
    (value : (Y.carrier i).At d) :
    DemandTerm.Eval records env expr.compile value ↔ Eval records env expr value := by
  refine ⟨?_, Eval.compile⟩
  intro compiled
  obtain ⟨actual, evaluation⟩ := typed.evaluate full env premises
  exact (LedgerIteration.TargetEvaluation.unique records env full.functional expr.compile
    evaluation.compile compiled) ▸ evaluation


/-- Every strict let contributes the demand that its bound be defined.
Application retains every argument's demands, even for infinite profiles. -/
def Checks : ∀ {Γ i d}, PositiveExpr R Γ i d → Type m
  | _, _, _, .term _ => PEmpty
  | _, _, _, .restrict _ child => child.Checks
  | _, _, _, .project _ child => child.Checks
  | _, _, _, .call op arguments => (slot : R.Slot op) × (arguments slot).Checks
  | _, _, _, .letValue bound body => Sum PUnit (Sum bound.Checks body.Checks)

def check : ∀ {Γ i d} (expr : PositiveExpr R Γ i d), expr.Checks → DemandTest R Γ
  | _, _, _, .term _, site => PEmpty.elim site
  | _, _, _, .restrict _ child, site => child.check site
  | _, _, _, .project _ child, site => child.check site
  | _, _, _, .call _ arguments, site => (arguments site.1).check site.2
  | _, _, _, .letValue bound body, site =>
    match (show Sum PUnit (Sum bound.Checks body.Checks) from site) with
    | .inl _ => .defined bound.compile
    | .inr (.inl boundSite) => bound.check boundSite
    | .inr (.inr bodySite) =>
      (body.check bodySite).substitutePositive (DemandSubstitution.bindValue bound.compile)

theorem Eval.holds_checks {i d} {expr : PositiveExpr R Γ i d} {value : (Y.carrier i).At d}
    (evaluated : Eval records env expr value)
    (functional : LedgerIteration.TargetEvaluation.Functional records) :
    ∀ site, (expr.check site).Holds records env := by
  induction evaluated with
  | term evaluation =>
    intro site
    cases site
  | restrict sub _ ih => exact ih
  | project arrow _ ih => exact ih
  | call arguments row _ ih => exact fun site => ih site.1 site.2
  | @letValue _ _ _ _ _ _ bound body _ _ fromBound _ boundChecks bodyChecks =>
    intro site
    rcases site with _ | (_ | bodySite)
    · exact ⟨_, fromBound.compile⟩
    · exact boundChecks _
    · exact (DemandTest.holds_substitutePositive_iff _
        (DemandSubstitution.bindValue_eval fromBound.compile) functional (body.check bodySite)).mpr
        (bodyChecks bodySite)

theorem eval_of_checks (functional : LedgerIteration.TargetEvaluation.Functional records)
    {i d} (expr : PositiveExpr R Γ i d) :
    ∀ (current : Γ.Env Y) (result : (Y.carrier i).At d),
      DemandTerm.Eval records current expr.compile result →
      (∀ site, (expr.check site).Holds records current) →
      Eval records current expr result := by
  induction expr with
  | term atom =>
    exact fun _ _ evaluation _ => .term evaluation
  | restrict sub child ih =>
    intro current result evaluation checks
    obtain ⟨entry, fromEntry, same⟩ := LedgerIteration.TargetEvaluation.inspect records current evaluation
    exact same ▸ Eval.restrict sub (ih current entry fromEntry checks)
  | project arrow child ih =>
    intro current result evaluation checks
    obtain ⟨entry, fromEntry, same⟩ := LedgerIteration.TargetEvaluation.inspect records current evaluation
    exact same ▸ Eval.project arrow (ih current entry fromEntry checks)
  | call op arguments ih =>
    intro current result evaluation checks
    obtain ⟨row, fromArgs, same⟩ := LedgerIteration.TargetEvaluation.inspect records current evaluation
    exact same ▸ Eval.call arguments row (fun slot =>
      ih slot current (records.input row slot) (fromArgs slot) (fun site => checks ⟨slot, site⟩))
  | letValue bound body fromBound fromBody =>
    intro current result evaluation checks
    obtain ⟨boundValue, boundEvaluation⟩ := checks (.inl PUnit.unit)
    have entries := DemandSubstitution.bindValue_eval boundEvaluation
    have bodyEvaluation := (DemandTerm.eval_substitutePositive_iff entries functional body.compile result).mp evaluation
    exact .letValue
      (fromBound current boundValue boundEvaluation (fun site => checks (.inr (.inl site))))
      (fromBody (current.bindValue boundValue) result bodyEvaluation fun site =>
        (DemandTest.holds_substitutePositive_iff _ entries functional (body.check site)).mp
          (checks (.inr (.inr site))))
/-- Arbitrary strict expressions compile into a term and a family of tests.
Including the tests preserves evaluation even when the body erases a let. -/
theorem eval_iff_checks (functional : LedgerIteration.TargetEvaluation.Functional records)
    {i d} (expr : PositiveExpr R Γ i d) (value : (Y.carrier i).At d) :
    Eval records env expr value ↔
    DemandTerm.Eval records env expr.compile value ∧ ∀ site, (expr.check site).Holds records env :=
  ⟨fun evaluation => ⟨evaluation.compile, evaluation.holds_checks functional⟩,
    fun compiled => eval_of_checks functional expr env value compiled.1 compiled.2⟩

end PositiveExpr


/-- Surface tests may compare or demand expressions containing lexical lets. -/
inductive PositiveTest (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (Γ : DemandScope.{m,m,m} J) where
  | defined {i d} : PositiveExpr R Γ i d → PositiveTest R Γ
  | equal {i d} : PositiveExpr R Γ i d → PositiveExpr R Γ i d → PositiveTest R Γ

namespace PositiveTest

variable {Γ : DemandScope.{m,m,m} J}

def Checks : PositiveTest R Γ → Type m
  | .defined expr => Sum PUnit expr.Checks
  | .equal first next => Sum PUnit (Sum first.Checks next.Checks)

def check : (test : PositiveTest R Γ) → test.Checks → DemandTest R Γ
  | .defined expr, site =>
    match (show Sum PUnit expr.Checks from site) with
    | .inl _ => .defined expr.compile
    | .inr sub => expr.check sub
  | .equal first next, site =>
    match (show Sum PUnit (Sum first.Checks next.Checks) from site) with
    | .inl _ => .equal first.compile next.compile
    | .inr (.inl sub) => first.check sub
    | .inr (.inr sub) => next.check sub

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) (env : Γ.Env Y)

def Holds : PositiveTest R Γ → Prop
  | .defined expr => ∃ value, expr.Eval records env value
  | .equal first next => ∃ value, first.Eval records env value ∧ next.Eval records env value

/-- Flattened demand tests encode precisely the strict meaning of a
surface premise on a functional interpretation. -/
theorem holds_iff_checks (functional : LedgerIteration.TargetEvaluation.Functional records)
    (test : PositiveTest R Γ) :
    test.Holds records env ↔ ∀ site, (test.check site).Holds records env := by
  cases test with
  | defined expr =>
    constructor
    · rintro ⟨value, evaluated⟩ site
      rcases site with _ | sub
      · exact ⟨value, evaluated.compile⟩
      · exact evaluated.holds_checks functional sub
    · intro written
      obtain ⟨value, evaluated⟩ := written (.inl PUnit.unit)
      exact ⟨value, expr.eval_of_checks functional env value evaluated (fun site => written (.inr site))⟩
  | equal first next =>
    constructor
    · rintro ⟨value, evaluatedFirst, evaluatedNext⟩ site
      rcases site with _ | (sub | sub)
      · exact ⟨value, evaluatedFirst.compile, evaluatedNext.compile⟩
      · exact evaluatedFirst.holds_checks functional sub
      · exact evaluatedNext.holds_checks functional sub
    · intro written
      obtain ⟨value, evaluatedFirst, evaluatedNext⟩ := written (.inl PUnit.unit)
      exact ⟨value,
        first.eval_of_checks functional env value evaluatedFirst (fun site => written (.inr (.inl site))),
        next.eval_of_checks functional env value evaluatedNext (fun site => written (.inr (.inr site)))⟩

end PositiveTest

namespace ConstructorCharts

structure PositiveDeclaration (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (i : J.Obj) (d : Nat) where
  scope : DemandScope.{m,m,m} J
  Premise : Type m
  test : Premise → PositiveTest R scope
  left : PositiveExpr R scope i d
  right : PositiveExpr R scope i d

def PositiveDeclaration.compile {i d} (decl : PositiveDeclaration R i d) : Declaration R i d where
  scope := decl.scope
  Premise := (part : decl.Premise) × (decl.test part).Checks
  test part := (decl.test part.1).check part.2
  left := decl.left.compile
  right := decl.right.compile

structure PositiveTheory (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Rule : J.Obj → Nat → Type m
  declare : ∀ {i d}, Rule i d → PositiveDeclaration R i d

def PositiveTheory.compile (theory : PositiveTheory R) : Theory R where
  Rule := theory.Rule
  declare rule := (theory.declare rule).compile

def PositiveTheory.Licensed (theory : PositiveTheory R)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) : Prop :=
  ∀ {i d} (rule : theory.Rule i d),
    let decl := theory.declare rule
    let assumed := fun test => ∃ part, decl.compile.test part = test
    decl.left.Licensed templates assumed ∧ decl.right.Licensed templates assumed

def PositiveTheory.Models (theory : PositiveTheory R) {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d) (env : (theory.declare rule).scope.Env Y),
    (∀ part, ((theory.declare rule).test part).Holds records env) →
    (PositiveTest.equal (theory.declare rule).left (theory.declare rule).right).Holds records env

namespace PositiveTheory

variable (theory : PositiveTheory R) {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}


theorem compiled_definedSides (licensed : theory.Licensed templates)
    (full : LedgerIteration.FullTarget records templates) : theory.compile.DefinedSides records := by
  intro i d rule env premises
  obtain ⟨left, right⟩ := licensed rule
  have holds : ∀ test, (∃ part, (theory.declare rule).compile.test part = test) →
      test.Holds records env := by
    rintro _ ⟨part, rfl⟩
    exact premises part
  obtain ⟨first, fromFirst⟩ := left.evaluate full env holds
  obtain ⟨next, fromNext⟩ := right.evaluate full env holds
  exact ⟨⟨first, fromFirst.compile⟩, ⟨next, fromNext.compile⟩⟩

/-- Compilation preserves the written premises and strict conclusions
of a licensed theory over every full target. -/
theorem models_iff (licensed : theory.Licensed templates)
    (full : LedgerIteration.FullTarget records templates) : theory.compile.Models records ↔ theory.Models records := by
  constructor
  · intro model i d rule env premises
    have compiledPremises : ∀ part, ((theory.compile.declare rule).test part).Holds records env :=
      fun part => (PositiveTest.holds_iff_checks records env full.functional
        ((theory.declare rule).test part.1)).mp (premises part.1) part.2
    obtain ⟨value, evaluatedFirst, evaluatedNext⟩ := model rule env compiledPremises
    have holds : ∀ test, (∃ part, (theory.declare rule).compile.test part = test) →
        test.Holds records env := by
      rintro _ ⟨part, rfl⟩
      exact compiledPremises part
    obtain ⟨left, right⟩ := licensed rule
    exact ⟨value, (left.compile_iff full env holds value).mp evaluatedFirst,
      (right.compile_iff full env holds value).mp evaluatedNext⟩
  · intro model i d rule env premises
    have strictPremises : ∀ part, ((theory.declare rule).test part).Holds records env := fun part =>
      (PositiveTest.holds_iff_checks records env full.functional ((theory.declare rule).test part)).mpr
        (fun site => premises ⟨part, site⟩)
    obtain ⟨value, evaluatedFirst, evaluatedNext⟩ := model rule env strictPremises
    exact ⟨value, evaluatedFirst.compile, evaluatedNext.compile⟩

/-- The actual scheduled canonical record interpretation is a model of
the original strict lexical equations, without a side-definedness premise. -/
theorem canonical_models (seed : LedgerIteration.State R) (checked : theory.Licensed seed.live.templates) :
    theory.Models (theory.compile.canonicalRecords seed) :=
  (theory.models_iff checked (theory.compile.canonical_full seed)).mp
    (theory.compile.canonical_source_models seed
      (theory.compiled_definedSides checked (theory.compile.canonical_full seed)))

theorem canonical_relative_property (seed : LedgerIteration.State R)
    (checked : theory.Licensed seed.live.templates) (full : LedgerIteration.FullTarget records seed.live.templates)
    (seedMap : LedgerIteration.SoundStage seed records) (model : theory.Models records) :
    theory.compile.RelativeProperty seed records full seedMap :=
  theory.compile.canonical_relative_property seed records full seedMap ((theory.models_iff checked full).mpr model)

end PositiveTheory

end ConstructorCharts

end NatCubical.Glue.Sections.PrincipalMatching
