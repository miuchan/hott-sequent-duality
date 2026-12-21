import CubicalPrincipalMatchingDependentCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace InputTelescope

variable {base Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J}

def initialEnvironment : ∀ {Γ}, InputTelescope R base Γ → Γ.Env Y → base.Env Y
  | _, .base, env => env
  | _, .extend previous _, env => previous.initialEnvironment env.previousValue

def liftParameterTest : ∀ {Γ}, InputTelescope R base Γ → DemandTest R base → DemandTest R Γ
  | _, .base, test => test
  | _, .extend previous _, test =>
    (previous.liftParameterTest test).substitutePositive DemandSubstitution.previousValue

theorem liftParameterTest_holds_iff
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    (telescope : InputTelescope R base Γ) (test : DemandTest R base) :
    ∀ env, (telescope.liftParameterTest test).Holds records env ↔
      test.Holds records (telescope.initialEnvironment env) := by
  induction telescope with
  | base => intro env; rfl
  | extend previous incidence ih =>
    intro env
    exact (DemandTest.holds_substitutePositive_iff _
      (DemandSubstitution.previousValue_eval (records := records) env) functional
      (previous.liftParameterTest test)).trans (ih env.previousValue)

end InputTelescope

namespace PositiveTest

variable {Γ : DemandScope.{m,m,m} J}

def ofDemand : DemandTest R Γ → PositiveTest R Γ
  | .defined term => .defined (.term term)
  | .equal left right => .equal (.term left) (.term right)

theorem ofDemand_holds_iff {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) (env : Γ.Env Y)
    (test : DemandTest R Γ) :
    (ofDemand test).Holds records env ↔ test.Holds records env := by
  have atom {i d} (term : DemandTerm R Γ i d) (value : (Y.carrier i).At d) :
      (PositiveExpr.term term).Eval records env value ↔ DemandTerm.Eval records env term value :=
    ⟨PositiveExpr.Eval.compile, PositiveExpr.Eval.term⟩
  cases test with
  | defined term => exact exists_congr (atom term)
  | equal left right => exact exists_congr fun value => and_congr (atom left value) (atom right value)

end PositiveTest

/-- An earlier computed index controls which input telescope is available.
The case profiles may have different lengths, sorts, and cube dimensions. -/
structure IndexedInputCases (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  parameters : DemandScope.{m,m,m} J
  indexSort : J.Obj
  indexCube : Nat
  selector : PositiveExpr R parameters indexSort indexCube
  Case : Type m
  label : Case → PositiveExpr R parameters indexSort indexCube
  scope : Case → DemandScope.{m,m,m} J
  inputs : ∀ branch, InputTelescope R parameters (scope branch)

namespace IndexedInputCases

variable (family : IndexedInputCases R)

def selectedBy (branch : family.Case) : PositiveTest R family.parameters :=
  .equal family.selector (family.label branch)

def BranchGuard (branch : family.Case) :=
  (family.selectedBy branch).Checks

def branchGuard (branch : family.Case) (site : family.BranchGuard branch) :
    PositiveTest R (family.scope branch) :=
  .ofDemand ((family.inputs branch).liftParameterTest ((family.selectedBy branch).check site))

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def Active (branch : family.Case) (env : (family.scope branch).Env Y) : Prop :=
  (family.selectedBy branch).Holds records ((family.inputs branch).initialEnvironment env)

/-- The activated branch has its own input types and is certified by the
actual selected earlier value. No matching-value witness is supplied externally. -/
def AcceptedInput (branch : family.Case) :=
  { env : (family.inputs branch).CheckedEnv records // family.Active records branch env.val }

theorem branchGuards_iff (functional : LedgerIteration.TargetEvaluation.Functional records)
    (branch : family.Case) (env : (family.scope branch).Env Y) :
    (∀ site, (family.branchGuard branch site).Holds records env) ↔ family.Active records branch env := by
  rw [Active, PositiveTest.holds_iff_checks records _ functional]
  exact forall_congr' fun site =>
    (PositiveTest.ofDemand_holds_iff records env _).trans
      ((family.inputs branch).liftParameterTest_holds_iff records functional _ env)

/-- At the actual result of the selector, activation is exactly
evaluation of the case label to that result. -/
theorem active_iff_label (functional : LedgerIteration.TargetEvaluation.Functional records)
    (branch : family.Case) (env : (family.scope branch).Env Y)
    {value : (Y.carrier family.indexSort).At family.indexCube}
    (selected : family.selector.Eval records ((family.inputs branch).initialEnvironment env) value) :
    family.Active records branch env ↔
    (family.label branch).Eval records ((family.inputs branch).initialEnvironment env) value := by
  refine ⟨?_, fun label => ⟨value, selected, label⟩⟩
  rintro ⟨actual, fromSelector, fromLabel⟩
  have same := LedgerIteration.TargetEvaluation.unique records _ functional family.selector.compile
    fromSelector.compile selected.compile
  exact same ▸ fromLabel

/-- Active profiles over a common initial environment have a shared
actual index, even when their later scopes and arities differ. -/
theorem active_indices_agree (functional : LedgerIteration.TargetEvaluation.Functional records)
    {parameters : family.parameters.Env Y} {first next : family.Case}
    (fromFirst : (family.selectedBy first).Holds records parameters)
    (fromNext : (family.selectedBy next).Holds records parameters) :
    ∃ value, family.selector.Eval records parameters value ∧
      (family.label first).Eval records parameters value ∧
      (family.label next).Eval records parameters value := by
  obtain ⟨firstValue, firstSelector, firstLabel⟩ := fromFirst
  obtain ⟨nextValue, nextSelector, nextLabel⟩ := fromNext
  have same := LedgerIteration.TargetEvaluation.unique records parameters functional family.selector.compile
    nextSelector.compile firstSelector.compile
  exact ⟨firstValue, firstSelector, firstLabel, same ▸ nextLabel⟩

end IndexedInputCases

namespace ConstructorCharts

/-- A declaration specific to one selected profile. Its conclusions may
refer to that branch's own later arguments. -/
structure IndexedDeclaration (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (i : J.Obj) (d : Nat) where
  family : IndexedInputCases R
  branch : family.Case
  Premise : Type m
  test : Premise → PositiveTest R (family.scope branch)
  left : PositiveExpr R (family.scope branch) i d
  right : PositiveExpr R (family.scope branch) i d

def IndexedDeclaration.compile {i d} (decl : IndexedDeclaration R i d) : DependentDeclaration R i d where
  parameters := decl.family.parameters
  scope := decl.family.scope decl.branch
  inputs := decl.family.inputs decl.branch
  Premise := Sum (decl.family.BranchGuard decl.branch) decl.Premise
  test
    | .inl site => decl.family.branchGuard decl.branch site
    | .inr part => decl.test part
  left := decl.left
  right := decl.right

structure IndexedTheory (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Rule : J.Obj → Nat → Type m
  declare : ∀ {i d}, Rule i d → IndexedDeclaration R i d

namespace IndexedTheory

variable (theory : IndexedTheory R)

def compile : DependentTheory R where
  Rule := theory.Rule
  declare rule := (theory.declare rule).compile

def Models {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d),
    let decl := theory.declare rule
    ∀ env : decl.family.AcceptedInput records decl.branch,
      (∀ part, (decl.test part).Holds records env.val.val) →
      (PositiveTest.equal decl.left decl.right).Holds records env.val.val

theorem models_iff {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records) :
    theory.compile.Models records ↔ theory.Models records := by
  constructor
  · intro model i d rule declaration env written
    apply model rule env.val
    rintro (site | part)
    · exact ((theory.declare rule).family.branchGuards_iff records functional _ _).mpr env.property site
    · exact written part
  · intro model i d rule env premises
    have active := ((theory.declare rule).family.branchGuards_iff records functional _ env.val).mp
      (fun site => premises (Sum.inl site))
    exact model rule ⟨env, active⟩ (fun part => premises (Sum.inr part))

theorem canonical_models (seed : LedgerIteration.State R)
    (licensed : theory.compile.Licensed seed.live.templates) :
    theory.Models (theory.compile.compile.canonicalRecords seed) :=
  (theory.models_iff _ (theory.compile.compile.canonical_full seed).functional).mp
    (theory.compile.canonical_models seed licensed)

theorem canonical_relative_property {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) (seed : LedgerIteration.State R)
    (licensed : theory.compile.Licensed seed.live.templates)
    (full : LedgerIteration.FullTarget records seed.live.templates)
    (initial : LedgerIteration.SoundStage seed records) (model : theory.Models records) :
    theory.compile.compile.RelativeProperty seed records full initial :=
  theory.compile.canonical_relative_property seed licensed full initial
    ((theory.models_iff records full.functional).mpr model)

end IndexedTheory

end ConstructorCharts

end NatCubical.Glue.Sections.PrincipalMatching
