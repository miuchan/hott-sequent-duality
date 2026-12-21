import CubicalPrincipalMatchingLexicalCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace DemandScope.Env

def previousValue {Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J} {i d}
    (env : (Γ.bindValue i d).Env Y) : Γ.Env Y :=
  fun name => env (Sum.inr name)

theorem bindValue_previousValue {Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J} {i d}
    (env : (Γ.bindValue i d).Env Y) :
    env.previousValue.bindValue (env (Sum.inl PUnit.unit)) = env := by
  funext name
  rcases name with ⟨⟨⟩⟩ | name <;> rfl

end DemandScope.Env

namespace DemandSubstitution

def previousValue {Γ : DemandScope.{m,m,m} J} {i d} :
    DemandSubstitution R Γ (Γ.bindValue i d) :=
  fun name => DemandTerm.var (scope := Γ.bindValue i d) (Sum.inr name)

theorem previousValue_eval {Γ : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y} {i d}
    (env : (Γ.bindValue i d).Env Y) :
    ∀ name, DemandTerm.Eval records env (previousValue (R := R) name) (env.previousValue name) :=
  fun name => DemandTerm.Eval.var (scope := Γ.bindValue i d) (Sum.inr name)

end DemandSubstitution

/-- The new slot lies over a computed earlier index. Its ambient total
sort is fixed, and its actual fibre varies with the earlier inputs. -/
structure InputIncidence (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (Γ : DemandScope.{m,m,m} J) (sort : J.Obj) (cube : Nat) where
  indexSort : J.Obj
  indexCube : Nat
  restrictToIndex : CubeSub cube indexCube
  projectToIndex : J.Hom sort indexSort
  index : PositiveExpr R Γ indexSort indexCube

namespace InputIncidence

variable {Γ : DemandScope.{m,m,m} J} {sort cube} (incidence : InputIncidence R Γ sort cube)

def readIndex {Y : Diagram.{m,m,m} J} (value : (Y.carrier sort).At cube) :
    (Y.carrier incidence.indexSort).At incidence.indexCube :=
  (Y.arrow incidence.projectToIndex).apply ((Y.carrier sort).restrict value incidence.restrictToIndex)

def projectionTerm : DemandTerm R (Γ.bindValue sort cube) incidence.indexSort incidence.indexCube :=
  .project incidence.projectToIndex (.restrict incidence.restrictToIndex
    (DemandTerm.var (scope := Γ.bindValue sort cube) (Sum.inl PUnit.unit)))

theorem projectionTerm_eval {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (env : (Γ.bindValue sort cube).Env Y) :
    DemandTerm.Eval records env incidence.projectionTerm (incidence.readIndex (env (Sum.inl PUnit.unit))) :=
  .project _ (.restrict _ (DemandTerm.Eval.var (scope := Γ.bindValue sort cube) (Sum.inl PUnit.unit)))

/-- Fibre membership is evaluated on the actual preceding assignment. -/
def Fibre {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (previous : Γ.Env Y) :=
  { value : (Y.carrier sort).At cube // incidence.index.Eval records previous (incidence.readIndex value) }

def Checks := Sum PUnit incidence.index.Checks

def check : incidence.Checks → DemandTest R (Γ.bindValue sort cube)
  | .inl _ => .equal incidence.projectionTerm
      (incidence.index.compile.substitutePositive DemandSubstitution.previousValue)
  | .inr site => (incidence.index.check site).substitutePositive DemandSubstitution.previousValue

/-- Positive tests express exactly the requested incidence, including
strict evaluation of every lexical binding in the earlier index. -/
theorem holds_iff_fibre {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    (env : (Γ.bindValue sort cube).Env Y) :
    (∀ site, (incidence.check site).Holds records env) ↔
    incidence.index.Eval records env.previousValue (incidence.readIndex (env (Sum.inl PUnit.unit))) := by
  have entries := DemandSubstitution.previousValue_eval (records := records) env
  have projection := incidence.projectionTerm_eval records env
  constructor
  · intro checked
    obtain ⟨value, projected, index⟩ := checked (Sum.inl PUnit.unit)
    have found := LedgerIteration.TargetEvaluation.unique records env functional
      incidence.projectionTerm projected projection
    have indexEval := (DemandTerm.eval_substitutePositive_iff entries functional incidence.index.compile value).mp index
    refine incidence.index.eval_of_checks functional env.previousValue _ (found ▸ indexEval) fun site => ?_
    exact (DemandTest.holds_substitutePositive_iff _ entries functional (incidence.index.check site)).mp
      (checked (Sum.inr site))
  · intro evaluated site
    rcases site with _ | site
    · exact ⟨_, projection, evaluated.compile.substitutePositive entries⟩
    · exact (DemandTest.holds_substitutePositive_iff _ entries functional (incidence.index.check site)).mpr
        (evaluated.holds_checks functional site)

end InputIncidence

/-- A scoped list of dependent inputs over an arbitrary parameter scope.
Only previous slots may occur in the index of an added slot. -/
inductive InputTelescope (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (base : DemandScope.{m,m,m} J) : DemandScope.{m,m,m} J → Type (m + 1) where
  | base : InputTelescope R base base
  | extend {Γ sort cube} : InputTelescope R base Γ → InputIncidence R Γ sort cube →
      InputTelescope R base (Γ.bindValue sort cube)

namespace InputTelescope

variable {base Γ : DemandScope.{m,m,m} J} (telescope : InputTelescope R base Γ)

def Checks : ∀ {Γ}, InputTelescope R base Γ → Type m
  | _, .base => PEmpty
  | _, .extend earlier incidence => Sum earlier.Checks incidence.Checks

def check : ∀ {Γ} (telescope : InputTelescope R base Γ), telescope.Checks → DemandTest R Γ
  | _, .base, site => PEmpty.elim site
  | _, .extend earlier incidence, site =>
    match (show Sum earlier.Checks incidence.Checks from site) with
    | .inl previous => (earlier.check previous).substitutePositive DemandSubstitution.previousValue
    | .inr fresh => incidence.check fresh

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def Valid : ∀ {Γ}, InputTelescope R base Γ → Γ.Env Y → Prop
  | _, .base, _ => True
  | _, .extend previous incidence, env =>
    Valid previous env.previousValue ∧
      incidence.index.Eval records env.previousValue (incidence.readIndex (env (Sum.inl PUnit.unit)))

abbrev CheckedEnv := { env : Γ.Env Y // telescope.Valid records env }

/-- Extending a checked environment is a dependent sum over its actual
preceding assignment, with the new member in the selected fibre. -/
def extendEnvironment {sort cube} (incidence : InputIncidence R Γ sort cube) :
    ((previous : telescope.CheckedEnv records) × incidence.Fibre records previous.val) →
    (telescope.extend incidence).CheckedEnv records :=
  fun ⟨previous, value⟩ => ⟨previous.val.bindValue value.val, previous.property, value.property⟩

def splitEnvironment {sort cube} (incidence : InputIncidence R Γ sort cube) :
    (telescope.extend incidence).CheckedEnv records →
    (previous : telescope.CheckedEnv records) × incidence.Fibre records previous.val :=
  fun env => ⟨⟨env.val.previousValue, env.property.1⟩, ⟨env.val (Sum.inl PUnit.unit), env.property.2⟩⟩

theorem extend_split {sort cube} (incidence : InputIncidence R Γ sort cube)
    (env : (telescope.extend incidence).CheckedEnv records) :
    telescope.extendEnvironment records incidence (telescope.splitEnvironment records incidence env) = env :=
  Subtype.ext (DemandScope.Env.bindValue_previousValue env.val)

theorem split_extend {sort cube} (incidence : InputIncidence R Γ sort cube)
    (env : (previous : telescope.CheckedEnv records) × incidence.Fibre records previous.val) :
    telescope.splitEnvironment records incidence (telescope.extendEnvironment records incidence env) = env := by
  rcases env with ⟨⟨env, valid⟩, ⟨value, indexed⟩⟩
  rfl

theorem valid_iff_checks (functional : LedgerIteration.TargetEvaluation.Functional records) :
    ∀ env, telescope.Valid records env ↔ ∀ site, (telescope.check site).Holds records env := by
  induction telescope with
  | base =>
    intro env
    exact ⟨fun _ site => PEmpty.elim site, fun _ => True.intro⟩
  | extend previous incidence ih =>
    intro env
    have entries := DemandSubstitution.previousValue_eval (records := records) env
    have fresh := incidence.holds_iff_fibre records functional env
    constructor
    · rintro ⟨preceding, current⟩ site
      rcases site with site | site
      · exact (DemandTest.holds_substitutePositive_iff _ entries functional (previous.check site)).mpr
          ((ih env.previousValue).mp preceding site)
      · exact fresh.mpr current site
    · intro tests
      exact ⟨(ih env.previousValue).mpr fun site =>
        (DemandTest.holds_substitutePositive_iff _ entries functional (previous.check site)).mp
          (tests (Sum.inl site)), fresh.mp fun site => tests (Sum.inr site)⟩

end InputTelescope


namespace ConstructorCharts

/-- Each equation chooses its own parameter scope and dependent input
profile. The written premises are interpreted in the resulting fibre context. -/
structure DependentDeclaration (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (sort : J.Obj) (cube : Nat) where
  parameters : DemandScope.{m,m,m} J
  scope : DemandScope.{m,m,m} J
  inputs : InputTelescope R parameters scope
  Premise : Type m
  test : Premise → PositiveTest R scope
  left : PositiveExpr R scope sort cube
  right : PositiveExpr R scope sort cube

namespace DependentDeclaration

variable {sort cube} (decl : DependentDeclaration R sort cube)

def compile : Declaration R sort cube where
  scope := decl.scope
  Premise := Sum decl.inputs.Checks ((part : decl.Premise) × (decl.test part).Checks)
  test
    | .inl site => decl.inputs.check site
    | .inr ⟨part, site⟩ => (decl.test part).check site
  left := decl.left.compile
  right := decl.right.compile

theorem premises_iff {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records) (env : decl.scope.Env Y) :
    (∀ part, (decl.compile.test part).Holds records env) ↔
    decl.inputs.Valid records env ∧ ∀ part, (decl.test part).Holds records env := by
  constructor
  · intro checks
    exact ⟨(decl.inputs.valid_iff_checks records functional env).mpr (fun site => checks (Sum.inl site)),
      fun part => (PositiveTest.holds_iff_checks records env functional (decl.test part)).mpr
        fun site => checks (Sum.inr ⟨part, site⟩)⟩
  · rintro ⟨valid, written⟩ (site | ⟨part, site⟩)
    · exact (decl.inputs.valid_iff_checks records functional env).mp valid site
    · exact (PositiveTest.holds_iff_checks records env functional (decl.test part)).mp (written part) site

end DependentDeclaration

structure DependentTheory (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Rule : J.Obj → Nat → Type m
  declare : ∀ {i d}, Rule i d → DependentDeclaration R i d

namespace DependentTheory

variable (theory : DependentTheory R)

def compile : Theory R where
  Rule := theory.Rule
  declare rule := (theory.declare rule).compile

def Licensed (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) : Prop :=
  ∀ {i d} (rule : theory.Rule i d),
    let decl := theory.declare rule
    let assumed := fun test => ∃ part, decl.compile.test part = test
    decl.left.Licensed templates assumed ∧ decl.right.Licensed templates assumed

def Models {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d) (env : (theory.declare rule).inputs.CheckedEnv records),
    (∀ part, ((theory.declare rule).test part).Holds records env.val) →
    (PositiveTest.equal (theory.declare rule).left (theory.declare rule).right).Holds records env.val

variable {Y : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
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

/-- Compiling a dependent equation preserves its model semantics.
In the source the quantifier runs over iterated fibres of actual values. -/
theorem models_iff (licensed : theory.Licensed templates)
    (full : LedgerIteration.FullTarget records templates) :
    theory.compile.Models records ↔ theory.Models records := by
  constructor
  · intro model i d rule env written
    let decl := theory.declare rule
    have checked := (decl.premises_iff records full.functional env.val).mpr ⟨env.property, written⟩
    obtain ⟨value, fromLeft, fromRight⟩ := model rule env.val checked
    have holds : ∀ test, (∃ part, decl.compile.test part = test) → test.Holds records env.val := by
      rintro _ ⟨part, rfl⟩
      exact checked part
    obtain ⟨left, right⟩ := licensed rule
    exact ⟨value, (left.compile_iff full env.val holds value).mp fromLeft,
      (right.compile_iff full env.val holds value).mp fromRight⟩
  · intro model i d rule env checked
    obtain ⟨valid, premises⟩ := ((theory.declare rule).premises_iff records full.functional env).mp checked
    obtain ⟨value, fromLeft, fromRight⟩ := model rule ⟨env, valid⟩ premises
    exact ⟨value, fromLeft.compile, fromRight.compile⟩

theorem canonical_models (seed : LedgerIteration.State R) (licensed : theory.Licensed seed.live.templates) :
    theory.Models (theory.compile.canonicalRecords seed) :=
  (theory.models_iff licensed (theory.compile.canonical_full seed)).mp
    (theory.compile.canonical_source_models seed
      (theory.compiled_definedSides licensed (theory.compile.canonical_full seed)))

theorem canonical_relative_property (seed : LedgerIteration.State R)
    (licensed : theory.Licensed seed.live.templates) (full : LedgerIteration.FullTarget records seed.live.templates)
    (seedMap : LedgerIteration.SoundStage seed records) (model : theory.Models records) :
    theory.compile.RelativeProperty seed records full seedMap :=
  theory.compile.canonical_relative_property seed records full seedMap
    ((theory.models_iff licensed full).mpr model)

end DependentTheory

end ConstructorCharts

end NatCubical.Glue.Sections.PrincipalMatching
