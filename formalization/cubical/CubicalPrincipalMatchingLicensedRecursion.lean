import CubicalPrincipalMatchingIndexedBoundaries

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace LedgerIteration.FullTarget

variable {Y : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}

/-- The domain tests describe exactly the attainable argument tables. -/
theorem admits_inputs_iff (full : FullTarget records templates) (op : R.Operation)
    (inputs : (R.scopeOf op).Env Y) :
    (∃ row : records.Row op, ∀ slot, records.input row slot = inputs slot) ↔
      ∀ check, (templates.test op check).Holds records inputs := by
  constructor
  · rintro ⟨row, agrees⟩ check
    exact (funext agrees) ▸ full.reverse row check
  · exact full.eligible inputs

end LedgerIteration.FullTarget

namespace ConstructorTree

variable {Γ : DemandScope.{m,m,m} J} {i d}

def MarkFacts (assumed : DemandTest R Γ → Prop) (tree : ConstructorTree R Γ i d)
    (mark : tree.Mark) (test : DemandTest R Γ) : Prop :=
  assumed test ∨ ∃ site, tree.compilerCheck mark site = test

def CaseTest (selector : ConstructorTree R Γ i d) (mark : selector.Mark) (label : PositiveExpr R Γ i d) :
    PositiveTest R Γ :=
  .equal (selector.core mark) label

/-- A case is justified by a typed reflexive label, or by evidence for
    every strict check of an equality to the selected label. -/
def LicensedMatch (assumed : DemandTest R Γ → Prop) (selector : ConstructorTree R Γ i d)
    (mark : selector.Mark) (label : PositiveExpr R Γ i d) : Prop :=
  label = selector.core mark ∨ ∀ site : (selector.CaseTest mark label).Checks,
    selector.MarkFacts assumed mark ((selector.CaseTest mark label).check site)

def BranchFacts (assumed : DemandTest R Γ → Prop) (selector : ConstructorTree R Γ i d)
    (mark : selector.Mark) (label : PositiveExpr R Γ i d) (test : DemandTest R Γ) : Prop :=
  selector.MarkFacts assumed mark test ∨ ∃ site, (selector.CaseTest mark label).check site = test

/-- A syntax-directed certificate using only the declared demand premises.
    A case may choose different certified branches for different selector
    marks. A call's license is checked on the same marked arguments that it runs. -/
inductive Licensed (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    ∀ {scope i d}, (DemandTest R scope → Prop) → ConstructorTree R scope i d → Prop where
  | atom {scope i d} {assumed : DemandTest R scope → Prop} {expr : PositiveExpr R scope i d} :
      expr.Licensed templates assumed → Licensed templates assumed (.atom expr)
  | apply {scope} {assumed : DemandTest R scope → Prop} (op : R.Operation)
      (children : ∀ slot : R.Slot op, ConstructorTree R scope (R.inputSort op slot) (R.inputCube op slot)) :
      (∀ slot, Licensed templates assumed (children slot)) →
      (∀ (marks : ∀ slot, (children slot).Mark) (check : templates.Index op),
        let needed := (templates.test op check).substitutePositive (fun slot => ((children slot).core (marks slot)).compile)
        assumed needed ∨ ∃ slot site, (children slot).compilerCheck (marks slot) site = needed) →
      Licensed templates assumed (.apply op children)
  | bind {scope i d k e} {assumed : DemandTest R scope → Prop}
      {bound : ConstructorTree R scope i d} {body : ConstructorTree R (scope.bindValue i d) k e} :
      Licensed templates assumed bound →
      (∀ mark : bound.Mark, Licensed templates (fun test =>
        bound.MarkFacts assumed mark (test.substitutePositive (DemandSubstitution.bindValue (bound.core mark).compile))) body) →
      Licensed templates assumed (.bind bound body)
  | select {scope i d k e} {assumed : DemandTest R scope → Prop}
      {selector : ConstructorTree R scope i d} {Branch : Type m}
      (labels : Branch → PositiveExpr R scope i d) (bodies : Branch → ConstructorTree R scope k e)
      (chooseBranch : selector.Mark → Branch) :
      Licensed templates assumed selector →
      (∀ mark, selector.LicensedMatch assumed mark (labels (chooseBranch mark))) →
      (∀ mark, Licensed templates (selector.BranchFacts assumed mark (labels (chooseBranch mark)))
        (bodies (chooseBranch mark))) →
      Licensed templates assumed (.select selector Branch labels bodies)

variable {Y : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}

private theorem markFact_holds {assumed : DemandTest R Γ → Prop} {tree : ConstructorTree R Γ i d}
    {mark : tree.Mark} {env : Γ.Env Y} {value : (Y.carrier i).At d}
    (evaluated : tree.Evaluates records mark env value)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    (premises : ∀ test, assumed test → test.Holds records env)
    (test : DemandTest R Γ) (available : tree.MarkFacts assumed mark test) :
    test.Holds records env := by
  rcases available with known | ⟨site, rfl⟩
  · exact premises test known
  · exact ((tree.evaluates_iff_compiled records functional mark env value).mp evaluated).2 site

private theorem licensedMatch_evaluates {assumed : DemandTest R Γ → Prop} {selector : ConstructorTree R Γ i d}
    {mark : selector.Mark} {label : PositiveExpr R Γ i d} {env : Γ.Env Y} {value : (Y.carrier i).At d}
    (evaluated : selector.Evaluates records mark env value)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    (premises : ∀ test, assumed test → test.Holds records env)
    (coverage : selector.LicensedMatch assumed mark label) : label.Eval records env value := by
  have selected := (selector.evaluates_iff records functional mark env value).mp evaluated
  rcases coverage with rfl | checked
  · exact selected.1
  · obtain ⟨common, left, right⟩ :=
      (PositiveTest.holds_iff_checks records env functional (selector.CaseTest mark label)).mpr
        (fun site => markFact_holds evaluated functional premises _ (checked site))
    have same := LedgerIteration.TargetEvaluation.unique records env functional (selector.core mark).compile
      left.compile selected.1.compile
    exact same ▸ right

/-- In any full model, a licensed program evaluates on every assignment
    satisfying its declared premises. No model-specific coverage condition
    is needed. -/
theorem Licensed.evaluate {assumed : DemandTest R Γ → Prop} {tree : ConstructorTree R Γ i d}
    (licensed : tree.Licensed templates assumed) (full : LedgerIteration.FullTarget records templates)
    (env : Γ.Env Y) (premises : ∀ test, assumed test → test.Holds records env) :
    ∃ mark value, tree.Evaluates records mark env value := by
  induction licensed with
  | atom licensed =>
    obtain ⟨value, evaluated⟩ := licensed.evaluate full env premises
    exact ⟨PUnit.unit, value, evaluated⟩
  | apply op children each domain childTotal =>
    have runs := fun slot => childTotal slot env premises
    let marks := fun slot => Classical.choose (runs slot)
    let inputs : (R.scopeOf op).Env Y := fun slot => Classical.choose (Classical.choose_spec (runs slot))
    have computed : ∀ slot, (children slot).Evaluates records (marks slot) env (inputs slot) :=
      fun slot => Classical.choose_spec (Classical.choose_spec (runs slot))
    have core := fun slot =>
      (children slot).evaluates_iff_compiled records full.functional (marks slot) env (inputs slot) |>.mp (computed slot)
    have allTests (check : templates.Index op) : (templates.test op check).Holds records inputs := by
      apply (DemandTest.holds_substitutePositive_iff (fun slot => ((children slot).core (marks slot)).compile)
        (fun slot => (core slot).1) full.functional (templates.test op check)).mp
      rcases domain marks check with written | ⟨slot, site, equation⟩
      · exact premises _ written
      · exact equation ▸ (core slot).2 site
    obtain ⟨row, values⟩ := (full.admits_inputs_iff op inputs).mpr allTests
    exact ⟨marks, records.output row, row, fun slot => (values slot).symm ▸ computed slot, rfl⟩
  | @bind _ _ _ _ _ _ bound body boundOK bodyOK boundTotal bodyTotal =>
    obtain ⟨mark, actual, computed⟩ := boundTotal env premises
    have core := ((bound.evaluates_iff_compiled records full.functional mark env actual).mp computed).1
    obtain ⟨bodyMark, result, bodyRan⟩ := bodyTotal mark (env.bindValue actual) (fun test known =>
      (DemandTest.holds_substitutePositive_iff _ (DemandSubstitution.bindValue_eval core) full.functional test).mp
        (markFact_holds computed full.functional premises _ known))
    exact ⟨(mark, bodyMark), result, actual, computed, bodyRan⟩
  | @select _ _ _ _ _ _ selector Branch labels bodies chooseBranch selectorOK covered bodiesOK selectorTotal bodyTotal =>
    obtain ⟨mark, actual, computed⟩ := selectorTotal env premises
    let branch := chooseBranch mark
    have equalLabel := licensedMatch_evaluates computed full.functional premises (covered mark)
    have core := ((selector.evaluates_iff records full.functional mark env actual).mp computed).1
    have checked := (PositiveTest.holds_iff_checks records env full.functional
      (selector.CaseTest mark (labels branch))).mp ⟨actual, core, equalLabel⟩
    obtain ⟨bodyMark, result, bodyRan⟩ := bodyTotal mark env (fun test known => by
      rcases known with seen | ⟨site, rfl⟩
      · exact markFact_holds computed full.functional premises test seen
      · exact checked site)
    exact ⟨⟨branch, mark, bodyMark⟩, result, ⟨actual, computed, equalLabel⟩, bodyRan⟩

/-- Cases may retain user branches and add a reflexively certified branch
    at the actual lexically bound index. The marked relation can still
    evaluate any supplied label that agrees with that index. -/
def caseOnActual {k e} (selector : ConstructorTree R Γ i d) {Branch : Type m}
    (labels : Branch → PositiveExpr R (Γ.bindValue i d) i d)
    (bodies : Branch → ConstructorTree R (Γ.bindValue i d) k e)
    (fallback : ConstructorTree R (Γ.bindValue i d) k e) : ConstructorTree R Γ k e :=
  let index : PositiveExpr R (Γ.bindValue i d) i d :=
    .term (DemandTerm.var (scope := Γ.bindValue i d) (Sum.inl PUnit.unit))
  .bind selector (.select (.atom index) (Option Branch)
    (fun choice => choice.elim index labels) (fun choice => choice.elim fallback bodies))

/-- The fallback evaluates its body at the actual selector value in the
    new lexical slot. This branch contributes no additional equality condition. -/
theorem caseOnActual_fallback_iff {k e} (selector : ConstructorTree R Γ i d) {Branch : Type m}
    (labels : Branch → PositiveExpr R (Γ.bindValue i d) i d)
    (bodies : Branch → ConstructorTree R (Γ.bindValue i d) k e)
    (fallback : ConstructorTree R (Γ.bindValue i d) k e)
    (mark : selector.Mark) (fallbackMark : fallback.Mark)
    (env : Γ.Env Y) (value : (Y.carrier k).At e) :
    (selector.caseOnActual labels bodies fallback).Evaluates records
      ⟨mark, ⟨none, PUnit.unit, fallbackMark⟩⟩ env value ↔
      ∃ actual, selector.Evaluates records mark env actual ∧ fallback.Evaluates records fallbackMark
        (env.bindValue actual) value := by
  constructor
  · rintro ⟨actual, computed, _, fallbackRan⟩
    exact ⟨actual, computed, fallbackRan⟩
  · rintro ⟨actual, computed, fallbackRan⟩
    let boundName : (Γ.bindValue i d).Variable := Sum.inl PUnit.unit
    have gotBound : (PositiveExpr.term (DemandTerm.var (R := R) (scope := Γ.bindValue i d) boundName)).Eval
        records (env.bindValue actual) actual :=
      .term (DemandTerm.Eval.var (scope := Γ.bindValue i d) boundName)
    exact ⟨actual, computed, ⟨actual, gotBound, gotBound⟩, fallbackRan⟩

/-- A reflexive fallback is a genuine total branch at the reached index,
    without assuming any exhaustivity fact in the model. -/
theorem Licensed.caseOnActual {k e} {selector : ConstructorTree R Γ i d}
    {assumed : DemandTest R Γ → Prop} {Branch : Type m}
    (labels : Branch → PositiveExpr R (Γ.bindValue i d) i d)
    (bodies : Branch → ConstructorTree R (Γ.bindValue i d) k e)
    (fallback : ConstructorTree R (Γ.bindValue i d) k e)
    (selectorOK : selector.Licensed templates assumed)
    (fallbackOK : ∀ mark : selector.Mark,
      let boundIndex : PositiveExpr R (Γ.bindValue i d) i d :=
        .term (DemandTerm.var (scope := Γ.bindValue i d) (Sum.inl PUnit.unit))
      let localFacts := fun test => selector.MarkFacts assumed mark
        (test.substitutePositive (DemandSubstitution.bindValue (selector.core mark).compile))
      fallback.Licensed templates ((ConstructorTree.atom boundIndex).BranchFacts localFacts PUnit.unit boundIndex)) :
    (selector.caseOnActual labels bodies fallback).Licensed templates assumed := by
  apply Licensed.bind selectorOK
  intro mark
  apply Licensed.select _ _ (fun _ => none)
  · exact Licensed.atom (.term _ (.var _))
  · intro indexMark
    exact Or.inl rfl
  · intro indexMark
    cases indexMark
    exact fallbackOK mark

end ConstructorTree

namespace IndexedFamily.RecursiveBoundary

open ConstructorCharts

variable {family : IndexedFamily J} (shell : RecursiveBoundary C family)

def WrittenFacts {address e} (chart : shell.Chart address e)
    (test : DemandTest (family.profile C) ((family.profile C).scopeOf address)) : Prop :=
  ∃ premise site, (shell.test chart premise).check site = test

/-- One certificate for each source chart serves in every full model. -/
def Licensed : Prop :=
  ∀ {address e} (chart : shell.Chart address e),
    (shell.boundary chart).Licensed (family.templates C) (shell.WrittenFacts chart)

section Models

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (family.profile C) Y)

theorem active_iff_written (functional : LedgerIteration.TargetEvaluation.Functional records)
    {address e} (chart : shell.Chart address e) (env : ((family.profile C).scopeOf address).Env Y) :
    shell.Active records chart env ↔ ∀ test, shell.WrittenFacts chart test → test.Holds records env := by
  constructor
  · rintro active test ⟨premise, site, rfl⟩
    exact (PositiveTest.holds_iff_checks records env functional (shell.test chart premise)).mp (active premise) site
  · intro written premise
    apply (PositiveTest.holds_iff_checks records env functional (shell.test chart premise)).mpr
    intro site
    exact written _ ⟨premise, site, rfl⟩

theorem Licensed.evaluates (licensed : shell.Licensed) (full : LedgerIteration.FullTarget records (family.templates C))
    {address e} (chart : shell.Chart address e) (env : ((family.profile C).scopeOf address).Env Y)
    (active : shell.Active records chart env) :
    ∃ mark value, (shell.boundary chart).Evaluates records mark env value :=
  (licensed chart).evaluate full env ((shell.active_iff_written records full.functional chart env).mp active)

/-- The original boundary law requires actual evaluation whenever the
    written tests hold, and all successful traces must give that result. -/
def Computes : Prop :=
  ∀ {address e} (chart : shell.Chart address e) (env : ((family.profile C).scopeOf address).Env Y),
    shell.Active records chart env →
    ∃ value, DemandTerm.Eval records env (shell.expected chart) value ∧
      (∃ mark, (shell.boundary chart).Evaluates records mark env value) ∧
      ∀ mark next, (shell.boundary chart).Evaluates records mark env next → next = value

/-- On licensed charts, the guarded quotient models the original
    equations with total boundary computation on their written domain. -/
theorem models_iff_computes (index : family.IndexProjection) (licensed : shell.Licensed)
    (full : LedgerIteration.FullTarget records (family.templates C)) :
    shell.Models records index ↔ (family.theory C index).WhereDefined records ∧ shell.Computes records := by
  constructor
  · rintro ⟨structural, laws⟩
    refine ⟨structural, ?_⟩
    intro address e chart env active
    obtain ⟨row, chosen⟩ := full.eligible (op := address) env (fun impossible => PEmpty.elim impossible)
    have computed : DemandTerm.Eval records env (family.body C address) (records.output row) :=
      .call (family.arguments C address) row (fun slot => (chosen slot).symm ▸ DemandTerm.Eval.var (records := records)
        (scope := (family.profile C).scopeOf address) (env := env) slot)
    have restricted : DemandTerm.Eval records env (shell.expected chart)
        ((Y.carrier family.root).restrict (records.output row) (shell.face chart)) :=
      .restrict (shell.face chart) computed
    obtain ⟨mark, _, ran⟩ := Licensed.evaluates shell records licensed full chart env active
    exact ⟨_, restricted, ⟨mark, (laws chart env active mark restricted ran).symm ▸ ran⟩,
      fun mark _ ran => (laws chart env active mark restricted ran).symm⟩
  · rintro ⟨structural, complete⟩
    refine ⟨structural, ?_⟩
    intro address e chart env active mark first next left right
    obtain ⟨value, computed, _, all⟩ := complete chart env active
    exact (LedgerIteration.TargetEvaluation.unique records env full.functional _ left computed).trans
      (all mark next right).symm

end Models

variable (index : family.IndexProjection) (base : Diagram.{m,m,m} J)

theorem licensed_canonical_computes (licensed : shell.Licensed) : shell.Computes (shell.model index base) :=
  ((shell.models_iff_computes _ index licensed ((shell.compile index).canonical_full (family.seed C base))).mp
    (shell.canonical_models index base)).2

theorem licensed_relative_property (licensed : shell.Licensed)
    {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (family.profile C) Y)
    (full : LedgerIteration.FullTarget records (family.templates C))
    (initial : LedgerIteration.SoundStage (family.seed C base) records)
    (structural : (family.theory C index).WhereDefined records) (computation : shell.Computes records) :
    (shell.compile index).RelativeProperty (family.seed C base) records full initial :=
  shell.canonical_relative_property records index base full initial
    ((shell.models_iff_computes records index licensed full).mpr ⟨structural, computation⟩)

/-- The displayed methods can be certified using total computation in the
    original grammar over their total diagram. -/
def licensedDisplayedAlgebra (licensed : shell.Licensed)
    (motive : SplitMotive (CanonicalDisplayed.canonical (shell.compile index) (family.seed C base)))
    (methods : DisplayedMethods motive (shell.model index base))
    (full : LedgerIteration.FullTarget methods.totalRows (family.templates C))
    (structural : (family.theory C index).WhereDefined methods.totalRows) (computation : shell.Computes methods.totalRows)
    (liftSeed : LedgerIteration.SoundStage (family.seed C base) methods.totalRows)
    (seedOver : ∀ i d (value : (base.carrier i).At d),
      (motive.projection.component i).apply ((liftSeed.map.component i).apply value) =
        (((shell.compile index).canonicalSeed (family.seed C base)).map.component i).apply value) :
    CanonicalDisplayed.Algebra (shell.compile index) (family.seed C base) :=
  shell.displayedAlgebra index base motive methods full
    ((shell.models_iff_computes methods.totalRows index licensed full).mpr ⟨structural, computation⟩) liftSeed seedOver

theorem licensed_boundary_value (licensed : shell.Licensed)
    {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env) :
    ∃ mark, (shell.boundary chart).Evaluates (shell.model index base) mark env
      (((shell.modelDiagram index base).carrier family.root).restrict
        (shell.application index base address env) (shell.face chart)) := by
  obtain ⟨mark, value, evaluated⟩ := Licensed.evaluates shell (shell.model index base) licensed
    ((shell.compile index).canonical_full (family.seed C base)) chart env active
  exact ⟨mark, (shell.application_boundary index base chart env active mark evaluated).symm ▸ evaluated⟩

/-- Displayed computation over every active chart follows from the
    syntax-directed license, without supplying a trace or model coverage. -/
theorem licensed_section_value (licensed : shell.Licensed)
    (display : CanonicalDisplayed.Algebra (shell.compile index) (family.seed C base))
    {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env) :
    let restricted := ((shell.modelDiagram index base).carrier family.root).restrict
      (shell.application index base address env) (shell.face chart)
    ∃ mark, (shell.boundary chart).Evaluates display.methods.totalRows mark (env.map display.sectionMap)
      ⟨restricted, display.liftValue restricted⟩ := by
  obtain ⟨mark, evaluated⟩ := shell.licensed_boundary_value index base licensed chart env active
  exact ⟨mark, (display.section_evaluates_tree_iff (shell.boundary chart) mark env _).mp evaluated⟩

end IndexedFamily.RecursiveBoundary
end NatCubical.Glue.Sections.PrincipalMatching
