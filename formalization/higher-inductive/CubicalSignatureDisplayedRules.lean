import CubicalPrincipalMatchingDecodedConstructors

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature

open ConstructorCharts LedgerIteration
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

namespace Domains

section Methods

variable (domains : Domains sig) {X : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
  {motive : SplitMotive X} (methods : DisplayedMethods motive records)

/-- At a specified base row, the method's domain is precisely the
    source telescope interpreted on the dependent lifted input table. -/
def MethodDomains : Prop :=
  ∀ {op : sig.Operation} (row : records.Row op)
    (inputs : ∀ slot, (motive.family ((sig.profile C).inputSort op slot)).fibre (records.input row slot)),
    methods.admissible row inputs ↔
      (domains.context op).Valid methods.totalRows (fun slot => ⟨records.input row slot, inputs slot⟩)

/-- The source dependent-domain condition constructs the complete total
    row interface. Starting with arbitrary admissible total arguments,
    first recover a base row by projection, then recover each lifted
    argument at its actual dependent type. -/
theorem full_of_method_domains (baseFull : FullTarget records (domains.templates C))
    (functional : TargetEvaluation.Functional methods.totalRows)
    (domain : domains.MethodDomains methods) : FullTarget methods.totalRows (domains.templates C) where
  functional := functional
  eligible {op} env guards := by
    have projected : ∀ check, ((domains.context op).test C check).Holds records (env.map motive.projection) :=
      fun check => DemandTest.holds_map methods.projectRows (guards check)
    obtain ⟨baseRow, aligned⟩ := baseFull.eligible (env.map motive.projection) projected
    let lifted := fun slot =>
      cast (congrArg (motive.family ((sig.profile C).inputSort op slot)).fibre (aligned slot).symm) (env slot).2
    let joined : (sig.head op).inputs.scope.Env motive.total :=
      fun slot => ⟨records.input baseRow slot, lifted slot⟩
    have same : joined = env :=
      funext fun slot => Sigma.ext (aligned slot) (cast_heq _ _)
    have valid : (domains.context op).Valid methods.totalRows joined :=
      ((domains.context op).valid_iff_checks methods.totalRows functional joined).mpr (same.symm ▸ guards)
    exact ⟨⟨baseRow, lifted, (domain baseRow lifted).mpr valid⟩, congrFun same⟩
  reverse {op} row guard :=
    let valid := (domain row.baseRow row.arguments).mp row.admitted
    ((domains.context op).valid_iff_checks methods.totalRows functional _).mp valid guard

end Methods

/-- A map of the unextended seed already interprets its empty row
    ledger, so it is the specified seed lift. -/
def liftSeed (domains : Domains sig) {X Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y) (map : DiagramMap X Y) :
    SoundStage (domains.seed C X) records where
  map := map
  rows := ⟨PEmpty.elim, fun row => PEmpty.elim row, fun row => PEmpty.elim row⟩
  sound impossible := False.elim impossible

end Domains

namespace Presentation

section ModelLaws

variable (written : Presentation sig) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)

/-- The source computation judgement is tested at each actual row
    against its actual written index or identity-boundary expression. -/
def RowsCompute : Prop :=
  ∀ {i d} (law : written.Law i d),
    let eq := written.equation law
    ∀ row : records.Row eq.op,
      DemandTerm.Eval records (fun slot => records.input row slot) (eq.result.lower C)
        ((eq.lower C).observe (records.output row))

theorem rows_compute_iff (full : FullTarget records (written.domains.templates C)) :
    written.RowsCompute records ↔ (written.lower C).Computes (written.domains.templates C) records := by
  constructor
  · intro computes i d rule law env active
    let eq := written.equation rule
    obtain ⟨row, inputs⟩ := (law.domain_iff (written.domains.templates C) records full env).mp active.1
    let result := law.observe (records.output row)
    have actual : DemandTerm.Eval records env (eq.result.lower C) result :=
      (funext inputs) ▸ computes rule row
    have observe := law.observes_exact_row records env row inputs
    refine ⟨result, observe, ⟨PUnit.unit, PositiveExpr.Eval.term actual⟩, ?_⟩
    intro mark value ran
    have evaluated : PositiveExpr.Eval records env (.term (eq.result.lower C)) value := ran
    exact TargetEvaluation.unique records env full.functional _ evaluated.compile actual
  · intro computes i d rule eq row
    obtain ⟨mark, evaluated⟩ := (written.lower C).row_computes (written.domains.templates C) records full computes
      rule row (fun impossible => PEmpty.elim impossible)
    exact PositiveExpr.Eval.compile evaluated

/-- Source boundary and index equations determine the actual compiled
    semantic theory on its defined domain. -/
theorem rows_compute_iff_model (typed : written.Typed C) (full : FullTarget records (written.domains.templates C)) :
    written.RowsCompute records ↔ (((written.lower C).compile (written.domains.templates C)).withDefinedPremises).Models records :=
  (written.rows_compute_iff records full).trans
    (((written.lower C).models_iff_computes (written.domains.templates C) records (written.licensed C typed) full).symm)

end ModelLaws

section Displayed

variable (written : Presentation sig) (C) (base : Diagram.{m,m,m} J)

local notation "Seed" => (Domains.seed C written.domains base)
local notation "CompiledTheory" => (MultiSortedBoundaries.canonicalTheory (Presentation.lower C written) Seed)
local notation "Canonical" => (CanonicalDisplayed.canonical CompiledTheory Seed)

/-- The canonical typed presentation is initial over its specified seed
    against models given by the actual written source rules. -/
theorem relative_of_rows_compute (typed : written.Typed C) {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (full : FullTarget records (written.domains.templates C))
    (map : DiagramMap base Y) (equations : written.RowsCompute records) :
    (CompiledTheory).RelativeProperty Seed records full (written.domains.liftSeed records map) :=
  (written.lower C).canonical_relative_property Seed records (written.licensed C typed) full
    (written.domains.liftSeed records map) ((written.rows_compute_iff records full).mp equations)

/-- Displayed introduction methods at the actual dependent argument
    telescopes, with equations evaluated at the actual lifted rows. -/
structure DisplayedRules where
  motive : SplitMotive Canonical
  methods : DisplayedMethods motive (written.model C base)
  functional : TargetEvaluation.Functional methods.totalRows
  domains : written.domains.MethodDomains methods
  equations : written.RowsCompute methods.totalRows
  seedLift : DiagramMap base motive.total
  seedOver : ∀ i d (point : (base.carrier i).At d),
    (motive.projection.component i).apply ((seedLift.component i).apply point) =
      (((CompiledTheory).canonicalSeed Seed).map.component i).apply point

namespace DisplayedRules

variable {written C base} (rules : DisplayedRules C written base) (typed : written.Typed C)

theorem full : FullTarget rules.methods.totalRows (written.domains.templates C) :=
  Domains.full_of_method_domains written.domains rules.methods ((CompiledTheory).canonical_full Seed) rules.functional rules.domains

/-- The source-facing methods compile to the canonical relative
    displayed algebra. No additional equation protocol is required. -/
noncomputable def compile : CanonicalDisplayed.Algebra CompiledTheory Seed :=
  (written.lower C).displayedAlgebra Seed (written.licensed C typed) rules.motive rules.methods rules.full
    ((written.rows_compute_iff rules.methods.totalRows rules.full).mp rules.equations)
    (written.domains.liftSeed rules.methods.totalRows rules.seedLift) rules.seedOver

noncomputable def induction : SplitSection rules.motive := (rules.compile typed).inductionSection

/-- The automatically lifted recursive results meet every declared
    dependent argument fibre of the original constructor row. -/
theorem section_inputs_admitted {op : sig.Operation} (row : (written.model C base).Row op) :
    rules.methods.admissible row ((rules.compile typed).liftedInputs row) := by
  let display := rules.compile typed
  let prior : (sig.head op).inputs.scope.Env Canonical := fun slot => (written.model C base).input row slot
  let actual : (sig.head op).inputs.scope.Env rules.motive.total :=
    fun slot => ⟨prior slot, display.liftedInputs row slot⟩
  have aligns : prior.map display.sectionMap = actual :=
    funext fun slot => display.section_pair (prior slot)
  have moves : ∀ guard, ((written.domains.context op).test C guard).Holds rules.methods.totalRows
      (prior.map display.sectionMap) :=
    fun guard => DemandTest.holds_map display.sectionRows (((CompiledTheory).canonical_full Seed).reverse row guard)
  have valid := ((written.domains.context op).valid_iff_checks rules.methods.totalRows rules.functional actual).mpr
    (aligns ▸ moves)
  exact (rules.domains row (display.liftedInputs row)).mpr valid

/-- The elimination of a constructor at its actual row gives its
    written displayed method on all of the lifted recursive arguments. -/
theorem section_on_constructor {op : sig.Operation} (row : (written.model C base).Row op) :
    (rules.induction typed).value ((written.model C base).output row) =
      rules.methods.method row ((rules.compile typed).liftedInputs row) (rules.section_inputs_admitted typed row) :=
  (rules.compile typed).computes_on_row row (rules.section_inputs_admitted typed row)

/-- The section preserves and reflects evaluation at the fibre of the
    original result, also for infinitary expressions in another context. -/
theorem section_code_evaluates_iff {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    {i d} (code : Code sig scope i d) (result : ((Canonical).carrier i).At d) :
    DemandTerm.Eval (written.model C base) env (code.lower C) result ↔
      DemandTerm.Eval rules.methods.totalRows (env.map (rules.compile typed).sectionMap) (code.lower C)
        ⟨result, (rules.induction typed).value result⟩ := by
  let display := rules.compile typed
  constructor
  · intro eval
    have moved := eval.map display.sectionRows
    rwa [display.section_pair] at moved
  · intro eval
    have moved := eval.map rules.methods.projectRows
    have over : (env.map display.sectionMap).map rules.motive.projection = env :=
      funext fun slot => display.projects_value (env slot)
    change DemandTerm.Eval (written.model C base) ((env.map display.sectionMap).map rules.motive.projection)
      (code.lower C) result at moved
    rw [over] at moved
    exact moved

/-- Every written boundary and result-index law computes in the
    dependent section after substituting the actual expressions of its
    entire original argument table. -/
theorem section_law_substitute {i d} (law : written.Law i d)
    (row : (written.model C base).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (evaluates : ∀ slot, DemandTerm.Eval (written.model C base) env ((entries slot).lower C)
      ((written.model C base).input row slot)) :
    let eq := written.equation law
    let result := (eq.lower C).observe ((written.model C base).output row)
    DemandTerm.Eval rules.methods.totalRows (env.map (rules.compile typed).sectionMap)
      ((eq.result.substitute entries).lower C) ⟨result, (rules.induction typed).value result⟩ := by
  let eq := written.equation law
  let value := (eq.lower C).observe ((written.model C base).output row)
  have computed := written.canonical_computation C base typed law row
  have moved := (Code.substitution_evaluates_iff (written.model C base) ((CompiledTheory).canonical_full Seed).functional
    entries eq.result evaluates value).mpr computed
  exact (rules.section_code_evaluates_iff typed env (eq.result.substitute entries) value).mp moved

/-- The boundary expression after replacement computes precisely the
    stated restriction and projection of the actual displayed method. -/
theorem section_law_on_method {i d} (law : written.Law i d)
    (row : (written.model C base).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (evaluates : ∀ slot, DemandTerm.Eval (written.model C base) env ((entries slot).lower C)
      ((written.model C base).input row slot)) :
    let eq := written.equation law
    DemandTerm.Eval rules.methods.totalRows (env.map (rules.compile typed).sectionMap)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe
        ⟨(written.model C base).output row, rules.methods.method row ((rules.compile typed).liftedInputs row)
          (rules.section_inputs_admitted typed row)⟩) := by
  let eq := written.equation law
  let display := rules.compile typed
  let result := (written.model C base).output row
  have displayed : (display.sectionMap.component (sig.head eq.op).sort).apply result =
      (⟨result, rules.methods.method row (display.liftedInputs row) (rules.section_inputs_admitted typed row)⟩ :
        (rules.motive.total.carrier (sig.head eq.op).sort).At (sig.head eq.op).cube) :=
    (display.section_pair result).trans (congrArg (fun value =>
      (⟨result, value⟩ : (rules.motive.total.carrier (sig.head eq.op).sort).At (sig.head eq.op).cube))
      (rules.section_on_constructor typed row))
  change DemandTerm.Eval rules.methods.totalRows (env.map display.sectionMap)
    ((eq.result.substitute entries).lower C) ((eq.lower C).observe
      ⟨result, rules.methods.method row (display.liftedInputs row) (rules.section_inputs_admitted typed row)⟩)
  have same := (congrArg (fun out => (eq.lower C).observe (Y := rules.motive.total) out) displayed.symm).trans
    (((eq.lower C).observe_map display.sectionMap result).trans (display.section_pair ((eq.lower C).observe result)))
  exact same.symm ▸ rules.section_law_substitute typed law row env entries evaluates

end DisplayedRules

end Displayed

end Presentation

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature
