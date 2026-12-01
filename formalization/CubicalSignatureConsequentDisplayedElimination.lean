import CubicalSignatureConsequentLaws

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)
open LedgerIteration

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace SplitSection

variable {X : Diagram.{m,m,m} J} {motive : SplitMotive X}

/-- A fibrewise section is represented by its graph, preserving the
    actual restrictions and structural arrows. -/
def graph (sectionValue : SplitSection motive) : DiagramMap X motive.total where
  component _ :=
    ⟨fun point => ⟨point, sectionValue.value point⟩, fun point sub =>
      Sigma.ext rfl (sectionValue.restriction point sub)⟩
  commutes arrow point := Sigma.ext rfl (sectionValue.projection arrow point)

theorem graph_injective {first next : SplitSection motive} (equal : first.graph = next.graph) : first = next := by
  have agrees : ∀ i d (point : (X.carrier i).At d), first.value point = next.value point := by
    intro i d point
    have graphs := congrArg (fun map : DiagramMap X motive.total => (map.component i).apply point) equal
    exact eq_of_heq (Sigma.mk.inj graphs).2
  cases first with
  | mk value₁ natural₁ projection₁ =>
    cases next with
    | mk value₂ natural₂ projection₂ =>
      have same : @value₁ = @value₂ := by
        funext i d point
        exact agrees i d point
      cases same
      rfl

end SplitSection

namespace DisplayedMethods

variable {X : Diagram.{m,m,m} J} {motive : SplitMotive X}
  {base : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X} (methods : DisplayedMethods motive base)

/-- Admission depends on the actual total input tuple. Distinct base
    row witnesses with the same inputs are allowed. -/
def AdmissionExtensional : Prop :=
  ∀ {op} (first next : base.Row op)
    (args : ∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input first slot))
    (others : ∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input next slot)),
    (∀ slot, (⟨base.input first slot, args slot⟩ : (motive.total.carrier (R.inputSort op slot)).At (R.inputCube op slot)) =
      ⟨base.input next slot, others slot⟩) →
      (methods.admissible first args ↔ methods.admissible next others)

def SectionInputs (sectionValue : SplitSection motive) {op} (row : base.Row op) :
    ∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input row slot) :=
  fun slot => sectionValue.value (base.input row slot)

/-- The dependent computation rule is stated at the actual row, with
    the section values in the fibres of its actual inputs. -/
def Computes (sectionValue : SplitSection motive) : Prop :=
  ∀ {op} (row : base.Row op),
    ∃ admitted : methods.admissible row (SectionInputs sectionValue row),
      sectionValue.value (base.output row) = methods.method row (SectionInputs sectionValue row) admitted

private theorem computing_inputs {sectionValue : SplitSection motive} (computes : methods.Computes sectionValue)
    {op} (row : base.Row op) : methods.admissible row (SectionInputs sectionValue row) := by
  obtain ⟨admitted, _⟩ := computes row
  exact admitted

/-- A dependent section with source computations yields an actual
    row map on its graph, using the very same base row. -/
def graphRows {sectionValue : SplitSection motive} (computes : methods.Computes sectionValue) :
    DemandInterpretation.Map base methods.totalRows sectionValue.graph where
  row use := ⟨use, SectionInputs sectionValue use, computing_inputs methods computes use⟩
  input _ _ := rfl
  output use := by
    obtain ⟨admitted, evaluation⟩ := computes use
    exact Sigma.ext rfl (heq_of_eq evaluation.symm)

end DisplayedMethods

end NatCubical.Glue.Sections.PrincipalMatching

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Domains

open LedgerIteration

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (domains : Domains sig) {X : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
  {motive : SplitMotive X} (methods : DisplayedMethods motive records)

/-- Exact total-domain semantics reflects admission back to the
    original displayed row when its inputs determine admission. -/
theorem method_domains_of_full (extensional : methods.AdmissionExtensional)
    (full : FullTarget methods.totalRows (domains.templates C)) : domains.MethodDomains methods := by
  intro op row args
  let env : (sig.head op).inputs.scope.Env motive.total := fun slot => ⟨records.input row slot, args slot⟩
  constructor
  · intro admitted
    let actual : methods.totalRows.Row op := ⟨row, args, admitted⟩
    exact ((domains.context op).valid_iff_checks methods.totalRows full.functional env).mpr (full.reverse actual)
  · intro valid
    obtain ⟨found, matchesInputs⟩ := full.eligible env
      (((domains.context op).valid_iff_checks methods.totalRows full.functional env).mp valid)
    exact (extensional found.baseRow row found.arguments args matchesInputs).mp found.admitted

theorem full_iff_method_domains (baseFull : FullTarget records (domains.templates C))
    (extensional : methods.AdmissionExtensional) :
    FullTarget methods.totalRows (domains.templates C) ↔
      TargetEvaluation.Functional methods.totalRows ∧ domains.MethodDomains methods :=
  ⟨fun full => ⟨full.functional, domains.method_domains_of_full methods extensional full⟩,
    fun ⟨functional, domain⟩ => full_of_method_domains domains methods baseFull functional domain⟩

/-- The source computation clauses on fibres are exactly the row-map
    condition on the graph of the proposed section. -/
theorem section_computes_iff (domain : domains.MethodDomains methods)
    (full : FullTarget methods.totalRows (domains.templates C)) (sectionValue : SplitSection motive) :
    methods.Computes sectionValue ↔ Nonempty (DemandInterpretation.Map records methods.totalRows sectionValue.graph) := by
  constructor
  · intro computes
    exact ⟨methods.graphRows computes⟩
  · rintro ⟨rows⟩ op row
    let args := DisplayedMethods.SectionInputs sectionValue row
    let env : (sig.head op).inputs.scope.Env motive.total := fun slot => ⟨records.input row slot, args slot⟩
    let found := rows.row row
    have sameEnv : (fun slot => methods.totalRows.input found slot) = env := funext (rows.input row)
    have tests : ∀ guard, ((domains.context op).test C guard).Holds methods.totalRows env := sameEnv ▸ full.reverse found
    have valid := ((domains.context op).valid_iff_checks methods.totalRows full.functional env).mpr tests
    let admitted := (domain row args).mpr valid
    let exactRow : methods.totalRows.Row op := ⟨row, args, admitted⟩
    have sameOut := full.functional found exactRow (rows.input row)
    have pairEq := (rows.output row).symm.trans sameOut
    exact ⟨admitted, eq_of_heq (Sigma.mk.inj pairEq).2⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Domains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

open LedgerIteration

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Signature.Presentation sig) (typed : Typed (C := C) written)
  {X : Diagram.{m,m,m} J} {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
  {motive : SplitMotive X} (methods : DisplayedMethods motive records)

include typed in
/-- For admission determined by the actual total input tuple, a
    source-facing displayed algebra is exactly a full model of the
    compiled rules on its total diagram. -/
theorem displayed_model_iff (baseFull : FullTarget records (written.domains.templates C))
    (extensional : methods.AdmissionExtensional) :
    (FullTarget methods.totalRows (written.domains.templates C) ∧
      ((written.lower C).compile (written.domains.templates C)).withDefinedPremises.Models methods.totalRows) ↔
    (TargetEvaluation.Functional methods.totalRows ∧ written.domains.MethodDomains methods ∧
      written.RowsCompute methods.totalRows) := by
  constructor
  · rintro ⟨full, model⟩
    exact ⟨full.functional, written.domains.method_domains_of_full methods extensional full,
      (rows_compute_iff written methods.totalRows full typed).mpr model⟩
  · rintro ⟨functional, domains, computes⟩
    have full := written.domains.full_of_method_domains methods baseFull functional domains
    exact ⟨full, (rows_compute_iff written methods.totalRows full typed).mp computes⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Presentation.DisplayedRules

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {written : Presentation sig} {base : Diagram.{m,m,m} J}
  (rules : DisplayedRules C written base) (typed : ConsequentLaws.Typed (C := C) written)

local notation "Seed" => Signature.Domains.seed C written.domains base
local notation "Compiled" => MultiSortedBoundaries.canonicalTheory (Presentation.lower C written) Seed
local notation "Canonical" => CanonicalDisplayed.canonical Compiled Seed

/-- Derived guard licenses suffice for the full displayed-algebra
    interpretation of the original index and boundary equations. -/
noncomputable def compileConsequences : CanonicalDisplayed.Algebra Compiled Seed where
  motive := rules.motive
  methods := rules.methods
  full := rules.full
  laws := (ConsequentLaws.rows_compute_iff written rules.methods.totalRows rules.full typed).mp rules.equations
  liftSeed := written.domains.liftSeed rules.methods.totalRows rules.seedLift
  seedOver := rules.seedOver

noncomputable def eliminate : SplitSection rules.motive :=
  (rules.compileConsequences typed).inductionSection

theorem eliminate_graph : (rules.eliminate typed).graph = (rules.compileConsequences typed).sectionMap := by
  apply DiagramMap.ext_components
  intro i d point
  exact ((rules.compileConsequences typed).section_pair point).symm

/-- The dependent elimination computes at every actual constructor,
    with admission established by the exact dependent fibres. -/
theorem eliminate_computes : rules.methods.Computes (rules.eliminate typed) :=
  (written.domains.section_computes_iff rules.methods rules.domains rules.full (rules.eliminate typed)).mpr
    ⟨(rules.eliminate_graph typed).symm ▸ (rules.compileConsequences typed).sectionRows⟩

theorem eliminate_seed : composeMap ((Compiled).canonicalSeed Seed).map (rules.eliminate typed).graph = rules.seedLift := by
  rw [rules.eliminate_graph typed]
  apply DiagramMap.ext_components
  intro i d value
  exact (rules.compileConsequences typed).seed_computation value

/-- The universal property can be read in the fibres. Any dependent
    section satisfying the written computation and seed clauses is the
    canonical eliminator as a dependent section. -/
theorem eliminate_unique (other : SplitSection rules.motive) (computes : rules.methods.Computes other)
    (seed : composeMap ((Compiled).canonicalSeed Seed).map other.graph = rules.seedLift) :
    other = rules.eliminate typed := by
  apply SplitSection.graph_injective
  rw [rules.eliminate_graph typed]
  apply (rules.compileConsequences typed).section_unique _ (rules.methods.graphRows computes)
  intro i d value
  exact congrArg (fun map : DiagramMap base rules.motive.total => (map.component i).apply value) seed

/-- The graph of the dependent section preserves and reflects the
    concrete definedness and equality judgements in its actual fibres. -/
theorem eliminate_preserves_guard {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (test : DemandTest (sig.profile C) scope) :
    test.Holds (written.model C base) env ↔ test.Holds rules.methods.totalRows (env.map (rules.eliminate typed).graph) := by
  constructor
  · exact DemandTest.holds_map (rules.methods.graphRows (rules.eliminate_computes typed))
  · intro lifted
    have read := DemandTest.holds_map rules.methods.projectRows lifted
    have aligned : (env.map (rules.eliminate typed).graph).map rules.motive.projection = env := rfl
    exact aligned ▸ read

/-- The law at the actual displayed row uses the original source
    expression, with simultaneous replacement of the entire input
    tuple. This includes computations indexed by arbitrary small types. -/
theorem eliminate_written_law {i d} (law : written.Law i d)
    (row : (written.model C base).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (read : ∀ slot, DemandTerm.Eval (written.model C base) env ((entries slot).lower C)
      ((written.model C base).input row slot)) :
    let eq := written.equation law
    let rows := rules.methods.graphRows (rules.eliminate_computes typed)
    DemandTerm.Eval rules.methods.totalRows (env.map (rules.eliminate typed).graph)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe (rules.methods.totalRows.output (rows.row row))) := by
  let eq := written.equation law
  let observed := (eq.lower C).observe ((written.model C base).output row)
  let induction := rules.eliminate typed
  let rows := rules.methods.graphRows (rules.eliminate_computes typed)
  have actual := ConsequentLaws.canonical_computes written base typed law row
  have replaced := (Code.substitution_evaluates_iff (written.model C base) ((Compiled).canonical_full Seed).functional
    entries eq.result read observed).mpr actual
  have carried := replaced.map rows
  have result : (eq.lower C).observe (rules.methods.totalRows.output (rows.row row)) =
      (induction.graph.component i).apply observed :=
    (congrArg (eq.lower C).observe (rows.output row)).trans
      ((eq.lower C).observe_map induction.graph ((written.model C base).output row))
  change DemandTerm.Eval rules.methods.totalRows (env.map induction.graph) ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe (rules.methods.totalRows.output (rows.row row)))
  exact result.symm ▸ carried

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.Signature.Presentation.DisplayedRules
