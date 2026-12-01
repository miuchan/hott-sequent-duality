import CubicalSignatureRelativeRowAdjunction
import CubicalSignatureConsequentDisplayedElimination

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open AppendConstruction
open BoundSides (CubeSub)

universe m

section SplitGraph

variable {J : SortCategory.{m,m}} {X : Diagram.{m,m,m} J} {motive : SplitMotive X}

private theorem graph_pair {i d} {point : (X.carrier i).At d} (pair : (motive.total.carrier i).At d)
    (over : pair.1 = point) : pair = ⟨point,cast (congrArg (motive.family i).fibre over) pair.2⟩ := by
  cases over
  cases pair
  rfl

variable (map : DiagramMap X motive.total)
  (over : ∀ i d (point : (X.carrier i).At d), ((map.component i).apply point).1 = point)

private def fromGraphValue {i d} (point : (X.carrier i).At d) : (motive.family i).fibre point :=
  cast (congrArg (motive.family i).fibre (over i d point)) ((map.component i).apply point).2

private theorem from_graph_apply {i d} (point : (X.carrier i).At d) :
    (map.component i).apply point = ⟨point,fromGraphValue map over point⟩ :=
  graph_pair _ (over i d point)

/-- Read an actual splitting as a dependent section with the original
signed cube restrictions and structural sort maps. -/
def sectionFromGraph : SplitSection motive where
  value point := fromGraphValue map over point
  restriction {i d e} point sub := by
    let next := (X.carrier i).restrict point sub
    have same : (⟨next,(motive.family i).restrict (fromGraphValue map over point) sub⟩ :
        (motive.total.carrier i).At e) = ⟨next,fromGraphValue map over next⟩ :=
      (congrArg (fun pair => (motive.total.carrier i).restrict pair sub) (from_graph_apply map over point)).symm.trans
        (((map.component i).natural point sub).trans (from_graph_apply map over next))
    exact (Sigma.mk.inj same).2
  projection {i k d} arrow point := by
    let next := (X.arrow arrow).apply point
    have same : (⟨next,motive.lift arrow (fromGraphValue map over point)⟩ :
        (motive.total.carrier k).At d) = ⟨next,fromGraphValue map over next⟩ :=
      (congrArg (motive.total.arrow arrow).apply (from_graph_apply map over point)).symm.trans
        ((map.commutes arrow point).trans (from_graph_apply map over next))
    exact (Sigma.mk.inj same).2

theorem graph_sectionFromGraph : (sectionFromGraph map over).graph = map :=
  DiagramMap.ext_components fun _ _ point => (from_graph_apply map over point).symm

end SplitGraph

namespace RelativeElimination

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : StageType} {X : Diagram.{m,m,m} J}
  (chain : AdaptiveSequential.Chain original terminal) (seed : original.Rows X)

set_option hygiene false in
local notation "Free" => chain.successive seed
set_option hygiene false in
local notation "UnitMap" => chain.successiveUnit seed

/-- Source-facing dependent methods over a genuine accepted extension
of assigned old constructor rows. The dependent terms, index equations
and both faces of each higher constructor are interpreted in the total
diagram. The seed lift must interpret the actual original row table. -/
structure Methods where
  motive : SplitMotive (Free).carrier
  operations : DisplayedMethods motive (Free).rows
  functional : TargetEvaluation.Functional operations.totalRows
  domains : terminal.written.domains.MethodDomains operations
  equations : terminal.written.RowsCompute operations.totalRows
  seedLift : DiagramMap X motive.total
  seedLiftsRows : DemandInterpretation.Map seed (chain.reduct operations.totalRows) seedLift
  seedOver : composeMap seedLift motive.projection = UnitMap

namespace Methods

variable {chain seed} (rules : Methods chain seed) (empty : chain.length = 0 → original.Full seed)

include empty

set_option hygiene false in
local notation "Operations" => rules.operations
set_option hygiene false in
local notation "TotalRows" => (Operations).totalRows

/-- An empty extension expresses a section on the old model itself
and therefore uses its supplied fullness. Every nonempty extension
already comes with its full model. -/
theorem full : terminal.Full TotalRows :=
  ⟨terminal.written.domains.full_of_method_domains (Operations) (chain.successive_full seed empty).1
    rules.functional rules.domains,rules.equations⟩

private theorem universal :
    ∃ map : DiagramMap (Free).carrier rules.motive.total,
      Nonempty (DemandInterpretation.Map (Free).rows TotalRows map) ∧
      composeMap UnitMap map = rules.seedLift ∧
      ∀ other, DemandInterpretation.Map (Free).rows TotalRows other →
        composeMap UnitMap other = rules.seedLift → other = map :=
  chain.successive_initial seed TotalRows (rules.full empty) rules.seedLift rules.seedLiftsRows

noncomputable def sectionMap : DiagramMap (Free).carrier rules.motive.total :=
  Classical.choose (rules.universal empty)

noncomputable def sectionRows : DemandInterpretation.Map (Free).rows TotalRows (rules.sectionMap empty) :=
  Classical.choice (Classical.choose_spec (rules.universal empty)).1

theorem section_seed : composeMap UnitMap (rules.sectionMap empty) = rules.seedLift :=
  (Classical.choose_spec (rules.universal empty)).2.1

theorem sectionMap_unique (other : DiagramMap (Free).carrier rules.motive.total)
    (preserves : DemandInterpretation.Map (Free).rows TotalRows other)
    (onSeed : composeMap UnitMap other = rules.seedLift) :
    other = rules.sectionMap empty :=
  (Classical.choose_spec (rules.universal empty)).2.2 other preserves onSeed

theorem section_projects : composeMap (rules.sectionMap empty) rules.motive.projection = RowImage.identity (Free).carrier := by
  obtain ⟨_, _, _, unique⟩ :=
    chain.successive_initial seed (Free).rows (chain.successive_full seed empty) UnitMap (chain.successiveUnitRows seed)
  exact (unique _ (composeRows (rules.sectionRows empty) (Operations).projectRows)
    ((congrArg (fun map => composeMap map rules.motive.projection) (rules.section_seed empty)).trans rules.seedOver)).trans
      (unique _ (RowImage.Strict.id (Free).rows).2 rfl).symm

private theorem projects_value (i : J.Obj) (d : Nat) (point : ((Free).carrier.carrier i).At d) :
    (((rules.sectionMap empty).component i).apply point).1 = point :=
  congrArg (fun map => (map.component i).apply point) (rules.section_projects empty)

/-- The dependent eliminator of the actual successive relative
completion. Its inputs are the checked total methods and a strict
lift of the original assigned seed. -/
noncomputable def eliminate : SplitSection rules.motive :=
  sectionFromGraph (rules.sectionMap empty) (rules.projects_value empty)

theorem eliminate_graph : (rules.eliminate empty).graph = rules.sectionMap empty :=
  graph_sectionFromGraph _ _

theorem eliminate_seed : composeMap UnitMap (rules.eliminate empty).graph = rules.seedLift :=
  (congrArg (composeMap UnitMap) (rules.eliminate_graph empty)).trans (rules.section_seed empty)

theorem eliminate_computes : (Operations).Computes (rules.eliminate empty) :=
  (terminal.written.domains.section_computes_iff (Operations) rules.domains (rules.full empty).1
    (rules.eliminate empty)).mpr
    ⟨(rules.eliminate_graph empty).symm ▸ (rules.sectionRows empty)⟩

theorem eliminate_unique (other : SplitSection rules.motive)
    (computes : (Operations).Computes other) (seedEquation : composeMap UnitMap other.graph = rules.seedLift) :
    other = rules.eliminate empty :=
  SplitSection.graph_injective
    ((rules.sectionMap_unique empty other.graph ((Operations).graphRows computes) seedEquation).trans
      (rules.eliminate_graph empty).symm)

theorem eliminate_natural {next : Methods chain seed}
    (map : DiagramMap rules.motive.total next.motive.total)
    (preserves : DemandInterpretation.Map TotalRows next.operations.totalRows map)
    (onSeed : composeMap rules.seedLift map = next.seedLift) :
    composeMap (rules.eliminate empty).graph map = (next.eliminate empty).graph := by
  have comparison := next.sectionMap_unique empty (composeMap (rules.eliminate empty).graph map)
    (composeRows ((Operations).graphRows (rules.eliminate_computes empty)) preserves)
    ((congrArg (fun graph => composeMap graph map) (rules.eliminate_seed empty)).trans onSeed)
  exact comparison.trans (next.eliminate_graph empty).symm

/-- The dependent value at every cube of the actual old seed agrees
with the supplied section in the corresponding fibre. -/
theorem eliminate_fibre_seed {i d} (point : (X.carrier i).At d) :
    HEq ((rules.eliminate empty).value (((UnitMap).component i).apply point))
      ((rules.seedLift.component i).apply point).2 :=
  (Sigma.mk.inj (congrArg (fun map => (map.component i).apply point) (rules.eliminate_seed empty))).2

/-- In a split motive, the graph of elimination preserves and reflects
written equality and definedness tests in any actual argument context. -/
theorem eliminate_test {scope : DemandScope.{m,m,m} J} (env : scope.Env (Free).carrier)
    (test : DemandTest (terminal.signature.profile C) scope) :
    test.Holds (Free).rows env ↔ test.Holds TotalRows (env.map (rules.eliminate empty).graph) := by
  constructor
  · exact DemandTest.holds_map ((Operations).graphRows (rules.eliminate_computes empty))
  · intro admitted
    exact DemandTest.holds_map (Operations).projectRows admitted

/-- Every written index or higher face equation computes in the
actual lifted constructor row after simultaneous typed substitution. -/
theorem eliminate_written_law {i d} (law : terminal.written.Law i d)
    (row : (Free).rows.Row (terminal.written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Free).carrier)
    (entries : Code.Substitution terminal.signature
      (terminal.signature.head (terminal.written.equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (Free).rows env ((entries slot).lower C) ((Free).rows.input row slot)) :
    let eq := terminal.written.equation law
    let graphRows := (Operations).graphRows (rules.eliminate_computes empty)
    DemandTerm.Eval TotalRows (env.map (rules.eliminate empty).graph)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((TotalRows).output (graphRows.row row))) := by
  let eq := terminal.written.equation law
  let observed := (eq.lower C).observe ((Free).rows.output row)
  let dependent := rules.eliminate empty
  let graphRows := (Operations).graphRows (rules.eliminate_computes empty)
  have available := chain.successive_full seed empty
  have replaced := (Code.substitution_evaluates_iff (Free).rows available.1.functional entries eq.result
    argumentsEvaluate observed).mpr (available.2 law row)
  have moved := replaced.map graphRows
  have equality : (eq.lower C).observe ((TotalRows).output (graphRows.row row)) =
      (dependent.graph.component i).apply observed :=
    (congrArg (eq.lower C).observe (graphRows.output row)).trans ((eq.lower C).observe_map dependent.graph ((Free).rows.output row))
  change DemandTerm.Eval TotalRows (env.map dependent.graph)
    ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((TotalRows).output (graphRows.row row)))
  exact equality.symm ▸ moved

omit empty in
/-- The eliminator's computation laws include the actual readdressed
equation of every inherited constructor, preserving its typed expression. -/
theorem inherited_written_law {i d} (oldLaw : original.written.Law i d) :
    ∃ inherited : terminal.written.Law i d,
      terminal.written.equation inherited = chain.widenEquation (original.written.equation oldLaw) :=
  chain.inherited_equation oldLaw


/-- The inherited typed expression itself, at the operation reached by
the checked widening, evaluates after replacement of all its slots. -/
theorem eliminate_inherited_law {i d} (oldLaw : original.written.Law i d)
    (row : (Free).rows.Row (chain.widenEquation (original.written.equation oldLaw)).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Free).carrier)
    (entries : Code.Substitution terminal.signature
      (terminal.signature.head (chain.widenEquation (original.written.equation oldLaw)).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (Free).rows env ((entries slot).lower C) ((Free).rows.input row slot)) :
    let equation := chain.widenEquation (original.written.equation oldLaw)
    let graphRows := (Operations).graphRows (rules.eliminate_computes empty)
    DemandTerm.Eval TotalRows (env.map (rules.eliminate empty).graph)
      ((equation.result.substitute entries).lower C)
      ((equation.lower C).observe ((TotalRows).output (graphRows.row row))) := by
  obtain ⟨retained, same⟩ := inherited_written_law (chain := chain) oldLaw
  generalize value : chain.widenEquation (original.written.equation oldLaw) = equation at row entries argumentsEvaluate ⊢
  rw [value] at same
  subst equation
  exact rules.eliminate_written_law empty retained row env entries argumentsEvaluate


end Methods

/-- Apply relative dependent elimination directly to the literal
accepted output history of the finite raw append compiler. -/
noncomputable def eliminateAccepted (history : History original terminal) (seed : original.Rows X)
    (rules : Methods history.semantic seed) (empty : history.length = 0 → original.Full seed) :
    SplitSection rules.motive :=
  rules.eliminate (fun zero => empty (history.semantic_length.symm.trans zero))

theorem eliminateAccepted_seed (history : History original terminal) (seed : original.Rows X)
    (rules : Methods history.semantic seed) (empty : history.length = 0 → original.Full seed) :
    composeMap (history.successiveWithUnit seed).unit (eliminateAccepted history seed rules empty).graph = rules.seedLift :=
  rules.eliminate_seed (fun zero => empty (history.semantic_length.symm.trans zero))

theorem eliminateAccepted_computes (history : History original terminal) (seed : original.Rows X)
    (rules : Methods history.semantic seed) (empty : history.length = 0 → original.Full seed) :
    rules.operations.Computes (eliminateAccepted history seed rules empty) :=
  rules.eliminate_computes (fun zero => empty (history.semantic_length.symm.trans zero))


/-- The accepted result carries its actual written program history and
the relative dependent section selected for that terminal model. -/
structure ElaboratedEliminator (seed : original.Rows X) where
  terminal : StageType
  history : History original terminal
  rules : Methods history.semantic seed
  term : SplitSection rules.motive
  computes : rules.operations.Computes term
  extendsSeed : composeMap (history.successiveWithUnit seed).unit term.graph = rules.seedLift

/-- Run the finite raw compiler and elaborate the relative eliminator
on its returned presentation. Displayed clauses are provided over
that actual result, and all compiler rejection outcomes propagate. -/

noncomputable def compileEliminator (arrows : ∀ i k, DecidableEq (J.Hom i k))
    (program : FiniteProgram original) (written : WrittenLayouts original.body) (seed : original.Rows X)
    (rules : ∀ (run : (final : StageType) × History original final), program.execute arrows written = some run →
      Methods run.2.semantic seed)
    (empty : ∀ (run : (final : StageType) × History original final), program.execute arrows written = some run →
      run.2.length = 0 → original.Full seed) : Option (ElaboratedEliminator seed) :=
  match accepted : program.execute arrows written with
  | none => none
  | some run =>
    let methods := rules run accepted
    let complete := empty run accepted
    some ⟨run.1,run.2,methods,eliminateAccepted run.2 seed methods complete,
      eliminateAccepted_computes run.2 seed methods complete,
      eliminateAccepted_seed run.2 seed methods complete⟩

theorem compileEliminator_accepts_iff (arrows : ∀ i k, DecidableEq (J.Hom i k))
    (program : FiniteProgram original) (written : WrittenLayouts original.body) (seed : original.Rows X)
    (rules : ∀ (run : (final : StageType) × History original final), program.execute arrows written = some run →
      Methods run.2.semantic seed)
    (empty : ∀ (run : (final : StageType) × History original final), program.execute arrows written = some run →
      run.2.length = 0 → original.Full seed) :
    (compileEliminator arrows program written seed rules empty).isSome = (program.execute arrows written).isSome := by
  unfold compileEliminator
  split <;> rename_i read <;> exact (congrArg Option.isSome read).symm


end RelativeElimination

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation
