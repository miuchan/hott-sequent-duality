import CubicalSignatureDynamicComputationSemantics
import CubicalSignatureFiniteRelativeElimination

namespace NatCubical.Glue.Sections.SignatureDynamicDisplayedElimination

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation
  (sectionFromGraph graph_sectionFromGraph)
open SignatureDynamicComputationSemantics (Model History)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

section Separation

variable {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {X : Diagram.{m,m,m} J}
  {base : RowImage.Rows R X} {motive : SplitMotive X} (methods : DisplayedMethods motive base)

/-- The total displayed row is fixed by its complete input tuple
whenever the base row is fixed by its own input tuple. -/
theorem total_separated (baseSeparated : RowImage.Separated base) :
    RowImage.Separated methods.totalRows := by
  intro op first next same
  obtain ⟨row, args, guard⟩ := first
  obtain ⟨row', args', guard'⟩ := next
  have baseEqual : row = row' := baseSeparated row row' (fun slot => congrArg Sigma.fst (same slot))
  subst row'
  have liftedEqual : args = args' := funext (fun slot => eq_of_heq (Sigma.mk.inj (same slot)).2)
  subst args'
  rfl

end Separation

variable {original last : StageType} {initial : Model original} {terminal : Model last}
  (history : History initial last terminal)

include history in
theorem terminal_full (empty : original.Full initial.rows) : last.Full terminal.rows := by
  cases history with
  | nil => exact empty
  | snoc prior step batch _ => exact SignatureDynamicComputationSemantics.advanced_full step _ batch

include history in
theorem terminal_separated (empty : RowImage.Separated initial.rows) : RowImage.Separated terminal.rows := by
  cases history with
  | nil => exact empty
  | snoc prior step batch _ => exact SignatureDynamicComputationSemantics.advanced_separated step _ batch

/-- A displayed algebra over the actual terminal model. Its methods
compute the written laws in the total diagram. The initial lift is a
map into that diagram over the original composite unit. -/
structure Methods where
  motive : SplitMotive terminal.carrier
  operations : DisplayedMethods motive terminal.rows
  domains : last.written.domains.MethodDomains operations
  equations : last.written.RowsCompute operations.totalRows
  seedLift : DiagramMap initial.carrier motive.total
  seedOver : composeMap seedLift motive.projection = history.unit

namespace Methods

variable {history} (methods : Methods history)

theorem separated (baseSeparated : RowImage.Separated terminal.rows) :
    RowImage.Separated methods.operations.totalRows :=
  total_separated methods.operations baseSeparated

theorem full (baseFull : last.Full terminal.rows) (baseSeparated : RowImage.Separated terminal.rows) :
    last.Full methods.operations.totalRows :=
  ⟨last.written.domains.full_of_method_domains methods.operations baseFull.1
    (fun first next equal => congrArg methods.operations.totalRows.output (methods.separated baseSeparated first next equal))
    methods.domains, methods.equations⟩

/-- Accepted eliminators record their actual fibre section and
the source computation rules at every terminal row. -/
structure Elimination where
  sectionValue : SplitSection methods.motive
  computes : methods.operations.Computes sectionValue
  onSeed : composeMap history.unit sectionValue.graph = methods.seedLift

namespace Elimination

theorem ext {first next : methods.Elimination} (same : first.sectionValue = next.sectionValue) : first = next := by
  cases first
  cases next
  cases same
  rfl

def factor (elimination : methods.Elimination) : History.Factor history methods.operations.totalRows methods.seedLift :=
  ⟨⟨elimination.sectionValue.graph, methods.operations.graphRows elimination.computes⟩, elimination.onSeed⟩

end Elimination

variable (baseFull : last.Full terminal.rows) (baseSeparated : RowImage.Separated terminal.rows)

include baseFull baseSeparated in
/-- Composing a strict factor with projection gives the identity:
it is a strict endomorphism of the very same free model over its
original rows. This applies to arbitrary evolving intermediate carriers. -/
theorem factor_projects
    (factor : History.Factor history methods.operations.totalRows methods.seedLift) :
    composeMap factor.strict.1 methods.motive.projection = RowImage.identity terminal.carrier := by
  let projected : History.Factor history terminal.rows history.unit :=
    ⟨factor.strict.thenMap ⟨methods.motive.projection, methods.operations.projectRows⟩,
      (congrArg (fun map => composeMap map methods.motive.projection) factor.onSeed).trans methods.seedOver⟩
  let identity : History.Factor history terminal.rows history.unit := ⟨RowImage.Strict.id terminal.rows, rfl⟩
  have same := history.factor_unique terminal.rows history.unit baseFull baseSeparated projected identity
  exact congrArg (fun f : History.Factor history terminal.rows history.unit => f.strict.1) same

private def sectionOf
    (factor : History.Factor history methods.operations.totalRows methods.seedLift) : SplitSection methods.motive :=
  sectionFromGraph factor.strict.1 (fun sort _ point =>
    congrArg (fun map => (map.component sort).apply point) (methods.factor_projects baseFull baseSeparated factor))

theorem sectionOf_graph
    (factor : History.Factor history methods.operations.totalRows methods.seedLift) :
    (methods.sectionOf baseFull baseSeparated factor).graph = factor.strict.1 :=
  graph_sectionFromGraph _ _

def ofFactor (factor : History.Factor history methods.operations.totalRows methods.seedLift) : methods.Elimination where
  sectionValue := methods.sectionOf baseFull baseSeparated factor
  computes := (last.written.domains.section_computes_iff methods.operations methods.domains
    (methods.full baseFull baseSeparated).1 (methods.sectionOf baseFull baseSeparated factor)).mpr
    ⟨(methods.sectionOf_graph baseFull baseSeparated factor).symm ▸ factor.strict.2⟩
  onSeed := (congrArg (composeMap history.unit) (methods.sectionOf_graph baseFull baseSeparated factor)).trans factor.onSeed

include baseFull baseSeparated in
theorem unique (first next : methods.Elimination) : first = next := by
  apply Elimination.ext
  apply SplitSection.graph_injective
  exact congrArg (fun factor : History.Factor history methods.operations.totalRows methods.seedLift => factor.strict.1)
    (history.factor_unique methods.operations.totalRows methods.seedLift
      (methods.full baseFull baseSeparated) (methods.separated baseSeparated)
      (first.factor methods) (next.factor methods))

/-- Solve for a displayed section using the actual dependent total
rows at every step, and recover a fibre value for every cube. -/
noncomputable def compile : Option methods.Elimination :=
  (history.solve methods.operations.totalRows (methods.full baseFull baseSeparated)
    (methods.separated baseSeparated) methods.seedLift).map (methods.ofFactor baseFull baseSeparated)

theorem compile_replay (value : methods.Elimination) :
    methods.compile baseFull baseSeparated = some value := by
  unfold compile
  rw [history.solve_replay methods.operations.totalRows methods.seedLift
    (methods.full baseFull baseSeparated) (methods.separated baseSeparated) (value.factor methods)]
  exact congrArg some (methods.unique baseFull baseSeparated _ value)

theorem compile_iff : (methods.compile baseFull baseSeparated).isSome ↔ Nonempty methods.Elimination :=
  ⟨fun found => ⟨(methods.compile baseFull baseSeparated).get found⟩,
    fun ⟨chosen⟩ => Option.isSome_of_eq_some (methods.compile_replay baseFull baseSeparated chosen)⟩

theorem compile_factors_iff : (methods.compile baseFull baseSeparated).isSome ↔
    Nonempty (History.Factor history methods.operations.totalRows methods.seedLift) := by
  unfold compile
  rw [Option.isSome_map]
  exact history.solve_iff methods.operations.totalRows methods.seedLift
    (methods.full baseFull baseSeparated) (methods.separated baseSeparated)

variable (value : methods.Elimination)

include baseFull baseSeparated in
/-- Strict maps of displayed total models preserve the unique
eliminator when they send the supplied seed lift to the next one. -/
theorem natural {next : Methods history} (nextValue : next.Elimination)
    (map : RowImage.Strict methods.operations.totalRows next.operations.totalRows)
    (seed : composeMap methods.seedLift map.1 = next.seedLift) :
    composeMap value.sectionValue.graph map.1 = nextValue.sectionValue.graph := by
  let carried : History.Factor history next.operations.totalRows next.seedLift :=
    ⟨value.factor.strict.thenMap map, (congrArg (fun input => composeMap input map.1) value.onSeed).trans seed⟩
  exact congrArg (fun f : History.Factor history next.operations.totalRows next.seedLift => f.strict.1)
    (history.factor_unique next.operations.totalRows next.seedLift
      (next.full baseFull baseSeparated) (next.separated baseSeparated) carried nextValue.factor)

theorem signed_restriction {i d e} (point : (terminal.carrier.carrier i).At d) (sub : BoundSides.CubeSub d e) :
    HEq ((methods.motive.family i).restrict (value.sectionValue.value point) sub)
      (value.sectionValue.value ((terminal.carrier.carrier i).restrict point sub)) :=
  value.sectionValue.restriction point sub

/-- The dependent value of a seed cube is exactly the supplied seed
lift, including the transport of the matched fibre. -/
theorem fibre_seed {i d} (point : (initial.carrier.carrier i).At d) :
    HEq (value.sectionValue.value ((history.unit.component i).apply point))
      ((methods.seedLift.component i).apply point).2 :=
  (Sigma.mk.inj (congrArg (fun map => (map.component i).apply point) value.onSeed)).2

include baseFull in
theorem written_law {i d} (law : last.written.Law i d)
    (row : terminal.rows.Row (last.written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env terminal.carrier)
    (entries : Signature.Code.Substitution last.signature
      (last.signature.head (last.written.equation law).op).inputs.scope scope)
    (arguments : ∀ slot, DemandTerm.Eval terminal.rows env ((entries slot).lower C) (terminal.rows.input row slot)) :
    let eq := last.written.equation law
    let graphRows := methods.operations.graphRows value.computes
    DemandTerm.Eval methods.operations.totalRows (env.map value.sectionValue.graph)
      ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe (methods.operations.totalRows.output (graphRows.row row))) := by
  let eq := last.written.equation law
  let observed := (eq.lower C).observe (terminal.rows.output row)
  let graphRows := methods.operations.graphRows value.computes
  have substituted := (Signature.Code.substitution_evaluates_iff terminal.rows baseFull.1.functional
    entries eq.result arguments observed).mpr (baseFull.2 law row)
  have lifted := substituted.map graphRows
  have same : (eq.lower C).observe (methods.operations.totalRows.output (graphRows.row row)) =
      (value.sectionValue.graph.component i).apply observed :=
    (congrArg (eq.lower C).observe (graphRows.output row)).trans
      ((eq.lower C).observe_map value.sectionValue.graph (terminal.rows.output row))
  change DemandTerm.Eval methods.operations.totalRows (env.map value.sectionValue.graph)
    ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe (methods.operations.totalRows.output (graphRows.row row)))
  exact same.symm ▸ lifted

end Methods

end NatCubical.Glue.Sections.SignatureDynamicDisplayedElimination
