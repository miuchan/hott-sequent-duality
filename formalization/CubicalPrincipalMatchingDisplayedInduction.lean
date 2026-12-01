import CubicalPrincipalMatchingCanonicalTheory

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- A split displayed family at every sort, with compatible lifts of the
    named structural projection arrows. -/
structure SplitMotive (X : Diagram.{m,m,m} J) where
  family : ∀ i, Displayed.{m,m} (X.carrier i)
  lift : ∀ {i k d} (f : J.Hom i k) {base : (X.carrier i).At d},
    (family i).fibre base → (family k).fibre ((X.arrow f).apply base)
  natural : ∀ {i k d e} (f : J.Hom i k) {base : (X.carrier i).At d}
    (value : (family i).fibre base) (sub : CubeSub d e),
    HEq ((family k).restrict (lift f value) sub) (lift f ((family i).restrict value sub))
  identity : ∀ {i d} {base : (X.carrier i).At d} (value : (family i).fibre base),
    HEq (lift (J.id i) value) value
  compose : ∀ {i k l d} (first : J.Hom i k) (next : J.Hom k l)
    {base : (X.carrier i).At d} (value : (family i).fibre base),
    HEq (lift next (lift first value)) (lift (J.thenDo first next) value)

namespace SplitMotive

variable {X : Diagram.{m,m,m} J} (motive : SplitMotive X)

def totalArrow {i k : J.Obj} (f : J.Hom i k) : Map (motive.family i).total (motive.family k).total where
  apply point := ⟨(X.arrow f).apply point.1, motive.lift f point.2⟩
  natural point sub := Sigma.ext ((X.arrow f).natural point.1 sub) (motive.natural f point.2 sub)

def total : Diagram.{m,m,m} J where
  carrier i := (motive.family i).total
  arrow := motive.totalArrow
  identity point := Sigma.ext (X.identity point.1) (motive.identity point.2)
  compose first next point := Sigma.ext (X.compose first next point.1) (motive.compose first next point.2)

def projection : DiagramMap motive.total X where
  component i := (motive.family i).projection
  commutes _ _ := rfl

end SplitMotive

structure SplitSection {X : Diagram.{m,m,m} J} (motive : SplitMotive X) where
  value : ∀ {i d} (point : (X.carrier i).At d), (motive.family i).fibre point
  restriction : ∀ {i d e} (point : (X.carrier i).At d) (sub : CubeSub d e),
    HEq ((motive.family i).restrict (value point) sub) (value ((X.carrier i).restrict point sub))
  projection : ∀ {i k d} (arrow : J.Hom i k) (point : (X.carrier i).At d),
    HEq (motive.lift arrow (value point)) (value ((X.arrow arrow).apply point))

/-- A displayed method is defined on the admitted lifted arguments of an
    actual assigned base row. Total-domain tests may examine those lifts. -/
structure DisplayedMethods {X : Diagram.{m,m,m} J} (motive : SplitMotive X)
    (base : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X) where
  admissible : ∀ {op} (row : base.Row op),
    (∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input row slot)) → Prop
  method : ∀ {op} (row : base.Row op)
    (inputs : ∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input row slot)),
    admissible row inputs → (motive.family (R.outputSort op)).fibre (base.output row)

namespace DisplayedMethods

variable {X : Diagram.{m,m,m} J} {motive : SplitMotive X}
  {base : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X}
  (methods : DisplayedMethods motive base)

structure LiftedRow (op : R.Operation) where
  baseRow : base.Row op
  arguments : ∀ slot, (motive.family (R.inputSort op slot)).fibre (base.input baseRow slot)
  admitted : methods.admissible baseRow arguments

def totalRows : DemandInterpretation R motive.total where
  Row := methods.LiftedRow
  input {_} row slot := ⟨base.input row.baseRow slot, row.arguments slot⟩
  output {_} row := ⟨base.output row.baseRow, methods.method row.baseRow row.arguments row.admitted⟩

def projectRows : DemandInterpretation.Map methods.totalRows base motive.projection where
  row value := value.baseRow
  input _ _ := rfl
  output _ := rfl

end DisplayedMethods
namespace CanonicalDisplayed

open ConstructorCharts

variable (theory : Theory R) (seed : LedgerIteration.State R)

noncomputable abbrev canonical := (theory.canonicalChain seed).colimit

/-- A compatible displayed total model and a specified lift of the original seed. -/
structure Algebra where
  motive : SplitMotive (canonical theory seed)
  methods : DisplayedMethods motive (theory.canonicalRecords seed)
  full : LedgerIteration.FullTarget methods.totalRows seed.live.templates
  laws : theory.withDefinedPremises.Models methods.totalRows
  liftSeed : LedgerIteration.SoundStage seed methods.totalRows
  seedOver : ∀ i d (value : (seed.carrier.carrier i).At d),
    (motive.projection.component i).apply ((liftSeed.map.component i).apply value) =
      ((theory.canonicalSeed seed).map.component i).apply value

namespace Algebra

variable {theory seed} (display : Algebra theory seed)

theorem policy : ScheduledTarget.SoundPolicy (theory.index seed) seed theory.charts display.methods.totalRows := by
  rw [← theory.withDefinedPremises_charts]
  exact theory.withDefinedPremises.soundPolicy _ seed display.laws display.full.functional

noncomputable def sectionMap : DiagramMap (canonical theory seed) display.motive.total :=
  ScheduledTarget.targetFactor (theory.index seed) seed theory.charts (theory.start seed) display.methods.totalRows
    (theory.least seed) display.full display.liftSeed display.policy

noncomputable def sectionRows :
    DemandInterpretation.Map (theory.canonicalRecords seed) display.methods.totalRows display.sectionMap :=
  ScheduledTarget.targetFactorRows (theory.index seed) seed theory.charts (theory.start seed) display.methods.totalRows
    (theory.least seed) display.full display.liftSeed display.policy

private def identityDiagram (X : Diagram.{m,m,m} J) : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

private def identityRows {X : Diagram.{m,m,m} J}
    (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X) : DemandInterpretation.Map model model (identityDiagram X) where
  row row := row
  input _ _ := rfl
  output _ := rfl

theorem root_over {i d} (value : (((theory.canonicalChain seed).stage (theory.start seed)).carrier i).At d) :
    (display.motive.projection.component i).apply
      (((ScheduledTarget.rootMap (theory.index seed) seed theory.charts (theory.start seed) display.methods.totalRows
        (theory.least seed) display.full display.liftSeed).map.component i).apply value) =
          (((theory.canonicalChain seed).inclusion (theory.start seed)).component i).apply value := by
  let e := ScheduledTarget.initial_state (theory.index seed) seed theory.charts (theory.start seed) (theory.least seed)
  let original := ((ScheduledTarget.castMap e).component i).apply value
  exact (congrArg (display.motive.projection.component i).apply
    (ScheduledTarget.cast_back_value e (display.liftSeed.prepared display.full) value)).trans
      ((display.seedOver i d original).trans
        (ScheduledTarget.castSound_value e (theory.canonicalStageSound seed (theory.start seed)) value))

/-- The relative factor of the displayed totalization is a section. -/
theorem projects :
    ScheduledTarget.composeMap display.sectionMap display.motive.projection =
      identityDiagram (canonical theory seed) := by
  apply ScheduledTarget.unique_at_limit (theory.index seed) seed theory.charts (theory.start seed)
    (theory.canonicalRecords seed) (theory.least seed) (theory.canonical_full seed).functional
    (ScheduledTarget.composeMap display.sectionMap display.motive.projection)
    (identityDiagram (canonical theory seed))
    (ScheduledTarget.composeRows display.sectionRows display.methods.projectRows)
    (identityRows (theory.canonicalRecords seed))
  intro i d value
  exact (congrArg (display.motive.projection.component i).apply (ScheduledTarget.targetFactor_on_seed
    (theory.index seed) seed theory.charts (theory.start seed) display.methods.totalRows (theory.least seed)
    display.full display.liftSeed display.policy value)).trans (display.root_over value)

theorem projects_value {i d} (value : ((canonical theory seed).carrier i).At d) :
    (display.motive.projection.component i).apply ((display.sectionMap.component i).apply value) = value :=
  congrArg (fun (map : DiagramMap (canonical theory seed) (canonical theory seed)) => (map.component i).apply value)
    display.projects

theorem seed_computation {i d} (value : (seed.carrier.carrier i).At d) :
    (display.sectionMap.component i).apply (((theory.canonicalSeed seed).map.component i).apply value) =
      (display.liftSeed.map.component i).apply value := by
  let e := ScheduledTarget.initial_state (theory.index seed) seed theory.charts (theory.start seed) (theory.least seed)
  let atLeast := ((ScheduledTarget.castMap e.symm).component i).apply value
  exact (congrArg (display.sectionMap.component i).apply
    (ScheduledTarget.cast_back_value e.symm (theory.canonicalStageSound seed (theory.start seed)) value)).trans
      ((ScheduledTarget.targetFactor_on_seed (theory.index seed) seed theory.charts (theory.start seed)
        display.methods.totalRows (theory.least seed) display.full display.liftSeed display.policy atLeast).trans
          (ScheduledTarget.castSound_value e.symm (display.liftSeed.prepared display.full) value))

/-- Agreement on the original seed suffices for uniqueness of the section. -/
theorem section_unique (candidate : DiagramMap (canonical theory seed) display.motive.total)
    (rows : DemandInterpretation.Map (theory.canonicalRecords seed) display.methods.totalRows candidate)
    (onSeed : ∀ i d (value : (seed.carrier.carrier i).At d),
      (candidate.component i).apply (((theory.canonicalSeed seed).map.component i).apply value) =
        (display.liftSeed.map.component i).apply value) : candidate = display.sectionMap := by
  apply ScheduledTarget.unique_at_limit (theory.index seed) seed theory.charts (theory.start seed)
    display.methods.totalRows (theory.least seed) display.full.functional candidate display.sectionMap rows display.sectionRows
  intro i d value
  let e := ScheduledTarget.initial_state (theory.index seed) seed theory.charts (theory.start seed) (theory.least seed)
  let original := ((ScheduledTarget.castMap e).component i).apply value
  have same := ScheduledTarget.castSound_value e (theory.canonicalStageSound seed (theory.start seed)) value
  exact (congrArg (candidate.component i).apply same.symm).trans
    ((onSeed i d original).trans ((display.seed_computation original).symm.trans
      (congrArg (display.sectionMap.component i).apply same)))

private theorem paired_fibre {B : Type m} {F : B → Type m} (pair : Sigma F) {value : B}
    (same : pair.1 = value) :
    pair = ⟨value, cast (congrArg F same) pair.2⟩ := by
  cases same
  cases pair
  rfl

/-- The dependent value is in the fibre over the input itself. -/
noncomputable def liftValue {i d} (value : ((canonical theory seed).carrier i).At d) :
    (display.motive.family i).fibre value :=
  cast (congrArg (display.motive.family i).fibre (display.projects_value value))
    ((display.sectionMap.component i).apply value).2

theorem section_pair {i d} (value : ((canonical theory seed).carrier i).At d) :
    (display.sectionMap.component i).apply value = ⟨value, display.liftValue value⟩ :=
  paired_fibre ((display.sectionMap.component i).apply value) (display.projects_value value)

theorem lift_restrict {i d e} (value : ((canonical theory seed).carrier i).At d) (sub : CubeSub d e) :
    HEq ((display.motive.family i).restrict (display.liftValue value) sub)
      (display.liftValue (((canonical theory seed).carrier i).restrict value sub)) := by
  let carrier := (canonical theory seed).carrier i
  have pairEq :
      (⟨carrier.restrict value sub, (display.motive.family i).restrict (display.liftValue value) sub⟩ :
        (display.motive.total.carrier i).At e) =
      ⟨carrier.restrict value sub, display.liftValue (carrier.restrict value sub)⟩ :=
    (congrArg (fun pair => (display.motive.total.carrier i).restrict pair sub) (display.section_pair value)).symm.trans
      (((display.sectionMap.component i).natural value sub).trans (display.section_pair (carrier.restrict value sub)))
  exact (Sigma.mk.inj pairEq).2

theorem lift_projection {i k d} (arrow : J.Hom i k) (value : ((canonical theory seed).carrier i).At d) :
    HEq (display.motive.lift arrow (display.liftValue value))
      (display.liftValue (((canonical theory seed).arrow arrow).apply value)) := by
  let next := ((canonical theory seed).arrow arrow).apply value
  have pairEq : (⟨next, display.motive.lift arrow (display.liftValue value)⟩ :
        (display.motive.total.carrier k).At d) =
      ⟨next, display.liftValue next⟩ :=
    (congrArg (display.motive.total.arrow arrow).apply (display.section_pair value)).symm.trans
      ((display.sectionMap.commutes arrow value).trans (display.section_pair next))
  exact (Sigma.mk.inj pairEq).2

noncomputable def liftedInputs {op} (row : (theory.canonicalRecords seed).Row op) :
    ∀ slot, (display.motive.family (R.inputSort op slot)).fibre ((theory.canonicalRecords seed).input row slot) :=
  fun slot => display.liftValue ((theory.canonicalRecords seed).input row slot)

/-- Any admitted displayed method on the section inputs gives its literal
    output. Its witness row can differ from the row chosen by the factor. -/
theorem computes_on_row {op} (row : (theory.canonicalRecords seed).Row op)
    (admitted : display.methods.admissible row (display.liftedInputs row)) :
    display.liftValue ((theory.canonicalRecords seed).output row) =
      display.methods.method row (display.liftedInputs row) admitted := by
  let chosen := display.sectionRows.row row
  let expected : display.methods.totalRows.Row op := ⟨row, display.liftedInputs row, admitted⟩
  have sameInputs : ∀ slot, display.methods.totalRows.input chosen slot =
      display.methods.totalRows.input expected slot := by
    intro slot
    exact (display.sectionRows.input row slot).trans
      (display.section_pair ((theory.canonicalRecords seed).input row slot))
  have sameOutput := display.full.functional chosen expected sameInputs
  have pairEq : (⟨(theory.canonicalRecords seed).output row,
        display.liftValue ((theory.canonicalRecords seed).output row)⟩ :
        (display.motive.total.carrier (R.outputSort op)).At (R.outputCube op)) =
      ⟨(theory.canonicalRecords seed).output row, display.methods.method row (display.liftedInputs row) admitted⟩ :=
    (display.section_pair ((theory.canonicalRecords seed).output row)).symm.trans
      ((display.sectionRows.output row).symm.trans sameOutput)
  exact eq_of_heq (Sigma.mk.inj pairEq).2

theorem fibre_seed_computation {i d} (value : (seed.carrier.carrier i).At d) :
    HEq (display.liftValue (((theory.canonicalSeed seed).map.component i).apply value))
      ((display.liftSeed.map.component i).apply value).2 := by
  have pairEq := (display.section_pair (((theory.canonicalSeed seed).map.component i).apply value)).symm.trans
    (display.seed_computation value)
  exact (Sigma.mk.inj pairEq).2

/-- The actual dependent section for any compatible split displayed model. -/
noncomputable def inductionSection : SplitSection display.motive where
  value point := display.liftValue point
  restriction point sub := display.lift_restrict point sub
  projection arrow point := display.lift_projection arrow point

theorem section_evaluates {scope : DemandScope.{m,m,m} J} {env : scope.Env (canonical theory seed)}
    {i d} {term : DemandTerm R scope i d} {value : ((canonical theory seed).carrier i).At d}
    (evaluation : DemandTerm.Eval (theory.canonicalRecords seed) env term value) :
    DemandTerm.Eval display.methods.totalRows (env.map display.sectionMap) term
      ((display.sectionMap.component i).apply value) :=
  evaluation.map display.sectionRows

theorem section_preserves_test {scope : DemandScope.{m,m,m} J}
    {env : scope.Env (canonical theory seed)} {test : DemandTest R scope}
    (holds : test.Holds (theory.canonicalRecords seed) env) :
    test.Holds display.methods.totalRows (env.map display.sectionMap) :=
  DemandTest.holds_map display.sectionRows holds

theorem section_functorial {next : Algebra theory seed}
    (map : DiagramMap display.motive.total next.motive.total)
    (preserves : DemandInterpretation.Map display.methods.totalRows next.methods.totalRows map)
    (onSeed : ∀ i d (point : (seed.carrier.carrier i).At d),
      (map.component i).apply ((display.liftSeed.map.component i).apply point) =
        (next.liftSeed.map.component i).apply point) :
    ScheduledTarget.composeMap display.sectionMap map = next.sectionMap := by
  apply next.section_unique _ (ScheduledTarget.composeRows display.sectionRows preserves)
  intro i d point
  exact (congrArg (map.component i).apply (display.seed_computation point)).trans (onSeed i d point)

end Algebra
end CanonicalDisplayed
end NatCubical.Glue.Sections.PrincipalMatching
