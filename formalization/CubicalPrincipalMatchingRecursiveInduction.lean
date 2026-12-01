import CubicalPrincipalMatchingRecursiveTheory
import CubicalPrincipalMatchingDisplayedInduction

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace ConstructorTree

variable {X Y : Diagram.{m,m,m} J}
  {first : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X}
  {next : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {morphism : DiagramMap X Y} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env X}

/-- A row-preserving map carries the actual marked recursion, including each
chosen branch, to the image of its original result. -/
theorem Evaluates.map {i d} {tree : ConstructorTree R Γ i d} {mark : tree.Mark}
    {value : (X.carrier i).At d} (evaluated : tree.Evaluates first mark env value)
    (rows : DemandInterpretation.Map first next morphism)
    (functionalFirst : LedgerIteration.TargetEvaluation.Functional first)
    (functionalNext : LedgerIteration.TargetEvaluation.Functional next) :
    tree.Evaluates next mark (env.map morphism) ((morphism.component i).apply value) := by
  apply (tree.evaluates_iff_compiled next functionalNext mark _ _).mpr
  obtain ⟨core, checks⟩ := (tree.evaluates_iff_compiled first functionalFirst mark env value).mp evaluated
  exact ⟨core.map rows, fun site => DemandTest.holds_map rows (checks site)⟩

end ConstructorTree

namespace ConstructorCharts.RecursiveTheory

variable (theory : RecursiveTheory R) (seed : LedgerIteration.State R)

/-- Methods satisfying the original recursive equations define a displayed
algebra for the actual compiled canonical source. -/
def displayedAlgebra (motive : SplitMotive (CanonicalDisplayed.canonical theory.compile seed))
    (methods : DisplayedMethods motive (theory.compile.canonicalRecords seed))
    (full : LedgerIteration.FullTarget methods.totalRows seed.live.templates)
    (laws : theory.Models methods.totalRows) (liftSeed : LedgerIteration.SoundStage seed methods.totalRows)
    (seedOver : ∀ i d (value : (seed.carrier.carrier i).At d),
      (motive.projection.component i).apply ((liftSeed.map.component i).apply value) =
        ((theory.compile.canonicalSeed seed).map.component i).apply value) :
    CanonicalDisplayed.Algebra theory.compile seed where
  motive := motive
  methods := methods
  full := full
  laws := (theory.guarded_models_iff methods.totalRows full.functional).mpr laws
  liftSeed := liftSeed
  seedOver := seedOver

end ConstructorCharts.RecursiveTheory

namespace CanonicalDisplayed.Algebra

variable {theory : ConstructorCharts.Theory R} {seed : LedgerIteration.State R}
  (display : Algebra theory seed) {Γ : DemandScope.{m,m,m} J}

/-- The section executes exactly the same marked recursive computation in
the displayed fibre of its actual base value. Projection reflects it back. -/
theorem section_evaluates_tree_iff {i d} (tree : ConstructorTree R Γ i d) (mark : tree.Mark)
    (env : Γ.Env (canonical theory seed)) (value : ((canonical theory seed).carrier i).At d) :
    tree.Evaluates (theory.canonicalRecords seed) mark env value ↔
      tree.Evaluates display.methods.totalRows mark (env.map display.sectionMap) ⟨value, display.liftValue value⟩ := by
  have baseFunctional : LedgerIteration.TargetEvaluation.Functional (theory.canonicalRecords seed) :=
    (theory.canonical_full seed).functional
  constructor
  · intro evaluated
    have moved := evaluated.map display.sectionRows baseFunctional display.full.functional
    rwa [display.section_pair value] at moved
  · intro evaluated
    have moved := evaluated.map display.methods.projectRows display.full.functional baseFunctional
    have over : (env.map display.sectionMap).map display.motive.projection = env :=
      funext fun name => display.projects_value (env name)
    rw [over] at moved
    exact moved

end CanonicalDisplayed.Algebra

end NatCubical.Glue.Sections.PrincipalMatching
