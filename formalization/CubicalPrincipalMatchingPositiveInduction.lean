import CubicalPrincipalMatchingDisplayedInduction
import CubicalPrincipalMatchingLexicalCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace PositiveExpr.Eval

variable {X Y : Diagram.{m,m,m} J}
  {first : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X}
  {next : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {morphism : DiagramMap X Y} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env X}

/-- Row-preserving maps transport the strict surface evaluation,
including the tests that keep erased lets defined. -/
theorem map {i d} {term : PositiveExpr R Γ i d} {value : (X.carrier i).At d}
    (evaluation : Eval first env term value) (rows : DemandInterpretation.Map first next morphism)
    (functionalFirst : LedgerIteration.TargetEvaluation.Functional first)
    (functionalNext : LedgerIteration.TargetEvaluation.Functional next) :
    Eval next (env.map morphism) term ((morphism.component i).apply value) := by
  apply (PositiveExpr.eval_iff_checks functionalNext term _).mpr
  exact ⟨evaluation.compile.map rows, fun site =>
    DemandTest.holds_map rows (evaluation.holds_checks functionalFirst site)⟩

end PositiveExpr.Eval

namespace ConstructorCharts.PositiveTheory

variable (theory : PositiveTheory R) (seed : LedgerIteration.State R)

/-- A compatible model of the original surface equations determines
the displayed algebra to which the section construction applies. -/
def displayedAlgebra (licensed : theory.Licensed seed.live.templates)
    (motive : SplitMotive (CanonicalDisplayed.canonical theory.compile seed))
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
  laws := by
    have compiled : theory.compile.Models methods.totalRows := (theory.models_iff licensed full).mpr laws
    intro i d rule env premises
    exact compiled rule env (fun position => premises (.inl position))
  liftSeed := liftSeed
  seedOver := seedOver

end ConstructorCharts.PositiveTheory

namespace CanonicalDisplayed.Algebra

variable {theory : ConstructorCharts.Theory R} {seed : LedgerIteration.State R}
  (display : Algebra theory seed)

theorem section_evaluates_surface {Γ : DemandScope.{m,m,m} J}
    {env : Γ.Env (canonical theory seed)} {i d} {term : PositiveExpr R Γ i d}
    {value : ((canonical theory seed).carrier i).At d}
    (evaluation : PositiveExpr.Eval (theory.canonicalRecords seed) env term value) :
    PositiveExpr.Eval display.methods.totalRows (env.map display.sectionMap) term
      ((display.sectionMap.component i).apply value) :=
  evaluation.map display.sectionRows (theory.canonical_full seed).functional display.full.functional

theorem section_preserves_surface_test {Γ : DemandScope.{m,m,m} J}
    {env : Γ.Env (canonical theory seed)} {test : PositiveTest R Γ}
    (holds : test.Holds (theory.canonicalRecords seed) env) :
    test.Holds display.methods.totalRows (env.map display.sectionMap) := by
  apply (PositiveTest.holds_iff_checks display.methods.totalRows (env.map display.sectionMap)
    display.full.functional test).mpr
  intro site
  have tested := (PositiveTest.holds_iff_checks (theory.canonicalRecords seed) env
    (theory.canonical_full seed).functional test).mp holds
  exact display.section_preserves_test (tested site)

end CanonicalDisplayed.Algebra
end NatCubical.Glue.Sections.PrincipalMatching
