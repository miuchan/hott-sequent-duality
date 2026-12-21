import CubicalPrincipalMatchingLicensedRecursion

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

open BoundSides (CubeSub)

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- A projected boundary or index equation of a constructor. The right
    program uses the whole operation profile, with each result sort retained. -/
structure ObservedEquation (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (i : J.Obj) (d : Nat) where
  operation : R.Operation
  face : CubeSub (R.outputCube operation) d
  project : J.Hom (R.outputSort operation) i
  Premise : Type m
  test : Premise → PositiveTest R (R.scopeOf operation)
  program : ConstructorTree R (R.scopeOf operation) i d

namespace ObservedEquation

variable {i d} (law : ObservedEquation R i d)
  (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)

def arguments : DemandSubstitution R (R.scopeOf law.operation) (R.scopeOf law.operation) :=
  fun slot => .var slot

def application : DemandTerm R (R.scopeOf law.operation) (R.outputSort law.operation) (R.outputCube law.operation) :=
  .call law.operation law.arguments

def observation : DemandTerm R (R.scopeOf law.operation) i d :=
  .project law.project (.restrict law.face law.application)

def Guard := Sum (templates.Index law.operation) ((p : law.Premise) × (law.test p).Checks)

def guard : law.Guard templates → DemandTest R (R.scopeOf law.operation)
  | .inl check => templates.test law.operation check
  | .inr ⟨p, site⟩ => (law.test p).check site

def Written (test : DemandTest R (R.scopeOf law.operation)) : Prop :=
  ∃ guard, law.guard templates guard = test

def Licensed : Prop :=
  law.program.Licensed templates (law.Written templates)

def compile (mark : law.program.Mark) : Declaration R i d where
  scope := R.scopeOf law.operation
  Premise := Sum (law.Guard templates) (law.program.CompilerChecks mark)
  test
    | .inl part => law.guard templates part
    | .inr site => law.program.compilerCheck mark site
  left := law.observation
  right := (law.program.core mark).compile

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def observe (value : (Y.carrier (R.outputSort law.operation)).At (R.outputCube law.operation)) :
    (Y.carrier i).At d :=
  (Y.arrow law.project).apply ((Y.carrier (R.outputSort law.operation)).restrict value law.face)

/-- Further signed restriction and sort projection compose on the
    observation itself, with the original output sort kept throughout. -/
theorem observe_compose {k e} (sub : CubeSub d e) (project : J.Hom i k)
    (value : (Y.carrier (R.outputSort law.operation)).At (R.outputCube law.operation)) :
    (Y.arrow project).apply ((Y.carrier i).restrict (law.observe value) sub) =
      (Y.arrow (J.thenDo law.project project)).apply
        ((Y.carrier (R.outputSort law.operation)).restrict value (law.face.thenDo sub)) := by
  unfold observe
  rw [(Y.arrow law.project).natural, (Y.carrier (R.outputSort law.operation)).compose, Y.compose]

theorem observe_map {X : Diagram.{m,m,m} J} (map : DiagramMap X Y)
    (value : (X.carrier (R.outputSort law.operation)).At (R.outputCube law.operation)) :
    law.observe ((map.component (R.outputSort law.operation)).apply value) =
      (map.component i).apply (law.observe value) := by
  unfold observe
  rw [(map.component _).natural, map.commutes]

def inputs (row : records.Row law.operation) : (R.scopeOf law.operation).Env Y :=
  fun slot => records.input row slot

def Domain (env : (R.scopeOf law.operation).Env Y) : Prop :=
  ∀ check, (templates.test law.operation check).Holds records env

def Active (env : (R.scopeOf law.operation).Env Y) : Prop :=
  law.Domain templates records env ∧ ∀ premise, (law.test premise).Holds records env

theorem active_iff_guards (functional : LedgerIteration.TargetEvaluation.Functional records)
    (env : (R.scopeOf law.operation).Env Y) :
    law.Active templates records env ↔ ∀ entry, (law.guard templates entry).Holds records env := by
  constructor
  · rintro ⟨domain, written⟩ (check | ⟨p, site⟩)
    · exact domain check
    · exact (PositiveTest.holds_iff_checks records env functional (law.test p)).mp (written p) site
  · intro holds
    refine ⟨fun check => holds (.inl check), fun p => ?_⟩
    exact (PositiveTest.holds_iff_checks records env functional (law.test p)).mpr (fun site => holds (.inr ⟨p, site⟩))

theorem trace_iff (functional : LedgerIteration.TargetEvaluation.Functional records)
    (mark : law.program.Mark) (env : (R.scopeOf law.operation).Env Y) (value : (Y.carrier i).At d) :
    ((∀ premise, ((law.compile templates mark).test premise).Holds records env) ∧
      DemandTerm.Eval records env (law.compile templates mark).right value) ↔
    law.Active templates records env ∧ law.program.Evaluates records mark env value := by
  constructor
  · rintro ⟨premises, evaluated⟩
    exact ⟨(law.active_iff_guards templates records functional env).mpr (fun entry => premises (.inl entry)),
      (law.program.evaluates_iff_compiled records functional mark env value).mpr
        ⟨evaluated, fun site => premises (.inr site)⟩⟩
  · rintro ⟨active, computed⟩
    obtain ⟨evaluated, checks⟩ := (law.program.evaluates_iff_compiled records functional mark env value).mp computed
    refine ⟨?_, evaluated⟩
    rintro (entry | site)
    · exact (law.active_iff_guards templates records functional env).mp active entry
    · exact checks site

theorem observes_exact_row (env : (R.scopeOf law.operation).Env Y) (row : records.Row law.operation)
    (matchesInput : ∀ slot, records.input row slot = env slot) :
    DemandTerm.Eval records env law.observation (law.observe (records.output row)) := by
  refine .project law.project (.restrict law.face (.call law.arguments row fun slot => ?_))
  exact (matchesInput slot).symm ▸ DemandTerm.Eval.var (records := records)
    (scope := R.scopeOf law.operation) (env := env) slot

theorem domain_iff (full : LedgerIteration.FullTarget records templates) (env : (R.scopeOf law.operation).Env Y) :
    law.Domain templates records env ↔ ∃ row : records.Row law.operation, ∀ slot, records.input row slot = env slot :=
  (full.admits_inputs_iff law.operation env).symm

theorem Licensed.evaluate (licensed : law.Licensed templates) (full : LedgerIteration.FullTarget records templates)
    (env : (R.scopeOf law.operation).Env Y) (active : law.Active templates records env) :
    ∃ mark value, law.program.Evaluates records mark env value :=
  ConstructorTree.Licensed.evaluate licensed full env (by
    rintro test ⟨guard, rfl⟩
    exact (law.active_iff_guards templates records full.functional env).mp active guard)

end ObservedEquation

/-- A simultaneous presentation puts equations at their actual result sorts
    in a single theory, with no designated root or fixed sort ordering. -/
structure MultiSortedBoundaries (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Law : J.Obj → Nat → Type m
  equation : ∀ {i d}, Law i d → ObservedEquation R i d

namespace MultiSortedBoundaries

variable (presentation : MultiSortedBoundaries R) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)

def compile : Theory R where
  Rule i d := (rule : presentation.Law i d) × (presentation.equation rule).program.Mark
  declare rule := (presentation.equation rule.1).compile templates rule.2

def Licensed : Prop :=
  ∀ {i d} (rule : presentation.Law i d), (presentation.equation rule).Licensed templates

section Model

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def GuardedComputes : Prop :=
  ∀ {i d} (rule : presentation.Law i d),
    let law := presentation.equation rule
    ∀ env : (R.scopeOf law.operation).Env Y, law.Active templates records env →
      ∀ (mark : law.program.Mark) {left right},
        DemandTerm.Eval records env law.observation left →
        law.program.Evaluates records mark env right → left = right

/-- The law holds at an actual restricted/projected result on the exact
    domain. Every successful trace computes that same result. -/
def Computes : Prop :=
  ∀ {i d} (rule : presentation.Law i d),
    let law := presentation.equation rule
    ∀ env : (R.scopeOf law.operation).Env Y, law.Active templates records env →
      ∃ value, DemandTerm.Eval records env law.observation value ∧
        (∃ mark, law.program.Evaluates records mark env value) ∧
        ∀ mark next, law.program.Evaluates records mark env next → next = value

theorem whereDefined_iff (functional : LedgerIteration.TargetEvaluation.Functional records) :
    (presentation.compile templates).WhereDefined records ↔ presentation.GuardedComputes templates records := by
  constructor
  · intro lowered i d rule law env active mark first next left right
    obtain ⟨premises, evaluated⟩ := (law.trace_iff templates records functional mark env next).mpr ⟨active, right⟩
    exact lowered ⟨rule, mark⟩ env premises left evaluated
  · intro original i d rule env premises first next left right
    let law := presentation.equation rule.1
    obtain ⟨active, evaluated⟩ := (law.trace_iff templates records functional rule.2 env next).mp ⟨premises, right⟩
    exact original rule.1 env active rule.2 left evaluated

theorem guarded_iff_computes (licensed : presentation.Licensed templates)
    (full : LedgerIteration.FullTarget records templates) :
    presentation.GuardedComputes templates records ↔ presentation.Computes templates records := by
  constructor
  · intro guarded i d rule law env active
    obtain ⟨row, inputs⟩ := (law.domain_iff templates records full env).mp active.1
    have observation := law.observes_exact_row records env row inputs
    obtain ⟨mark, _, evaluated⟩ := ObservedEquation.Licensed.evaluate law templates records (licensed rule) full env active
    have exactValue := guarded rule env active mark observation evaluated
    exact ⟨law.observe (records.output row), observation, ⟨mark, exactValue.symm ▸ evaluated⟩,
      fun mark next computed => (guarded rule env active mark observation computed).symm⟩
  · intro complete i d rule law env active mark first next left right
    obtain ⟨value, observation, _, all⟩ := complete rule env active
    exact (LedgerIteration.TargetEvaluation.unique records env full.functional law.observation left observation).trans
      (all mark next right).symm

theorem models_iff_computes (licensed : presentation.Licensed templates)
    (full : LedgerIteration.FullTarget records templates) :
    (presentation.compile templates).withDefinedPremises.Models records ↔ presentation.Computes templates records := by
  refine Iff.trans ?_ ((presentation.whereDefined_iff templates records full.functional).trans
    (presentation.guarded_iff_computes templates records licensed full))
  constructor
  · intro guarded i d rule env premises first next left right
    have guardedPremises : ∀ part, ((presentation.compile templates).withDefinedPremises.declare rule |>.test part).Holds records env := by
      rintro (written | side)
      · exact premises written
      cases side
      · exact ⟨first, left⟩
      · exact ⟨next, right⟩
    obtain ⟨value, fromFirst, fromNext⟩ := guarded rule env guardedPremises
    exact (LedgerIteration.TargetEvaluation.unique records env full.functional _ left fromFirst).trans
      (LedgerIteration.TargetEvaluation.unique records env full.functional _ fromNext right)
  · intro original
    let theory := presentation.compile templates
    apply theory.withDefinedPremises.models_of_defined (theory.withDefinedPremises_defined records)
    intro i d rule env premises first next left right
    exact original rule env (fun premise => premises (.inl premise)) left right

/-- With arbitrary eligible inputs, the protocol reads the actual value of
    a matching row, and computes the original right-side program there. -/
theorem inputs_compute (full : LedgerIteration.FullTarget records templates)
    (complete : presentation.Computes templates records)
    {i d} (rule : presentation.Law i d) :
    let law := presentation.equation rule
    ∀ env : (R.scopeOf law.operation).Env Y, law.Active templates records env →
      ∃ row : records.Row law.operation, (∀ slot, records.input row slot = env slot) ∧
        ∃ mark, law.program.Evaluates records mark env (law.observe (records.output row)) := by
  intro law env active
  obtain ⟨row, inputs⟩ := (law.domain_iff templates records full env).mp active.1
  have observation := law.observes_exact_row records env row inputs
  obtain ⟨_, reflected, ⟨mark, ran⟩, _⟩ := complete rule env active
  have same := LedgerIteration.TargetEvaluation.unique records env full.functional law.observation reflected observation
  exact ⟨row, inputs, mark, same ▸ ran⟩

/-- The protocol computes at the observation of any actual row. The
    exact operation-domain hypotheses follow from the existence of that row. -/
theorem row_computes (full : LedgerIteration.FullTarget records templates)
    (complete : presentation.Computes templates records)
    {i d} (rule : presentation.Law i d)
    (row : records.Row (presentation.equation rule).operation)
    (written : ∀ p, ((presentation.equation rule).test p).Holds records ((presentation.equation rule).inputs records row)) :
    let law := presentation.equation rule
    ∃ mark, law.program.Evaluates records mark (law.inputs records row) (law.observe (records.output row)) := by
  let law := presentation.equation rule
  let env := law.inputs records row
  have observation := law.observes_exact_row records env row (fun _ => rfl)
  obtain ⟨_, reflected, ⟨mark, ran⟩, _⟩ := complete rule env ⟨full.reverse row, written⟩
  have same := LedgerIteration.TargetEvaluation.unique records env full.functional law.observation reflected observation
  exact ⟨mark, same ▸ ran⟩

end Model

section Canonical

variable (seed : LedgerIteration.State R)

noncomputable abbrev canonicalTheory := presentation.compile seed.live.templates

noncomputable abbrev model := (presentation.canonicalTheory seed).canonicalRecords seed

theorem canonical_computes (licensed : presentation.Licensed seed.live.templates) :
    presentation.Computes seed.live.templates (presentation.model seed) :=
  (presentation.models_iff_computes seed.live.templates (presentation.model seed) licensed
      ((presentation.canonicalTheory seed).canonical_full seed)).mp
    ((presentation.canonicalTheory seed).canonical_guarded_model seed)

/-- Simultaneous strict initiality over the seed for models of the total
    surface equations. Cross-sort recursive calls use their own domains. -/
theorem canonical_relative_property {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (licensed : presentation.Licensed seed.live.templates)
    (full : LedgerIteration.FullTarget records seed.live.templates)
    (initial : LedgerIteration.SoundStage seed records)
    (complete : presentation.Computes seed.live.templates records) :
    (presentation.canonicalTheory seed).RelativeProperty seed records full initial :=
  (presentation.canonicalTheory seed).canonical_guarded_relative_property seed records full initial
    ((presentation.models_iff_computes seed.live.templates records licensed full).mpr complete)

/-- A displayed model can be checked using the total surface equations
    on its actual total diagram. -/
def displayedAlgebra (licensed : presentation.Licensed seed.live.templates)
    (motive : SplitMotive (CanonicalDisplayed.canonical (presentation.canonicalTheory seed) seed))
    (methods : DisplayedMethods motive (presentation.model seed))
    (full : LedgerIteration.FullTarget methods.totalRows seed.live.templates)
    (complete : presentation.Computes seed.live.templates methods.totalRows)
    (liftSeed : LedgerIteration.SoundStage seed methods.totalRows)
    (seedOver : ∀ i d (value : (seed.carrier.carrier i).At d),
      (motive.projection.component i).apply ((liftSeed.map.component i).apply value) =
        (((presentation.canonicalTheory seed).canonicalSeed seed).map.component i).apply value) :
    CanonicalDisplayed.Algebra (presentation.canonicalTheory seed) seed where
  motive := motive
  methods := methods
  full := full
  laws := (presentation.models_iff_computes seed.live.templates methods.totalRows licensed full).mpr complete
  liftSeed := liftSeed
  seedOver := seedOver

theorem canonical_row_computes (licensed : presentation.Licensed seed.live.templates)
    {i d} (rule : presentation.Law i d) (row : (presentation.model seed).Row (presentation.equation rule).operation)
    (written : ∀ p,
      ((presentation.equation rule).test p).Holds (presentation.model seed) ((presentation.equation rule).inputs (presentation.model seed) row)) :
    let law := presentation.equation rule
    ∃ mark, law.program.Evaluates (presentation.model seed) mark (law.inputs (presentation.model seed) row)
      (law.observe ((presentation.model seed).output row)) :=
  presentation.row_computes seed.live.templates (presentation.model seed)
    ((presentation.canonicalTheory seed).canonical_full seed) (presentation.canonical_computes seed licensed)
    rule row written

/-- The displayed section computes the original marked program at the
    observation of the actual lifted row, in its own target sort. -/
theorem section_row_computes (licensed : presentation.Licensed seed.live.templates)
    (display : CanonicalDisplayed.Algebra (presentation.canonicalTheory seed) seed)
    {i d} (rule : presentation.Law i d) (row : (presentation.model seed).Row (presentation.equation rule).operation)
    (written : ∀ p,
      ((presentation.equation rule).test p).Holds (presentation.model seed) ((presentation.equation rule).inputs (presentation.model seed) row)) :
    let law := presentation.equation rule
    let env := (law.inputs (presentation.model seed) row).map display.sectionMap
    ∃ mark, law.program.Evaluates display.methods.totalRows mark env
      (law.observe ((display.sectionMap.component (R.outputSort law.operation)).apply ((presentation.model seed).output row))) := by
  let law := presentation.equation rule
  let output := (presentation.model seed).output row
  obtain ⟨mark, computed⟩ := presentation.canonical_row_computes seed licensed rule row written
  refine ⟨mark, ?_⟩
  show law.program.Evaluates display.methods.totalRows mark ((law.inputs (presentation.model seed) row).map display.sectionMap)
    (law.observe ((display.sectionMap.component (R.outputSort law.operation)).apply output))
  rw [law.observe_map display.sectionMap output, display.section_pair]
  exact (display.section_evaluates_tree_iff law.program mark (law.inputs (presentation.model seed) row) (law.observe output)).mp computed

end Canonical

end MultiSortedBoundaries
end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
