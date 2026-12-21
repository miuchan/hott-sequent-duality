import CubicalPrincipalMatchingIndexedFamily
import CubicalPrincipalMatchingRecursiveInduction

namespace NatCubical.Glue.Sections.PrincipalMatching.IndexedFamily

open BoundSides (CubeSub)
open ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  (C : DiagramChain.{m,m,m,m} S J) {family : IndexedFamily J}

/-- A boundary chart specifies a signed restriction of a constructor and a
    recursive expression in that constructor's original argument context. -/
structure RecursiveBoundary (family : IndexedFamily J) where
  Chart : family.Address → Nat → Type m
  face : ∀ {address e}, Chart address e → CubeSub address.1 e
  Premise : ∀ {address e}, Chart address e → Type m
  test : ∀ {address e} (chart : Chart address e), Premise chart →
    PositiveTest (family.profile C) ((family.profile C).scopeOf address)
  boundary : ∀ {address e}, Chart address e →
    ConstructorTree (family.profile C) ((family.profile C).scopeOf address) family.root e

namespace RecursiveBoundary

variable {C} (shell : RecursiveBoundary C family)

def expected {address e} (chart : shell.Chart address e) :
    DemandTerm (family.profile C) ((family.profile C).scopeOf address) family.root e :=
  .restrict (shell.face chart) (family.body C address)

def declaration {address e} (chart : shell.Chart address e) (mark : (shell.boundary chart).Mark) :
    Declaration (family.profile C) family.root e where
  scope := (family.profile C).scopeOf address
  Premise := Sum ((p : shell.Premise chart) × (shell.test chart p).Checks)
    ((shell.boundary chart).CompilerChecks mark)
  test
    | .inl ⟨p, site⟩ => (shell.test chart p).check site
    | .inr site => (shell.boundary chart).compilerCheck mark site
  left := shell.expected chart
  right := ((shell.boundary chart).core mark).compile

inductive Rule (index : family.IndexProjection) : J.Obj → Nat → Type m where
  | structural {i d} : family.Clause index i d → Rule index i d
  | boundary {address e} (chart : shell.Chart address e) (mark : (shell.boundary chart).Mark) :
      Rule index family.root e

def compile (index : family.IndexProjection) : Theory (family.profile C) where
  Rule := shell.Rule index
  declare
    | .structural rule => family.declaration C index rule
    | .boundary chart mark => shell.declaration chart mark

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (family.profile C) Y)

def Active {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env Y) : Prop :=
  ∀ premise, (shell.test chart premise).Holds records env

def Models (index : family.IndexProjection) : Prop :=
  (family.theory C index).WhereDefined records ∧
    ∀ {address e} (chart : shell.Chart address e)
      (env : ((family.profile C).scopeOf address).Env Y),
      shell.Active records chart env →
      ∀ (mark : (shell.boundary chart).Mark) {left right},
        DemandTerm.Eval records env (shell.expected chart) left →
        (shell.boundary chart).Evaluates records mark env right → left = right

/-- The compiler recognizes the written guards and the actual evaluation of
    a given boundary trace at the same value. -/
theorem trace_iff (functional : LedgerIteration.TargetEvaluation.Functional records)
    {address e} (chart : shell.Chart address e) (mark : (shell.boundary chart).Mark)
    (env : ((family.profile C).scopeOf address).Env Y) (value : (Y.carrier family.root).At e) :
    ((∀ premise, ((shell.declaration chart mark).test premise).Holds records env) ∧
      DemandTerm.Eval records env (shell.declaration chart mark).right value) ↔
      shell.Active records chart env ∧ (shell.boundary chart).Evaluates records mark env value := by
  constructor
  · rintro ⟨premises, result⟩
    exact ⟨fun p => (PositiveTest.holds_iff_checks records env functional (shell.test chart p)).mpr
      (fun site => premises (Sum.inl ⟨p, site⟩)),
      ((shell.boundary chart).evaluates_iff_compiled records functional mark env value).mpr
        ⟨result, fun site => premises (Sum.inr site)⟩⟩
  · rintro ⟨active, result⟩
    obtain ⟨core, checks⟩ :=
      ((shell.boundary chart).evaluates_iff_compiled records functional mark env value).mp result
    refine ⟨?_, core⟩
    rintro (⟨p, site⟩ | site)
    · exact (PositiveTest.holds_iff_checks records env functional (shell.test chart p)).mp (active p) site
    · exact checks site

/-- The indexed uniformity laws and guarded recursive boundary equations
    are compiled together, in a single theory of the same constructors. -/
theorem models_iff (index : family.IndexProjection)
    (functional : LedgerIteration.TargetEvaluation.Functional records) :
    (shell.compile index).WhereDefined records ↔ shell.Models records index := by
  constructor
  · intro lowered
    refine ⟨?_, ?_⟩
    · intro i d rule env premises first next left right
      exact lowered (.structural rule) env premises left right
    · intro address e chart env active mark first next left right
      obtain ⟨premises, eval⟩ := (shell.trace_iff records functional chart mark env next).mpr ⟨active, right⟩
      exact lowered (.boundary chart mark) env premises left eval
  · rintro ⟨structural, boundary⟩ i d rule
    cases rule with
    | structural rule => exact structural rule
    | boundary chart mark =>
      intro env premises first next left right
      obtain ⟨active, computed⟩ := (shell.trace_iff records functional chart mark env next).mp ⟨premises, right⟩
      exact boundary chart env active mark left computed

/-- Guarding the compiled equality by definedness preserves the surface
    model condition and supplies the universal property for chart models. -/
theorem guarded_models_iff (index : family.IndexProjection)
    (functional : LedgerIteration.TargetEvaluation.Functional records) :
    (shell.compile index).withDefinedPremises.Models records ↔ shell.Models records index := by
  refine Iff.trans ?_ (shell.models_iff records index functional)
  constructor
  · intro model i d rule env premises first next left right
    have guarded : ∀ part, ((shell.compile index).withDefinedPremises.declare rule |>.test part).Holds records env := by
      rintro (written | side)
      · exact premises written
      cases side
      · exact ⟨first, left⟩
      · exact ⟨next, right⟩
    obtain ⟨common, commonLeft, commonRight⟩ := model rule env guarded
    exact (LedgerIteration.TargetEvaluation.unique records env functional _ left commonLeft).trans
      (LedgerIteration.TargetEvaluation.unique records env functional _ commonRight right)
  · intro model
    apply (shell.compile index).withDefinedPremises.models_of_defined
      ((shell.compile index).withDefinedPremises_defined records)
    intro i d rule env premises first next left right
    exact model rule env (fun part => premises (.inl part)) left right

variable (index : family.IndexProjection) (base : Diagram.{m,m,m} J)

noncomputable abbrev model :=
  (shell.compile index).canonicalRecords (family.seed C base)

noncomputable abbrev modelDiagram :=
  ((shell.compile index).canonicalChain (family.seed C base)).colimit

theorem canonical_models : shell.Models (shell.model index base) index :=
  (shell.models_iff _ index ((shell.compile index).canonical_full (family.seed C base)).functional).mp
    ((shell.compile index).canonical_where_defined (family.seed C base))

theorem canonical_relative_property (full : LedgerIteration.FullTarget records (family.templates C))
    (initial : LedgerIteration.SoundStage (family.seed C base) records)
    (model : shell.Models records index) :
    (shell.compile index).RelativeProperty (family.seed C base) records full initial :=
  (shell.compile index).canonical_guarded_relative_property (family.seed C base) records full initial
    ((shell.guarded_models_iff records index full.functional).mpr model)

/-- Displayed methods can be certified by the recursive chart equations
    in the total diagram, directly in the surface grammar. -/
def displayedAlgebra
    (motive : SplitMotive (CanonicalDisplayed.canonical (shell.compile index) (family.seed C base)))
    (methods : DisplayedMethods motive (shell.model index base))
    (full : LedgerIteration.FullTarget methods.totalRows (family.templates C))
    (laws : shell.Models methods.totalRows index)
    (liftSeed : LedgerIteration.SoundStage (family.seed C base) methods.totalRows)
    (seedOver : ∀ i d (value : (base.carrier i).At d),
      (motive.projection.component i).apply ((liftSeed.map.component i).apply value) =
        (((shell.compile index).canonicalSeed (family.seed C base)).map.component i).apply value) :
    CanonicalDisplayed.Algebra (shell.compile index) (family.seed C base) where
  motive := motive
  methods := methods
  full := full
  laws := (shell.guarded_models_iff methods.totalRows index full.functional).mpr laws
  liftSeed := liftSeed
  seedOver := seedOver

theorem existsRow (address : family.Address)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    ∃ row : (shell.model index base).Row address,
      ∀ slot, (shell.model index base).input row slot = env slot :=
  ((shell.compile index).canonical_full (family.seed C base)).eligible (op := address) env (fun impossible => PEmpty.elim impossible)

noncomputable def application (address : family.Address)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    ((shell.modelDiagram index base).carrier family.root).At address.1 :=
  (shell.model index base).output (Classical.choose (shell.existsRow index base address env))

theorem evaluates_application (address : family.Address)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    DemandTerm.Eval (shell.model index base) env (family.body C address) (shell.application index base address env) := by
  let row := Classical.choose (shell.existsRow index base address env)
  have slotsAgree := Classical.choose_spec (shell.existsRow index base address env)
  refine DemandTerm.Eval.call (family.arguments C address) row fun slot => ?_
  exact (slotsAgree slot).symm ▸ DemandTerm.Eval.var (records := shell.model index base)
    (scope := (family.profile C).scopeOf address) (env := env) slot

/-- Retain the actual evaluated argument table of a recursive application.
    Every child can itself evaluate a branch, bind a value, or apply a constructor. -/
theorem evaluates_apply_iff {Γ : DemandScope.{m,m,m} J} (address : family.Address)
    (children : ∀ slot : family.Slot address.2,
      ConstructorTree (family.profile C) Γ (family.inputSort address.2 slot) (family.inputCube address.2 slot))
    (marks : ∀ slot, (children slot).Mark) (env : Γ.Env (shell.modelDiagram index base))
    (value : ((shell.modelDiagram index base).carrier family.root).At address.1) :
    (ConstructorTree.apply (R := family.profile C) address children).Evaluates (shell.model index base) marks env value ↔
      ∃ args : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base),
        (∀ slot, (children slot).Evaluates (shell.model index base) (marks slot) env (args slot)) ∧
          shell.application index base address args = value := by
  constructor
  · rintro ⟨row, computed, same⟩
    let args : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base) :=
      fun slot => (shell.model index base).input row slot
    let chosen := Classical.choose (shell.existsRow index base address args)
    refine ⟨args, computed, ?_⟩
    have coincides := Classical.choose_spec (shell.existsRow index base address args)
    exact (((shell.compile index).canonical_full (family.seed C base)).functional chosen row coincides).trans same
  · rintro ⟨args, computed, same⟩
    let chosen := Classical.choose (shell.existsRow index base address args)
    have coincides := Classical.choose_spec (shell.existsRow index base address args)
    exact ⟨chosen, fun slot => (coincides slot).symm ▸ computed slot, same⟩

noncomputable def routedInputs (address : family.Address) {e} (sub : CubeSub address.1 e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    ((family.profile C).scopeOf (family.reindex address sub)).Env (shell.modelDiagram index base) :=
  fun slot => TableExpr.evaluate (shell.modelDiagram index base) env (family.reindexSlot address.2 sub slot)

theorem evaluates_routed (address : family.Address) {e} (sub : CubeSub address.1 e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    DemandTerm.Eval (shell.model index base) env
      (DemandTerm.call (R := family.profile C) (family.reindex address sub) (family.reindexedTerms C address sub))
      (shell.application index base (family.reindex address sub) (shell.routedInputs index base address sub env)) := by
  exact (shell.evaluates_application index base (family.reindex address sub)
    (shell.routedInputs index base address sub env)).substitutePositive
      (entries := family.reindexedTerms C address sub)
      (fun slot => table_eval (shell.model index base) env (family.reindexSlot address.2 sub slot))

/-- The joined theory still evaluates restrictions by routing every actual
    argument and restricting the generalized external parameter. -/
theorem application_natural (address : family.Address) {e} (sub : CubeSub address.1 e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    ((shell.modelDiagram index base).carrier family.root).restrict
      (shell.application index base address env) sub =
    shell.application index base (family.reindex address sub) (shell.routedInputs index base address sub env) :=
  (shell.canonical_models index base).1 (.uniform address sub) env (fun impossible => PEmpty.elim impossible)
    (.restrict sub (shell.evaluates_application index base address env))
    (shell.evaluates_routed index base address sub env)

theorem application_index (address : family.Address)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base)) :
    ((shell.modelDiagram index base).arrow index.project).apply (shell.application index base address env) =
      TableExpr.evaluate (shell.modelDiagram index base) env (index.index address) :=
  (shell.canonical_models index base).1 (.outputIndex address) env (fun impossible => PEmpty.elim impossible)
    (.project index.project (shell.evaluates_application index base address env))
    (table_eval (scope := (family.profile C).scopeOf address) (shell.model index base) env (index.index address))

/-- A computed recursive boundary evaluates to the restricted actual
    constructor application in the canonical model. -/
theorem application_boundary {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env)
    (mark : (shell.boundary chart).Mark) {value}
    (evaluated : (shell.boundary chart).Evaluates (shell.model index base) mark env value) :
    ((shell.modelDiagram index base).carrier family.root).restrict
      (shell.application index base address env) (shell.face chart) = value :=
  (shell.canonical_models index base).2 chart env active mark
    (.restrict (shell.face chart) (shell.evaluates_application index base address env)) evaluated

/-- The restricted program result computes the generated constructor at
    every signed refinement, using the composed routing table for its inputs. -/
theorem boundary_reindexed {address e f} (chart : shell.Chart address e) (sub : CubeSub e f)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env)
    (mark : (shell.boundary chart).Mark) {value}
    (evaluated : (shell.boundary chart).Evaluates (shell.model index base) mark env value) :
    ((shell.modelDiagram index base).carrier family.root).restrict value sub =
      shell.application index base (family.reindex address ((shell.face chart).thenDo sub))
        (shell.routedInputs index base address ((shell.face chart).thenDo sub) env) := by
  let carrier := (shell.modelDiagram index base).carrier family.root
  let valueAtAddress := shell.application index base address env
  have onFace : carrier.restrict valueAtAddress (shell.face chart) = value :=
    shell.application_boundary index base chart env active mark evaluated
  exact (congrArg (fun result => carrier.restrict result sub) onFace.symm).trans
    ((carrier.compose valueAtAddress (shell.face chart) sub).trans
      (shell.application_natural index base address ((shell.face chart).thenDo sub) env))

/-- Two executable boundary charts agree on every common signed refinement
    of their requested restrictions. This includes refinements of distinct
    dimensions and substitutions equal in the dimension algebra. -/
theorem boundary_overlap {address e f g} (first : shell.Chart address e) (next : shell.Chart address f)
    (firstSub : CubeSub e g) (nextSub : CubeSub f g)
    (same : CubeEquivalent ((shell.face first).thenDo firstSub) ((shell.face next).thenDo nextSub))
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (activeFirst : shell.Active (shell.model index base) first env)
    (activeNext : shell.Active (shell.model index base) next env)
    (markFirst : (shell.boundary first).Mark) (markNext : (shell.boundary next).Mark) {left right}
    (evaluatedFirst : (shell.boundary first).Evaluates (shell.model index base) markFirst env left)
    (evaluatedNext : (shell.boundary next).Evaluates (shell.model index base) markNext env right) :
    ((shell.modelDiagram index base).carrier family.root).restrict left firstSub =
      ((shell.modelDiagram index base).carrier family.root).restrict right nextSub := by
  let carrier := (shell.modelDiagram index base).carrier family.root
  let value := shell.application index base address env
  calc
    carrier.restrict left firstSub =
        carrier.restrict (carrier.restrict value (shell.face first)) firstSub :=
      congrArg (fun result => carrier.restrict result firstSub)
        (shell.application_boundary index base first env activeFirst markFirst evaluatedFirst).symm
    _ = carrier.restrict value ((shell.face first).thenDo firstSub) := carrier.compose value _ _
    _ = carrier.restrict value ((shell.face next).thenDo nextSub) := carrier.congruent value same
    _ = carrier.restrict (carrier.restrict value (shell.face next)) nextSub := (carrier.compose value _ _).symm
    _ = carrier.restrict right nextSub :=
      congrArg (fun result => carrier.restrict result nextSub)
        (shell.application_boundary index base next env activeNext markNext evaluatedNext)

/-- The displayed section executes the identical marked boundary program in
    the fibre of the canonical restricted result. -/
theorem section_boundary
    (display : CanonicalDisplayed.Algebra (shell.compile index) (family.seed C base))
    {address e} (chart : shell.Chart address e)
    (env : ((family.profile C).scopeOf address).Env (shell.modelDiagram index base))
    (active : shell.Active (shell.model index base) chart env)
    (mark : (shell.boundary chart).Mark) {value}
    (evaluated : (shell.boundary chart).Evaluates (shell.model index base) mark env value) :
    let restricted := ((shell.modelDiagram index base).carrier family.root).restrict
      (shell.application index base address env) (shell.face chart)
    (shell.boundary chart).Evaluates display.methods.totalRows mark (env.map display.sectionMap)
      ⟨restricted, display.liftValue restricted⟩ := by
  dsimp only
  rw [shell.application_boundary index base chart env active mark evaluated]
  exact (display.section_evaluates_tree_iff (shell.boundary chart) mark env value).mp evaluated

end RecursiveBoundary
end NatCubical.Glue.Sections.PrincipalMatching.IndexedFamily
