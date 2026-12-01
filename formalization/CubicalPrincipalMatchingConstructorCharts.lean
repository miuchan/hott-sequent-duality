import CubicalPrincipalMatchingGlobalTarget

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- A conditional constructor equation is declared in the positive
demand grammar, independently of an attachment or a target map. -/
structure Declaration (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (sort : J.Obj) (cube : Nat) where
  scope : DemandScope.{m,m,m} J
  Premise : Type m
  test : Premise → DemandTest R scope
  left : DemandTerm R scope sort cube
  right : DemandTerm R scope sort cube

structure Theory (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) where
  Rule : J.Obj → Nat → Type m
  declare : ∀ {sort cube}, Rule sort cube → Declaration R sort cube

namespace Theory

variable (theory : Theory R)

def Models {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) : Prop :=
  ∀ {sort cube} (rule : theory.Rule sort cube) (environment : (theory.declare rule).scope.Env Y),
    (∀ premise, ((theory.declare rule).test premise).Holds target environment) →
    (DemandTest.equal (theory.declare rule).left (theory.declare rule).right).Holds target environment

end Theory

abbrev rawDiagram (stage : LedgerIteration.State R) :=
  StageAttachment.diagram stage.live.oldRows stage.live.ready

/-- Read the actual old and fresh rows of the raw attachment as
evaluations of the same operation signature. -/
def rawRecords (stage : LedgerIteration.State R) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} R (rawDiagram stage) where
  Row := (StageAttachment.rows stage.live.oldRows stage.live.ready).Row
  input := (StageAttachment.rows stage.live.oldRows stage.live.ready).input
  output := (StageAttachment.rows stage.live.oldRows stage.live.ready).output

namespace Theory

/-- Take every witnessed instance of a declared constructor equation.
Its premises and both sides are evaluated in the raw attachment, so
the endpoints may be new roots, restrictions, or projections. -/
def charts (theory : Theory R) : LedgerIteration.Charts (R := R) :=
  fun stage sort cube left right =>
    ∃ rule : theory.Rule sort cube,
      ∃ environment : (theory.declare rule).scope.Env (rawDiagram stage),
        (∀ premise, ((theory.declare rule).test premise).Holds (rawRecords stage) environment) ∧
        DemandTerm.Eval (rawRecords stage) environment (theory.declare rule).left left ∧
        DemandTerm.Eval (rawRecords stage) environment (theory.declare rule).right right

theorem charts_witness (theory : Theory R) (stage : LedgerIteration.State R)
    {sort cube} (rule : theory.Rule sort cube)
    (environment : (theory.declare rule).scope.Env (rawDiagram stage))
    (premises : ∀ premise, ((theory.declare rule).test premise).Holds (rawRecords stage) environment)
    {left right}
    (fromLeft : DemandTerm.Eval (rawRecords stage) environment (theory.declare rule).left left)
    (fromRight : DemandTerm.Eval (rawRecords stage) environment (theory.declare rule).right right) :
    theory.charts stage sort cube left right :=
  ⟨rule, environment, premises, fromLeft, fromRight⟩

end Theory

namespace SoundStage

open LedgerIteration

variable {stage : State R} {Y : Diagram.{m,m,m} J}
    {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (maps : LedgerIteration.SoundStage stage target)

def rawRowMap (roots : ∀ request : LedgerIteration.SoundStage.Request stage, maps.RootWitness request) :
    DemandInterpretation.Map (rawRecords stage) target
      (StageAttachment.extendTo stage.live.oldRows stage.live.ready maps.map (maps.rootValues roots)) where
  row := maps.rawRow roots
  input := maps.raw_input roots
  output := maps.raw_output roots

/-- A model protocol for the declared equations implies their
actual chart soundness, uniformly over every choice of root witnesses. -/
theorem constructor_charts_sound (theory : Theory R) (model : theory.Models target)
    (functional : TargetEvaluation.Functional target) : maps.SoundCharts (theory.charts stage) := by
  intro roots sort cube left right represented
  obtain ⟨rule, environment, premises, fromLeft, fromRight⟩ := represented
  let rowMap := rawRowMap maps roots
  let extended := StageAttachment.extendTo stage.live.oldRows stage.live.ready maps.map (maps.rootValues roots)
  have interpreted := fun premise => DemandTest.holds_map rowMap (premises premise)
  obtain ⟨_, targetLeft, targetRight⟩ := model rule (environment.map extended) interpreted
  exact (TargetEvaluation.unique target (environment.map extended) functional (theory.declare rule).left
    (fromLeft.map rowMap) targetLeft).trans
    (TargetEvaluation.unique target (environment.map extended) functional (theory.declare rule).right
      (fromRight.map rowMap) targetRight).symm

end SoundStage

theorem Theory.soundPolicy (theory : Theory R) (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    {Y : Diagram.{m,m,m} J} {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (model : theory.Models target) (functional : LedgerIteration.TargetEvaluation.Functional target) :
    ScheduledTarget.SoundPolicy O seed theory.charts target := by
  intro cut available maps
  exact SoundStage.constructor_charts_sound maps theory model functional

/-- A full model of the declared equations receives the canonical
chart policy without supplying a separate soundness hypothesis for
any scheduling stage. -/
noncomputable def Theory.targetCocone (theory : Theory R) (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    (start : O.Index) {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (least : ∀ a, O.atOrBefore start a) (full : LedgerIteration.FullTarget target seed.live.templates)
    (seedMap : LedgerIteration.SoundStage seed target) (model : theory.Models target) :
    (ScheduledTarget.actual O seed theory.charts start).TargetCone target :=
  ScheduledTarget.targetCocone O seed theory.charts start target least full seedMap
    (theory.soundPolicy O seed model full.functional)

end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
