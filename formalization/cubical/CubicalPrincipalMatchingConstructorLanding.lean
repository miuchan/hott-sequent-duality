import CubicalPrincipalMatchingConstructorCharts

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {O : OrdinalShape.{m}}

def Theory.SettlesAlong (theory : Theory R) {X Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X) (advance : DiagramMap X Y) : Prop :=
  ∀ {i d} (rule : theory.Rule i d) (environment : (theory.declare rule).scope.Env X),
    (∀ premise, ((theory.declare rule).test premise).Holds records environment) →
    ∀ {first next}, DemandTerm.Eval records environment (theory.declare rule).left first →
      DemandTerm.Eval records environment (theory.declare rule).right next →
      (advance.component i).apply first = (advance.component i).apply next

def oldRowMap (stage : LedgerIteration.State R) :
    DemandInterpretation.Map stage.live.records (rawRecords stage)
      (StageAttachment.includeOld stage.live.oldRows stage.live.ready) where
  row row := .inl row
  input _ _ := rfl
  output _ := rfl

/-- Existing evaluated instances are included in the charts of every
processing cut that collects the stage carrying those instances. -/
theorem Theory.after_collection (theory : Theory R)
    {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) (a : PStages.Stage) :
    theory.SettlesAlong (history.live a).records
      ((history.processingIncoming templates (theory.charts ⟨P.colimit, history.limitState templates⟩)).cone.maps a) := by
  intro i d rule environment premises first next fromFirst fromNext
  let stage : LedgerIteration.State R := ⟨P.colimit, history.limitState templates⟩
  let incoming := history.limitIncoming templates
  let toRaw := ScheduledTarget.composeMap (incoming.cone.maps a)
    (StageAttachment.includeOld stage.live.oldRows stage.live.ready)
  let rows := ScheduledTarget.composeRows (incoming.rows a) (oldRowMap stage)
  have recorded := theory.charts_witness stage rule (environment.map toRaw)
    (fun premise => DemandTest.holds_map rows (premises premise)) (fromFirst.map rows) (fromNext.map rows)
  exact StageAttachment.stage_equation stage.live.oldRows stage.live.ready (stage.live.seeds (theory.charts stage))
    (.inl recorded)

namespace ClosedHistory

def declaredLanding (theory : Theory R) {cut : O.Index} (history : ClosedHistory (R := R) O cut)
    {prior : O.Index} (earlier : O.before prior cut) : Prop :=
  theory.SettlesAlong (history.state ⟨prior, .inr earlier⟩).live.records
    (history.flow.advance (a := ⟨prior, .inr earlier⟩) (b := ⟨cut, O.before_refl cut⟩) (.inr earlier))

theorem declared_presented (theory : Theory R)
    {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) {cut prior : O.Index} (earlier : O.before prior cut)
    (labels : O.Closed cut → PStages.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → PStages.reaches (labels a) (labels b))
    {startAt into : PStages.Stage} (step : PStages.reaches startAt into)
    (fromEq : labels ⟨prior, .inr earlier⟩ = startAt)
    (intoEq : labels ⟨cut, O.before_refl cut⟩ = into)
    (settled : theory.SettlesAlong (history.live startAt).records (P.advance step)) :
    declaredLanding theory (PrincipalMatching.ClosedHistory.presented history labels monotone) earlier := by
  subst startAt
  subst into
  exact settled

end ClosedHistory

namespace PredecessorFamily

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)

theorem processed_declared (theory : Theory R) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    {prior : O.Index} (earlier : O.before prior cut) :
    ClosedHistory.declaredLanding theory
      (data.processed templates (theory.charts ⟨data.chain.colimit, data.history.limitState templates⟩)) earlier := by
  let incoming := data.history.processingIncoming templates
    (theory.charts ⟨data.chain.colimit, data.history.limitState templates⟩)
  let enlarged := data.history.addTop incoming
  let point : (O.predecessors cut data.start).Stage := ⟨prior, earlier⟩
  have top : O.closedToTop cut ⟨cut, O.before_refl cut⟩ = none := by
    classical
    simp [OrdinalShape.closedToTop]
  intro i d rule environment premises first next left right
  exact (ClosedHistory.declared_presented theory enlarged earlier (O.closedToTop cut)
    (O.closedToTop_monotone cut data.start) ((O.predecessors cut data.start).reaches_top (some point))
    (O.closedToTop_strict cut ⟨prior, .inr earlier⟩ earlier) top
    (theory.after_collection data.history templates point)) rule environment premises left right

end PredecessorFamily

/-- Every actual later processing cut settles every witnessed
declared equation at its earlier stage. -/
theorem Theory.global_landing (theory : Theory R) (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    (start : O.Index) {prior cut : O.Index} (earlier : O.before prior cut) :
    theory.SettlesAlong ((ScheduledLedger.history O seed theory.charts start).live prior).records
      (((ScheduledLedger.rule O seed theory.charts).chain start).advance (.inr earlier)) := by
  let rule := ScheduledLedger.rule O seed theory.charts
  let normalized : PrincipalMatching.ClosedHistory (R := R) O cut :=
    ⟨fun point => rule.state point.val, rule.chart cut⟩
  have normalize : normalized = rule.closedAt cut :=
    PrincipalMatching.ClosedHistory.normalized_eq _ _ (funext rule.local_state)
  have available : Nonempty {a : O.Index // O.before a cut} := ⟨⟨prior, earlier⟩⟩
  let data : PrincipalMatching.PredecessorFamily (R := R) O cut :=
    ⟨ScheduledLedger.builtPast O seed theory.charts cut,
      ScheduledLedger.built_coherent O seed theory.charts cut, Classical.choice available⟩
  let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
  have cutEq : normalized = data.processed seed.live.templates (theory.charts limit) :=
    normalize.trans (ScheduledLedger.processed_at_cut O seed theory.charts cut available)
  change ClosedHistory.declaredLanding theory normalized earlier
  exact (congrArg (fun historyAtCut => ClosedHistory.declaredLanding theory historyAtCut earlier) cutEq).mpr
    (PredecessorFamily.processed_declared data theory seed.live.templates earlier)

end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts
