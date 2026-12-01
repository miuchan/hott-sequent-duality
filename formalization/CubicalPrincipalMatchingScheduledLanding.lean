import CubicalPrincipalMatchingScheduler

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {O : OrdinalShape.{m}}

/-- A transition services obligations with current witnesses. Its output
    rows have exactly the transported input coordinates. -/
structure WitnessedLanding {X Y : Diagram.{m,m,m} J}
    (source : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R X)
    (target : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R Y) (map : DiagramMap X Y) : Prop where
  call : ∀ {scope : DemandScope.{m,m,m} J} {env : scope.Env X} {op}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)},
    source.prior.records env (.defined (.call op terms)) →
    ∀ values : ∀ slot, (X.carrier (R.inputSort op slot)).At (R.inputCube op slot),
      (∀ slot, DemandTerm.Eval source.records env (terms slot) (values slot)) →
      ∃ row : target.records.Row op, ∀ slot, target.records.input row slot =
        (map.component (R.inputSort op slot)).apply (values slot)
  eligible : ∀ {op} (env : (R.scopeOf op).Env X),
    (∀ check, (target.templates.test op check).Holds source.records env) →
    ∃ row : target.records.Row op, ∀ slot, target.records.input row slot =
      (map.component (R.inputSort op slot)).apply (env slot)
  equality : ∀ {scope : DemandScope.{m,m,m} J} {env : scope.Env X} {i d}
    {left right : DemandTerm R scope i d} {first last : (X.carrier i).At d},
    source.prior.records env (.equal left right) →
    DemandTerm.Eval source.records env left first → DemandTerm.Eval source.records env right last →
    (map.component i).apply first = (map.component i).apply last

namespace WitnessedLanding

variable {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}

def inHistory (history : LedgerHistory R P) {a b : PStages.Stage} (step : PStages.reaches a b) : Prop :=
  WitnessedLanding (history.live a) (history.live b) (P.advance step)

theorem after_collection (history : LedgerHistory R P)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (charts : Equations (StageAttachment.diagram (history.limitState templates).oldRows
      (history.limitState templates).ready)) (a : PStages.Stage) :
    WitnessedLanding (history.live a) ((history.limitState templates).successor charts)
      ((history.processingIncoming templates charts).cone.maps a) where
  call := history.inherited_call_processed templates charts
  eligible := history.inherited_eligibility_processed templates charts
  equality := history.inherited_equation_processed templates charts

end WitnessedLanding

namespace ClosedHistory

def lands {cut : O.Index} (history : ClosedHistory (R := R) O cut)
    {prior : O.Index} (earlier : O.before prior cut) : Prop :=
  WitnessedLanding (history.state ⟨prior, .inr earlier⟩).live (history.state ⟨cut, O.before_refl cut⟩).live
    (history.flow.advance (a := ⟨prior, .inr earlier⟩) (b := ⟨cut, O.before_refl cut⟩) (.inr earlier))

theorem lands_presented {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) {cut prior : O.Index} (earlier : O.before prior cut)
    (labels : O.Closed cut → PStages.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → PStages.reaches (labels a) (labels b))
    {startAt into : PStages.Stage} (step : PStages.reaches startAt into)
    (fromEq : labels ⟨prior, .inr earlier⟩ = startAt)
    (intoEq : labels ⟨cut, O.before_refl cut⟩ = into)
    (witnessed : WitnessedLanding.inHistory history step) :
    (presented history labels monotone).lands earlier := by
  subst startAt
  subst into
  exact witnessed

theorem normalized_eq {cut : O.Index} (history : ClosedHistory (R := R) O cut)
    (state : O.Closed cut → LedgerIteration.State R) (same : history.state = state) :
    (⟨state, history.flow.changeStates same⟩ : ClosedHistory (R := R) O cut) = history := by
  cases same
  cases history
  rfl

end ClosedHistory

namespace PredecessorFamily

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (charts : Equations (StageAttachment.diagram (data.history.limitState templates).oldRows
      (data.history.limitState templates).ready))

theorem processed_lands {prior : O.Index} (earlier : O.before prior cut) :
    (data.processed templates charts).lands earlier := by
  let incoming := data.history.processingIncoming templates charts
  let enlarged := data.history.addTop incoming
  let point : (O.predecessors cut data.start).Stage := ⟨prior, earlier⟩
  have top : O.closedToTop cut ⟨cut, O.before_refl cut⟩ = none := by
    classical
    simp [OrdinalShape.closedToTop]
  exact ClosedHistory.lands_presented enlarged earlier (O.closedToTop cut)
    (O.closedToTop_monotone cut data.start)
    ((O.predecessors cut data.start).reaches_top (some point))
    (O.closedToTop_strict cut ⟨prior, .inr earlier⟩ earlier) top
    (WitnessedLanding.after_collection data.history templates charts point)

end PredecessorFamily

namespace ScheduledLedger

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    (charts : LedgerIteration.Charts (R := R))

/-- Every witnessed obligation at a strict predecessor lands under the actual
    global transport into any later processed cut. -/
theorem global_landing (start : O.Index) {prior cut : O.Index} (earlier : O.before prior cut) :
    WitnessedLanding.inHistory (history O seed charts start) (.inr earlier) := by
  let rule := rule O seed charts
  let normalized : ClosedHistory (R := R) O cut :=
    ⟨fun point => rule.state point.val, rule.chart cut⟩
  have normalize : normalized = rule.closedAt cut :=
    ClosedHistory.normalized_eq _ _ (funext rule.local_state)
  have available : Nonempty {prior : O.Index // O.before prior cut} := ⟨⟨prior, earlier⟩⟩
  let data : PredecessorFamily (R := R) O cut :=
    ⟨builtPast O seed charts cut, built_coherent O seed charts cut, Classical.choice available⟩
  let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
  have cutEq : normalized = data.processed seed.live.templates (charts limit) :=
    normalize.trans (processed_at_cut O seed charts cut available)
  change normalized.lands earlier
  exact (congrArg (fun historyAtCut => historyAtCut.lands earlier) cutEq).mpr
    (data.processed_lands seed.live.templates (charts limit) earlier)

end ScheduledLedger
end NatCubical.Glue.Sections.PrincipalMatching
