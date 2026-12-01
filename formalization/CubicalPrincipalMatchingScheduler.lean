import CubicalPrincipalMatchingOrdinalRecursion

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {O : OrdinalShape.{m}}

namespace PrefixFlow

/-- Proof fields are irrelevant; the actual row maps are compared after
    transporting along equality of the carrier maps. -/
theorem ext_transitions {cut : O.Index} {states : O.Closed cut → LedgerIteration.State R}
    {first last : PrefixFlow O cut states}
    (maps : ∀ {a b : O.Closed cut} (step : O.atOrBefore a.val b.val),
      first.advance (a := a) (b := b) step = last.advance (a := a) (b := b) step)
    (rows : ∀ {a b : O.Closed cut} (step : O.atOrBefore a.val b.val),
      HEq (first.rows (a := a) (b := b) step) (last.rows (a := a) (b := b) step)) :
    first = last := by
  cases first with
  | mk moveFirst firstId firstComp firstRows firstBook =>
    cases last with
    | mk moveLast lastId lastComp lastRows lastBook =>
      have moveEq : @moveFirst = @moveLast := funext fun a => funext fun b => funext fun step => @maps a b step
      cases moveEq
      have rowsEq : @firstRows = @lastRows :=
        funext fun a => funext fun b => funext fun step => eq_of_heq (@rows a b step)
      cases rowsEq
      rfl

theorem rows_congr {cut : O.Index} {states : O.Closed cut → LedgerIteration.State R}
    {first last : PrefixFlow O cut states} (same : first = last)
    {a b : O.Closed cut} (step : O.atOrBefore a.val b.val) :
    HEq (first.rows (a := a) (b := b) step) (last.rows (a := a) (b := b) step) := by
  cases same
  rfl

end PrefixFlow

/-- A nonempty coherent predecessor family, at one actual cut. -/
structure PredecessorFamily (O : OrdinalShape.{m}) (cut : O.Index) where
  past : PriorHistories (ClosedHistory (R := R) O) cut
  coherent : PriorCoherent (fun before history => history.trim (.inr before)) past
  start : {prior : O.Index // O.before prior cut}

namespace PredecessorFamily

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)

abbrev Position (_data : PredecessorFamily (R := R) O cut) := {p : O.Index // O.before p cut}

def state (point : data.Position) : LedgerIteration.State R :=
  (data.past point.val point.property).state ⟨point.val, O.before_refl point.val⟩

theorem trimmed {left right : data.Position} (step : O.atOrBefore left.val right.val) :
    (data.past right.val right.property).trim step = data.past left.val left.property := by
  rcases step with same | strict
  · have points : left = right := Subtype.ext same
    subst right
    exact ClosedHistory.trim_refl _
  · exact data.coherent left.property right.property strict

/-- Extend the state names harmlessly outside the cut, so each closed
    predecessor can be compared using an ordinary function on sort labels. -/
noncomputable def namedState (position : O.Index) : LedgerIteration.State R := by
  classical
  exact if before : O.before position cut then data.state ⟨position, before⟩ else data.state data.start

theorem namedState_at (position : data.Position) : data.namedState position.val = data.state position := by
  classical
  exact dite_eq_left position.property

theorem predecessor_states (bound : data.Position) :
    (data.past bound.val bound.property).state = fun point => data.namedState point.val := by
  funext point
  let prior := OrdinalShape.earlierLabel bound.property point
  have restriction := data.trimmed (left := prior) (right := bound) point.property
  exact (congrArg (fun history : ClosedHistory (R := R) O point.val => history.state
    ⟨point.val, O.before_refl point.val⟩) restriction).trans (data.namedState_at prior).symm

noncomputable def chart (bound : data.Position) : PrefixFlow O bound.val
    (fun point => data.namedState point.val) :=
  (data.past bound.val bound.property).flow.changeStates (data.predecessor_states bound)

theorem charts_clip {left right : data.Position} (step : O.atOrBefore left.val right.val) :
    (data.chart right).clip step = data.chart left :=
  ClosedHistory.normalized_clip step (data.past left.val left.property) (data.past right.val right.property)
    (data.trimmed step) data.namedState (data.predecessor_states right) (data.predecessor_states left)

noncomputable def advance {a b : data.Position} (step : O.atOrBefore a.val b.val) :
    DiagramMap (data.namedState a.val).carrier (data.namedState b.val).carrier :=
  (data.chart b).advance (a := ⟨a.val, step⟩) (b := ⟨b.val, O.before_refl b.val⟩) step

theorem agrees_on_chart {bound : data.Position} {a b : O.Closed bound.val}
    (step : O.atOrBefore a.val b.val) :
    data.advance (a := OrdinalShape.earlierLabel bound.property a) (b := OrdinalShape.earlierLabel bound.property b)
      step = (data.chart bound).advance (a := a) (b := b) step := by
  have same := data.charts_clip (left := OrdinalShape.earlierLabel bound.property b) (right := bound) b.property
  exact (congrArg (fun flow => flow.advance (a := ⟨a.val, step⟩) (b := ⟨b.val, O.before_refl b.val⟩) step) same).symm

noncomputable def chain : DiagramChain (O.predecessors cut data.start) J where
  stage position := (data.namedState position.val).carrier
  advance := data.advance
  identity {a _ _} value := (data.chart a).identity (a := ⟨a.val, O.before_refl a.val⟩) value
  compose {a b c i _} first next value := by
    let firstAt : O.Closed c.val := ⟨a.val, O.before_trans first next⟩
    let middleAt : O.Closed c.val := ⟨b.val, next⟩
    let lastAt : O.Closed c.val := ⟨c.val, O.before_refl c.val⟩
    have same := data.agrees_on_chart (bound := c) (a := firstAt) (b := middleAt) first
    exact (congrArg (((data.advance next).component i).apply)
      (congrArg (fun (map : DiagramMap (data.namedState a.val).carrier (data.namedState b.val).carrier) =>
        (map.component i).apply value) same)).trans
        ((data.chart c).compose (a := firstAt) (b := middleAt) (c := lastAt) first next value)

noncomputable def history : LedgerHistory R data.chain where
  live a := (data.namedState a.val).live
  transports {a b} step := (data.chart b).rows (a := ⟨a.val, step⟩) (b := ⟨b.val, O.before_refl b.val⟩) step
  retains {a b} step {_ _ _} recorded :=
    (data.chart b).retains (a := ⟨a.val, step⟩) (b := ⟨b.val, O.before_refl b.val⟩) step recorded

theorem history_view (bound : data.Position) :
    ClosedHistory.earlierView cut data.start data.history bound.property =
      data.past bound.val bound.property := by
  have flowEq : (ClosedHistory.earlierView cut data.start data.history bound.property).flow = data.chart bound := by
    apply PrefixFlow.ext_transitions
    · intro left right move
      exact data.agrees_on_chart (bound := bound) (a := left) (b := right) move
    · intro left right move
      let middle := OrdinalShape.earlierLabel bound.property right
      have same := data.charts_clip (left := middle) (right := bound) right.property
      exact (PrefixFlow.rows_congr same (a := ⟨left.val, move⟩)
        (b := ⟨right.val, O.before_refl right.val⟩) move).symm
  have first : ClosedHistory.earlierView cut data.start data.history bound.property =
      (⟨fun point => data.namedState point.val, data.chart bound⟩ : ClosedHistory (R := R) O bound.val) :=
    congrArg (fun flow => (⟨fun point => data.namedState point.val, flow⟩ :
      ClosedHistory (R := R) O bound.val)) flowEq
  have restored (stored : ClosedHistory (R := R) O bound.val)
      (named : O.Closed bound.val → LedgerIteration.State R) (same : stored.state = named) :
      (⟨named, stored.flow.changeStates same⟩ : ClosedHistory (R := R) O bound.val) = stored := by
    cases same
    cases stored
    rfl
  exact first.trans (restored (data.past bound.val bound.property) _ (data.predecessor_states bound))

end PredecessorFamily
namespace LedgerHistory

variable {S : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} S J} (history : LedgerHistory R P)
  (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)

variable (charts : Equations (StageAttachment.diagram (history.limitState templates).oldRows
  (history.limitState templates).ready))

/-- A processing stage can first collect its predecessor history, then perform
    the actual ledger attachment on that colimit. -/
def processingIncoming : history.Incoming ((history.limitState templates).successor charts) where
  cone :=
    { maps := fun a =>
        { component := fun i => ((P.inclusion a).component i).thenMap
            (((history.limitState templates).transition charts).component i)
          commutes := fun arrow value =>
            (((history.limitState templates).transition charts).commutes arrow
                (((P.inclusion a).component _).apply value)).trans
              (congrArg (((history.limitState templates).transition charts).component _).apply
                ((P.inclusion a).commutes arrow value)) }
      compatible {_ _ i _} step value :=
        congrArg (((history.limitState templates).transition charts).component i).apply (P.include_move step value) }
  rows a :=
    let receive := (history.limitIncoming templates).rows a
    let attach := (history.limitState templates).interpretationMap charts
    { row := fun row => attach.row (receive.row row)
      input := fun row slot => (attach.input (receive.row row) slot).trans
        (congrArg (((history.limitState templates).transition charts).component _).apply (receive.input row slot))
      output := fun row => (attach.output (receive.row row)).trans
        (congrArg (((history.limitState templates).transition charts).component _).apply (receive.output row)) }
  retains a {_ _ _} known := (history.limitState templates).retains charts
    ((history.limitIncoming templates).retains a known)

theorem inherited_call_processed {a op}
    {scope : DemandScope.{m,m,m} J} {env : scope.Env (P.stage a)}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)}
    (recorded : (history.live a).prior.records env (.defined (.call op terms)))
    (values : ∀ slot, ((P.stage a).carrier (R.inputSort op slot)).At (R.inputCube op slot))
    (witnesses : ∀ slot, DemandTerm.Eval (history.live a).records env (terms slot) (values slot)) :
    ∃ row : ((history.limitState templates).afterInterpretation charts).Row op,
      ∀ slot, ((history.limitState templates).afterInterpretation charts).input row slot =
        (((history.processingIncoming templates charts).cone.maps a).component
          (R.inputSort op slot)).apply (values slot) := by
  let incoming := history.limitIncoming templates
  exact (history.limitState templates).services_recorded charts (incoming.retains a recorded)
    (fun slot => ((P.inclusion a).component (R.inputSort op slot)).apply (values slot))
    (fun slot => (witnesses slot).map (incoming.rows a))

theorem inherited_eligibility_processed {a op} (env : (R.scopeOf op).Env (P.stage a))
    (holds : ∀ check, (templates.test op check).Holds (history.live a).records env) :
    ∃ row : ((history.limitState templates).afterInterpretation charts).Row op,
      ∀ slot, ((history.limitState templates).afterInterpretation charts).input row slot =
        (((history.processingIncoming templates charts).cone.maps a).component
          (R.inputSort op slot)).apply (env slot) := by
  let incoming := history.limitIncoming templates
  exact (history.limitState templates).services_eligible charts (env.map (incoming.cone.maps a))
    (fun check => DemandTest.holds_map (incoming.rows a) (holds check))

theorem processed_reverse {op} (row : ((history.limitState templates).afterInterpretation charts).Row op)
    (check : templates.Index op) :
    ((history.limitState templates).afterBook charts).records (scope := R.scopeOf op)
      (fun slot => ((history.limitState templates).afterInterpretation charts).input row slot)
      (templates.test op check) :=
  (history.limitState templates).reverse_obligation charts row check

theorem inherited_equation_processed {a i d}
    {scope : DemandScope.{m,m,m} J} {env : scope.Env (P.stage a)}
    {left right : DemandTerm R scope i d} {first last : ((P.stage a).carrier i).At d}
    (recorded : (history.live a).prior.records env (.equal left right))
    (firstEval : DemandTerm.Eval (history.live a).records env left first)
    (lastEval : DemandTerm.Eval (history.live a).records env right last) :
    (((history.processingIncoming templates charts).cone.maps a).component i).apply first =
      (((history.processingIncoming templates charts).cone.maps a).component i).apply last := by
  let incoming := history.limitIncoming templates
  exact (history.limitState templates).settles_equation charts (incoming.retains a recorded)
    (firstEval.map (incoming.rows a)) (lastEval.map (incoming.rows a))

end LedgerHistory

namespace PredecessorFamily

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (charts : Equations (StageAttachment.diagram (data.history.limitState templates).oldRows
      (data.history.limitState templates).ready))

noncomputable def processed : ClosedHistory (R := R) O cut :=
  ClosedHistory.presented (HistoryStages := (O.predecessors cut data.start).withTop)
    (data.history.addTop (data.history.processingIncoming templates charts))
    (O.closedToTop cut) (O.closedToTop_monotone cut data.start)

theorem processed_preserves {prior : O.Index} (less : O.before prior cut) :
    (data.processed templates charts).trim (.inr less) = data.past prior less :=
  (ClosedHistory.added_top_preserves cut data.start data.history
    (data.history.processingIncoming templates charts) less).trans (data.history_view ⟨prior, less⟩)

end PredecessorFamily
namespace ScheduledLedger

private def identityDiagram (X : Diagram.{m,m,m} J) : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

def seedClosed (O : OrdinalShape.{m}) (cut : O.Index) (seed : LedgerIteration.State R) :
    ClosedHistory (R := R) O cut where
  state _ := LedgerIteration.prepare seed
  flow :=
    { advance _ := identityDiagram seed.carrier
      identity _ := rfl
      compose {_ _ _} _ _ {_ _} _ := rfl
      rows _ := { row := fun row => row, input := fun _ _ => rfl, output := fun _ => rfl }
      retains {_ _} _ {_ _ _} recorded := recorded }

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R) (chartPolicy : LedgerIteration.Charts (R := R))

/-- At a nonempty cut collect all its certified predecessors and process
    the ledger once. This schedules processing even at a genuine limit. -/
noncomputable def attach (cut : O.Index)
    (past : PriorHistories (ClosedHistory (R := R) O) cut)
    (coherent : PriorCoherent (fun before history => history.trim (.inr before)) past) :
    ClosedHistory (R := R) O cut := by
  classical
  exact if inhabited : Nonempty {earlier : O.Index // O.before earlier cut} then
    let data : PredecessorFamily (R := R) O cut := ⟨past, coherent, Classical.choice inhabited⟩
    let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
    data.processed seed.live.templates (chartPolicy limit)
  else seedClosed O cut seed

theorem attach_preserves (cut : O.Index) (past : PriorHistories (ClosedHistory (R := R) O) cut)
    (coherent : PriorCoherent (fun before history => history.trim (.inr before)) past)
    {prior : O.Index} (less : O.before prior cut) :
    (attach O seed chartPolicy cut past coherent).trim (.inr less) = past prior less := by
  classical
  have inhabited : Nonempty {earlier : O.Index // O.before earlier cut} := ⟨⟨prior, less⟩⟩
  unfold attach
  rw [dite_eq_left inhabited]
  let data : PredecessorFamily (R := R) O cut := ⟨past, coherent, Classical.choice inhabited⟩
  let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
  exact data.processed_preserves seed.live.templates (chartPolicy limit) less

/-- The certified rule is constructed from the seed and chart equations.
    Its predecessor history is reconstructed, not supplied separately. -/
noncomputable def rule : LedgerCutExtension (R := R) O where
  attach := attach O seed chartPolicy
  preserves cut past coherent {_} less := attach_preserves O seed chartPolicy cut past coherent less

noncomputable def history (start : O.Index) := (rule O seed chartPolicy).history start

noncomputable def builtPast (cut : O.Index) : PriorHistories (ClosedHistory (R := R) O) cut :=
  fun prior _ => (rule O seed chartPolicy).closedAt prior

theorem built_coherent (cut : O.Index) :
    PriorCoherent (fun before history => history.trim (.inr before)) (builtPast O seed chartPolicy cut) :=
  fun _ _ step => (rule O seed chartPolicy).closedAt_trim (.inr step)

theorem closedAt_eq_attach (cut : O.Index) :
    (rule O seed chartPolicy).closedAt cut =
      attach O seed chartPolicy cut (builtPast O seed chartPolicy cut) (built_coherent O seed chartPolicy cut) := by
  change ((rule O seed chartPolicy).policy.build cut).val =
    (rule O seed chartPolicy).policy.extend cut
      (fun earlier _ => ((rule O seed chartPolicy).policy.build earlier).val) _
  conv =>
    lhs
    unfold CoherentExtension.build
    rw [WellFounded.fix_eq]
  rfl

/-- The global recursive rule performs the processed attachment at its
    actual nonempty cut, with the already constructed earlier histories. -/
theorem processed_at_cut (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :
    let data : PredecessorFamily (R := R) O cut :=
      ⟨builtPast O seed chartPolicy cut, built_coherent O seed chartPolicy cut, Classical.choice available⟩
    let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
    (rule O seed chartPolicy).closedAt cut = data.processed seed.live.templates (chartPolicy limit) := by
  classical
  dsimp
  rw [closedAt_eq_attach]
  unfold attach
  rw [dite_eq_left available]

end ScheduledLedger
end NatCubical.Glue.Sections.PrincipalMatching
