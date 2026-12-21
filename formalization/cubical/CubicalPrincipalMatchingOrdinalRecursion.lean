import CubicalPrincipalMatchingOrdinalAssembly

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m n

variable {O : OrdinalShape.{m}} {History : O.Index → Type n}

abbrev PriorHistories (History : O.Index → Type n) (cut : O.Index) :=
  ∀ earlier, O.before earlier cut → History earlier

abbrev Restriction (History : O.Index → Type n) :=
  ∀ {smaller larger}, O.before smaller larger → History larger → History smaller

def PriorCoherent (trim : Restriction History) {cut : O.Index} (past : PriorHistories History cut) : Prop :=
  ∀ {a b} (aBelow : O.before a cut) (bBelow : O.before b cut) (step : O.before a b),
    trim step (past b bBelow) = past a aBelow

/-- A local extension preserves every certified predecessor. No coherence
    condition between independently built future stages is imposed. -/
structure CoherentExtension (History : O.Index → Type n) where
  trim : Restriction History
  extend : ∀ cut (past : PriorHistories History cut), PriorCoherent trim past → History cut
  preserves : ∀ cut (past : PriorHistories History cut) (coherent : PriorCoherent trim past)
    {earlier} (step : O.before earlier cut), trim step (extend cut past coherent) = past earlier step

namespace CoherentExtension

variable (rule : CoherentExtension History)

/-- Each generated result is an actual local extension of generated predecessors. -/
inductive Generated : ∀ cut, History cut → Prop where
  | attached (cut : O.Index) (past : PriorHistories History cut)
      (previous : ∀ earlier (below : O.before earlier cut), Generated earlier (past earlier below))
      (coherent : PriorCoherent rule.trim past) :
      Generated cut (rule.extend cut past coherent)

theorem generated_trim {smaller larger} (step : O.before smaller larger) {value : History larger}
    (generated : rule.Generated larger value) :
    rule.Generated smaller (rule.trim step value) := by
  cases generated with
  | attached cut past previous coherent =>
    rw [rule.preserves _ past coherent step]
    exact previous smaller step

theorem generated_unique (cut : O.Index) :
    ∀ {first last : History cut}, rule.Generated cut first → rule.Generated cut last → first = last := by
  refine O.wellFounded.induction
    (C := fun a => ∀ {first last : History a}, rule.Generated a first → rule.Generated a last → first = last)
    cut ?_
  intro a ih first last fromFirst fromLast
  cases fromFirst with
  | attached _ earlier earlierGenerated earlierCoherent =>
    cases fromLast with
    | attached _ other otherGenerated otherCoherent =>
      have same : earlier = other :=
        funext fun b => funext fun below => ih b below (earlierGenerated b below) (otherGenerated b below)
      cases same
      rfl

private theorem prior_coherent {cut} (past : PriorHistories History cut)
    (earlier : ∀ a below, rule.Generated a (past a below)) : PriorCoherent rule.trim past := by
  intro a b aBelow bBelow step
  exact rule.generated_unique a
    (rule.generated_trim step (earlier b bBelow)) (earlier a aBelow)

/-- Certified prefix assembly is a single well-founded recursion. Uniqueness
    of the generated predecessors supplies its coherence arguments. -/
def build : ∀ cut, {value : History cut // rule.Generated cut value} :=
  O.wellFounded.fix fun cut earlier =>
    let past := fun a below => (earlier a below).val
    let evidence : ∀ a below, rule.Generated a (past a below) := fun a below => (earlier a below).property
    let coherent : PriorCoherent rule.trim past := rule.prior_coherent past evidence
    ⟨rule.extend cut past coherent, .attached cut past evidence coherent⟩

theorem build_trim {smaller larger} (step : O.before smaller larger) :
    rule.trim step (rule.build larger).val = (rule.build smaller).val :=
  rule.generated_unique smaller (rule.generated_trim step (rule.build larger).property) (rule.build smaller).property

end CoherentExtension

namespace OrdinalShape

def closedInclusion (O : OrdinalShape.{m}) {a b : O.Index} (step : O.atOrBefore a b)
    (point : O.Closed a) : O.Closed b :=
  ⟨point.val, O.before_trans point.property step⟩

end OrdinalShape

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace PrefixFlow

def clip {a b : O.Index} (step : O.atOrBefore a b)
    {state : O.Closed b → LedgerIteration.State R} (flow : PrefixFlow O b state) :
    PrefixFlow O a (fun point => state (O.closedInclusion step point)) where
  advance {left right} before := flow.advance
    (a := O.closedInclusion step left) (b := O.closedInclusion step right) before
  identity {point _ _} value := flow.identity (a := O.closedInclusion step point) value
  compose {left middle right} first last {_ _} value := flow.compose
    (a := O.closedInclusion step left) (b := O.closedInclusion step middle)
    (c := O.closedInclusion step right) first last value
  rows {left right} before := flow.rows
    (a := O.closedInclusion step left) (b := O.closedInclusion step right) before
  retains {left right} before {_ _ _} known := flow.retains
    (a := O.closedInclusion step left) (b := O.closedInclusion step right) before known

def changeStates {cut : O.Index} {source target : O.Closed cut → LedgerIteration.State R}
    (same : source = target) (flow : PrefixFlow O cut source) : PrefixFlow O cut target :=
  same ▸ flow

theorem clip_changeStates {a b : O.Index} (step : O.atOrBefore a b)
    {source target : O.Closed b → LedgerIteration.State R}
    (same : source = target) (flow : PrefixFlow O b source) :
    (flow.changeStates same).clip step =
      (flow.clip step).changeStates (congrArg (fun states point => states (O.closedInclusion step point)) same) := by
  cases same
  rfl

end PrefixFlow

/-- A whole interpreted closed segment, including the local row transports. -/
structure ClosedHistory (O : OrdinalShape.{m}) (cut : O.Index) where
  state : O.Closed cut → LedgerIteration.State R
  flow : PrefixFlow O cut state

namespace ClosedHistory

def trim {a b : O.Index} (history : ClosedHistory (R := R) O b)
    (step : O.atOrBefore a b) : ClosedHistory (R := R) O a where
  state point := history.state (O.closedInclusion step point)
  flow := history.flow.clip step

theorem trim_refl {a : O.Index} (history : ClosedHistory (R := R) O a) :
    history.trim (O.before_refl a) = history := by
  cases history
  rfl

theorem normalized_clip {a b : O.Index} (step : O.atOrBefore a b)
    (small : ClosedHistory (R := R) O a) (large : ClosedHistory (R := R) O b)
    (overlap : large.trim step = small) (states : O.Index → LedgerIteration.State R)
    (largeEq : large.state = fun point => states point.val)
    (smallEq : small.state = fun point => states point.val) :
    (large.flow.changeStates largeEq).clip step = small.flow.changeStates smallEq := by
  subst small
  exact PrefixFlow.clip_changeStates step largeEq large.flow

variable {HistoryStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} HistoryStages J} (history : LedgerHistory R P)

def presented {cut : O.Index} (labels : O.Closed cut → HistoryStages.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → HistoryStages.reaches (labels a) (labels b)) :
    ClosedHistory (R := R) O cut where
  state := PrefixFlow.closedStates history labels
  flow := PrefixFlow.ofHistory history labels monotone

theorem presented_trim {a b : O.Index} (step : O.atOrBefore a b)
    (labels : O.Closed b → HistoryStages.Stage)
    (monotone : ∀ {x y}, O.atOrBefore x.val y.val → HistoryStages.reaches (labels x) (labels y)) :
    (presented history labels monotone).trim step =
      presented history (fun p => labels (O.closedInclusion step p)) (fun before => monotone before) := rfl

theorem presented_congr {cut : O.Index} {labels other : O.Closed cut → HistoryStages.Stage}
    (same : labels = other)
    (monotone : ∀ {x y}, O.atOrBefore x.val y.val → HistoryStages.reaches (labels x) (labels y))
    (also : ∀ {x y}, O.atOrBefore x.val y.val → HistoryStages.reaches (other x) (other y)) :
    presented history labels monotone = presented history other also := by
  cases same
  rfl

end ClosedHistory

namespace OrdinalShape

theorem weak_then_strict {a b c : O.Index} (first : O.atOrBefore a b) (next : O.before b c) :
    O.before a c := by
  cases first with
  | inl same => exact (congrArg (fun x => O.before x c) same).mpr next
  | inr earlier => exact O.trans earlier next

def earlierLabel {cut prior : O.Index} (step : O.before prior cut) (point : O.Closed prior) :
    {b : O.Index // O.before b cut} :=
  ⟨point.val, weak_then_strict point.property step⟩

theorem closedToTop_strict (cut : O.Index) (point : O.Closed cut) (before : O.before point.val cut) :
    O.closedToTop cut point = some ⟨point.val, before⟩ := by
  classical
  have unequal : point.val ≠ cut := by
    intro equal
    exact O.no_self cut ((congrArg (fun x => O.before x cut) equal).mp before)
  exact dite_eq_right unequal

end OrdinalShape

namespace ClosedHistory

variable (cut : O.Index) (start : {a : O.Index // O.before a cut})
    {P : DiagramChain.{m,m,m,m} (O.predecessors cut start) J}
    (earlier : LedgerHistory R P)

def earlierView {prior : O.Index} (less : O.before prior cut) : ClosedHistory (R := R) O prior :=
  presented (HistoryStages := O.predecessors cut start) earlier (OrdinalShape.earlierLabel less) (fun before => before)

/-- For an actual compatible predecessor diagram, either kind of new top
    leaves every strict earlier cut intact. -/
theorem added_top_preserves {tip : Diagram.{m,m,m} J} {stage : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R tip}
    (incoming : earlier.Incoming stage)
    {prior : O.Index} (less : O.before prior cut) :
    (presented (HistoryStages := (O.predecessors cut start).withTop) (earlier.addTop incoming)
      (O.closedToTop cut) (O.closedToTop_monotone cut start)).trim (.inr less) =
        earlierView cut start earlier less := by
  have labels : (fun point : O.Closed prior => O.closedToTop cut (O.closedInclusion (.inr less) point)) =
      (fun point => some (OrdinalShape.earlierLabel less point)) :=
    funext fun point => O.closedToTop_strict cut (O.closedInclusion (.inr less) point)
      ((OrdinalShape.earlierLabel less point).property)
  let attached := earlier.addTop incoming
  exact (presented_trim (HistoryStages := (O.predecessors cut start).withTop) attached
    (Or.inr less) (O.closedToTop cut) (O.closedToTop_monotone cut start)).trans
    ((presented_congr (HistoryStages := (O.predecessors cut start).withTop) attached labels _
      (fun before => before)).trans rfl)

end ClosedHistory

/-- Only the local attachment and its preservation of the supplied coherent
    prefix are required. The overlap equations of finished cuts are derived. -/
structure LedgerCutExtension (O : OrdinalShape.{m}) where
  attach : ∀ cut (past : PriorHistories (ClosedHistory (R := R) O) cut),
    PriorCoherent (fun step history => history.trim (Or.inr step)) past → ClosedHistory (R := R) O cut
  preserves : ∀ cut (past : PriorHistories (ClosedHistory (R := R) O) cut)
    (coherent : PriorCoherent (fun step history => history.trim (Or.inr step)) past)
    {earlier} (step : O.before earlier cut),
    (attach cut past coherent).trim (Or.inr step) = past earlier step

namespace LedgerCutExtension

variable (rule : LedgerCutExtension (R := R) O)

def policy : CoherentExtension (ClosedHistory (R := R) O) where
  trim step history := history.trim (.inr step)
  extend := rule.attach
  preserves := rule.preserves

def closedAt (cut : O.Index) : ClosedHistory (R := R) O cut :=
  (rule.policy.build cut).val

theorem closedAt_trim {a b : O.Index} (step : O.atOrBefore a b) :
    (rule.closedAt b).trim step = rule.closedAt a := by
  rcases step with same | strict
  · subst b
    exact (rule.closedAt a).trim_refl
  · exact rule.policy.build_trim strict

def state (a : O.Index) : LedgerIteration.State R :=
  (rule.closedAt a).state ⟨a, O.before_refl a⟩

theorem local_state {cut : O.Index} (point : O.Closed cut) :
    (rule.closedAt cut).state point = rule.state point.val := by
  rcases point with ⟨a, same | strict⟩
  · subst a
    rfl
  · have earlier := rule.closedAt_trim (a := a) (b := cut) (.inr strict)
    exact congrArg (fun history : ClosedHistory (R := R) O a => history.state ⟨a, O.before_refl a⟩) earlier

def chart (cut : O.Index) : PrefixFlow O cut (fun point => rule.state point.val) :=
  (rule.closedAt cut).flow.changeStates (funext rule.local_state)

theorem charts_clip {a b : O.Index} (step : O.atOrBefore a b) :
    (rule.chart b).clip step = rule.chart a :=
  ClosedHistory.normalized_clip step (rule.closedAt a) (rule.closedAt b)
    (rule.closedAt_trim step) rule.state (funext rule.local_state) (funext rule.local_state)

def atlas : PrefixAtlas O rule.state where
  chart := rule.chart
  overlaps {_ _} cutStep {a b} step {i _} value :=
    (congrArg (fun flow => ((flow.advance (a := a) (b := b) step).component i).apply value)
      (rule.charts_clip cutStep)).symm

def chain (start : O.Index) : DiagramChain (O.directed start) J :=
  rule.atlas.chain start

def history (start : O.Index) : LedgerHistory R (rule.chain start) :=
  rule.atlas.history start

end LedgerCutExtension
end NatCubical.Glue.Sections.PrincipalMatching
