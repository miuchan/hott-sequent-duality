import CubicalPrincipalMatchingTransfinite

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

namespace OrdinalShape

variable (O : OrdinalShape.{m})

theorem before_refl (a : O.Index) : O.atOrBefore a a := Or.inl rfl

theorem before_trans {a b c : O.Index} (first : O.atOrBefore a b) (next : O.atOrBefore b c) :
    O.atOrBefore a c := by
  rcases first with same | first
  · subst b
    exact next
  · rcases next with same | next
    · subst c
      exact Or.inr first
    · exact Or.inr (O.trans first next)

/-- The entire ordinal-like order is directed once an initial label is supplied. -/
def directed (start : O.Index) : DirectedStages.{m} where
  Stage := O.Index
  reaches := O.atOrBefore
  start := start
  refl := O.before_refl
  trans := O.before_trans
  upper a b := by
    rcases O.trichotomy a b with smaller | same | larger
    · exact ⟨b, Or.inr smaller, Or.inl rfl⟩
    · exact ⟨b, Or.inl same, Or.inl rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inr larger⟩

abbrev Closed (cut : O.Index) := {a : O.Index // O.atOrBefore a cut}

/-- Closed coordinates can be fed to an actual predecessor-plus-top construction. -/
noncomputable def closedToTop (cut : O.Index) (point : O.Closed cut) :
    Option {a : O.Index // O.before a cut} := by
  classical
  exact if same : point.val = cut then none else some ⟨point.val, point.property.resolve_left same⟩

theorem closedToTop_label (cut : O.Index) (point : O.Closed cut) :
    O.cutLabel cut (O.closedToTop cut point) = point.val := by
  classical
  by_cases same : point.val = cut
  · simp [closedToTop, same, cutLabel]
  · simp [closedToTop, same, cutLabel]

theorem closedToTop_monotone (cut : O.Index) (start : {a : O.Index // O.before a cut})
    {a b : O.Closed cut} (step : O.atOrBefore a.val b.val) :
    (O.predecessors cut start).withTop.reaches (O.closedToTop cut a) (O.closedToTop cut b) := by
  apply (O.cutLabel_reaches cut start _ _).mpr
  rw [O.closedToTop_label, O.closedToTop_label]
  exact step

end OrdinalShape

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

/-- An interpreted flow on a closed initial segment. It gives its own
    transitions, without referring to a global chain. -/
structure PrefixFlow (O : OrdinalShape.{m}) (cut : O.Index) (state : O.Closed cut → LedgerIteration.State R) where
  advance : ∀ {a b : O.Closed cut}, O.atOrBefore a.val b.val → DiagramMap (state a).carrier (state b).carrier
  identity : ∀ {a : O.Closed cut} {i d} (value : ((state a).carrier.carrier i).At d),
    ((advance (a := a) (b := a) (O.before_refl a.val)).component i).apply value = value
  compose : ∀ {a b c : O.Closed cut} (first : O.atOrBefore a.val b.val) (next : O.atOrBefore b.val c.val)
    {i d} (value : ((state a).carrier.carrier i).At d),
    ((advance (a := b) (b := c) next).component i).apply
      (((advance (a := a) (b := b) first).component i).apply value) =
      ((advance (a := a) (b := c) (O.before_trans first next)).component i).apply value
  rows : ∀ {a b : O.Closed cut} (step : O.atOrBefore a.val b.val),
    DemandInterpretation.Map (state a).live.records (state b).live.records (advance step)
  retains : ∀ {a b : O.Closed cut} (step : O.atOrBefore a.val b.val)
    {scope : DemandScope.{m,m,m} J} {env : scope.Env (state a).carrier} {test : DemandTest R scope},
    (state a).live.prior.records env test → (state b).live.prior.records (env.map (advance step)) test

namespace PrefixFlow

variable {O : OrdinalShape.{m}} {cut : O.Index}
  {HistoryStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} HistoryStages J}
  (history : LedgerHistory R P) (labels : O.Closed cut → HistoryStages.Stage)

def closedStates (a : O.Closed cut) : LedgerIteration.State R :=
  ⟨P.stage (labels a), history.live (labels a)⟩

/-- Reindex an already constructed history by the labels of an initial segment. -/
def ofHistory (monotone : ∀ {a b}, O.atOrBefore a.val b.val → HistoryStages.reaches (labels a) (labels b)) :
    PrefixFlow O cut (closedStates history labels) where
  advance step := P.advance (monotone step)
  identity value := P.identity value
  compose {_ _ _} first next {_ _} value := P.compose (monotone first) (monotone next) value
  rows step := history.transports (monotone step)
  retains {_ _} step {_ _ _} recorded := history.retains (monotone step) recorded

/-- A certified genuine limit extension, presented on its closed cut. -/
noncomputable def limitFlow (O : OrdinalShape.{m}) (cut : O.Index)
    (start : {a : O.Index // O.before a cut}) (P : DiagramChain.{m,m,m,m} (O.predecessors cut start) J)
    (earlier : LedgerHistory R P) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    PrefixFlow O cut (closedStates (HistoryStages := (O.predecessors cut start).withTop) (earlier.addLimit templates) (O.closedToTop cut)) :=
  ofHistory (HistoryStages := (O.predecessors cut start).withTop) (earlier.addLimit templates) (O.closedToTop cut) (O.closedToTop_monotone cut start)

/-- A certified principal successor extension, presented on its closed cut. -/
noncomputable def successorFlow (O : OrdinalShape.{m}) (cut : O.Index)
    (start : {a : O.Index // O.before a cut}) (P : DiagramChain.{m,m,m,m} (O.predecessors cut start) J)
    (earlier : LedgerHistory R P) (last : (O.predecessors cut start).Stage)
    (before : ∀ a, (O.predecessors cut start).reaches a last)
    (charts : Equations (StageAttachment.diagram (earlier.live last).oldRows (earlier.live last).ready)) :
    PrefixFlow O cut (closedStates (HistoryStages := (O.predecessors cut start).withTop) (earlier.addSuccessor before charts) (O.closedToTop cut)) :=
  ofHistory (HistoryStages := (O.predecessors cut start).withTop) (earlier.addSuccessor before charts) (O.closedToTop cut) (O.closedToTop_monotone cut start)

end PrefixFlow

/-- Agreement checks pointwise transport, not a pre-existing global map. -/
def ChartsAgree {O : OrdinalShape.{m}} {state : O.Index → LedgerIteration.State R}
    (chart : ∀ cut, PrefixFlow O cut (fun a => state a.val)) : Prop :=
  ∀ {smaller larger : O.Index}, (cutStep : O.atOrBefore smaller larger) →
    ∀ {a b : O.Closed smaller} (step : O.atOrBefore a.val b.val) {i d}
      (value : ((state a.val).carrier.carrier i).At d),
    (((chart smaller).advance (a := a) (b := b) step).component i).apply value =
      (((chart larger).advance
        (a := ⟨a.val, O.before_trans a.property cutStep⟩)
        (b := ⟨b.val, O.before_trans b.property cutStep⟩) step).component i).apply value

/-- Values live in a common named family. Local charts may be chosen
    independently, provided their actual transitions agree on overlaps. -/
structure PrefixAtlas (O : OrdinalShape.{m}) (state : O.Index → LedgerIteration.State R) where
  chart : ∀ cut, PrefixFlow O cut (fun a => state a.val)
  overlaps : ChartsAgree chart

namespace PrefixAtlas

variable {O : OrdinalShape.{m}} {state : O.Index → LedgerIteration.State R}
    (atlas : PrefixAtlas O state)

def advance {a b : O.Index} (step : O.atOrBefore a b) : DiagramMap (state a).carrier (state b).carrier :=
  (atlas.chart b).advance (a := ⟨a, step⟩) (b := ⟨b, O.before_refl b⟩) step

theorem agrees_on_chart {cut : O.Index} {a b : O.Closed cut}
    (step : O.atOrBefore a.val b.val) {i d} (value : ((state a.val).carrier.carrier i).At d) :
    ((atlas.advance step).component i).apply value =
      (((atlas.chart cut).advance (a := a) (b := b) step).component i).apply value :=
  atlas.overlaps b.property (a := ⟨a.val, step⟩) (b := ⟨b.val, O.before_refl b.val⟩) step value

/-- A single global chain is constructed from the local certified transports. -/
def chain (start : O.Index) : DiagramChain (O.directed start) J where
  stage a := (state a).carrier
  advance := atlas.advance
  identity {a _ _} value := (atlas.chart a).identity (a := ⟨a, O.before_refl a⟩) value
  compose {a b c i _} first next value := by
    let firstAt : O.Closed c := ⟨a, O.before_trans first next⟩
    let middleAt : O.Closed c := ⟨b, next⟩
    let lastAt : O.Closed c := ⟨c, O.before_refl c⟩
    exact (congrArg ((atlas.advance next).component i).apply
      (atlas.agrees_on_chart (a := firstAt) (b := middleAt) first value)).trans
        ((atlas.chart c).compose (a := firstAt) (b := middleAt) (c := lastAt) first next value)

def history (start : O.Index) : LedgerHistory R (atlas.chain start) where
  live a := (state a).live
  transports {a b} step := (atlas.chart b).rows (a := ⟨a, step⟩) (b := ⟨b, O.before_refl b⟩) step
  retains {a b} step {_ _ _} recorded :=
    (atlas.chart b).retains (a := ⟨a, step⟩) (b := ⟨b, O.before_refl b⟩) step recorded

end PrefixAtlas

namespace RecursiveAssembly

variable (O : OrdinalShape.{m})

abbrev Earlier (cut : O.Index) := ∀ b : O.Index, O.before b cut → LedgerIteration.State R

variable (makeTip : ∀ cut, Earlier (R := R) O cut → LedgerIteration.State R)

/-- Stage values are obtained by well-founded recursion on the actual cut order. -/
noncomputable def state : O.Index → LedgerIteration.State R :=
  O.wellFounded.fix makeTip

theorem state_eq (cut : O.Index) :
    state O makeTip cut = makeTip cut (fun prior _ => state O makeTip prior) :=
  WellFounded.fix_eq _ _ _

noncomputable def localStates (cut : O.Index) (earlier : Earlier (R := R) O cut)
    (point : O.Closed cut) : LedgerIteration.State R := by
  classical
  exact if same : point.val = cut then makeTip cut earlier
    else earlier point.val (point.property.resolve_left same)

theorem localStates_eq (cut : O.Index) (point : O.Closed cut) :
    localStates O makeTip cut (fun prior _ => state O makeTip prior) point = state O makeTip point.val := by
  classical
  by_cases same : point.val = cut
  · simp only [localStates, same]
    exact (state_eq O makeTip cut).symm
  · simp only [localStates, dite_eq_right same]

variable (makeFlow : ∀ cut,
  PrefixFlow O cut (localStates O makeTip cut (fun prior _ => state O makeTip prior)))

/-- Each locally certified diagram is transported to the recursively defined stage labels. -/
noncomputable def charts (cut : O.Index) : PrefixFlow O cut (fun point => state O makeTip point.val) :=
  (funext (localStates_eq O makeTip cut)) ▸ makeFlow cut

variable (overlap : ChartsAgree (charts O makeTip makeFlow))

noncomputable def atlas : PrefixAtlas O (state O makeTip) :=
  ⟨charts O makeTip makeFlow, overlap⟩

noncomputable def history (start : O.Index) : LedgerHistory R ((atlas O makeTip makeFlow overlap).chain start) :=
  (atlas O makeTip makeFlow overlap).history start

end RecursiveAssembly
end NatCubical.Glue.Sections.PrincipalMatching
