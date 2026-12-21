import CubicalPrincipalMatchingTarget

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

namespace DirectedStages

private def reachesTop (S : DirectedStages.{m}) : Option S.Stage → Option S.Stage → Prop
  | some a, some b => S.reaches a b
  | _, none => True
  | none, some _ => False

/-- The predecessor system with one new last stage. -/
def withTop (S : DirectedStages.{m}) : DirectedStages.{m} where
  Stage := Option S.Stage
  reaches := reachesTop S
  start := some S.start
  refl
    | none => True.intro
    | some a => S.refl a
  trans := by
    intro a b c first next
    cases a <;> cases b <;> cases c <;>
      first | exact False.elim first | exact False.elim next | exact True.intro | exact S.trans first next
  upper a b := ⟨none, by cases a <;> exact True.intro, by cases b <;> exact True.intro⟩

theorem reaches_top (S : DirectedStages.{m}) (stage : S.withTop.Stage) :
    S.withTop.reaches stage none := by
  cases stage <;> exact True.intro

end DirectedStages

/-- The cut interface uses a well-founded strict total order. A nonempty
    strict predecessor interval is a directed stage set. -/
structure OrdinalShape where
  Index : Type m
  before : Index → Index → Prop
  wellFounded : WellFounded before
  trans : ∀ {a b c}, before a b → before b c → before a c
  trichotomy : ∀ a b, before a b ∨ a = b ∨ before b a

namespace OrdinalShape

variable (O : OrdinalShape.{m})

def atOrBefore (a b : O.Index) : Prop := a = b ∨ O.before a b

theorem no_self (a : O.Index) : ¬ O.before a a :=
  O.wellFounded.induction (C := fun i => ¬ O.before i i) a (fun i lower self => lower i self self)

private theorem chains {a b c : O.Index} (first : O.atOrBefore a b) (last : O.atOrBefore b c) :
    O.atOrBefore a c := by
  rcases first with same | first
  · subst b
    exact last
  · rcases last with same | last
    · subst c
      exact Or.inr first
    · exact Or.inr (O.trans first last)

def predecessors (cut : O.Index) (start : {a : O.Index // O.before a cut}) : DirectedStages.{m} where
  Stage := {a : O.Index // O.before a cut}
  reaches a b := O.atOrBefore a.val b.val
  start := start
  refl _ := Or.inl rfl
  trans := O.chains
  upper a b := by
    rcases O.trichotomy a.val b.val with first | same | last
    · exact ⟨b, Or.inr first, Or.inl rfl⟩
    · exact ⟨b, Or.inl same, Or.inl rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inr last⟩

/-- The new last stage maps to the cut itself; older labels remain unchanged. -/
def cutLabel (cut : O.Index) : Option {a : O.Index // O.before a cut} → O.Index
  | none => cut
  | some a => a.val

theorem cutLabel_reaches (cut : O.Index) (start : {a : O.Index // O.before a cut})
    (a b : (O.predecessors cut start).withTop.Stage) :
    (O.predecessors cut start).withTop.reaches a b ↔ O.atOrBefore (O.cutLabel cut a) (O.cutLabel cut b) := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => True.intro⟩
    | some b =>
      constructor
      · exact False.elim
      · intro before
        rcases before with same | strict
        · have raw : cut = b.val := same
          have strict := b.property
          rw [← raw] at strict
          exact O.no_self cut strict
        · exact O.no_self cut (O.trans strict b.property)
  | some a =>
    cases b with
    | none => exact ⟨fun _ => Or.inr a.property, fun _ => True.intro⟩
    | some b => exact Iff.rfl

end OrdinalShape

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}

namespace DiagramChain

variable (P : DiagramChain.{m,m,m,m} S J) {tip : Diagram.{m,m,m} J}

private def identityDiagram (X : Diagram.{m,m,m} J) : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

def topStage (tip : Diagram.{m,m,m} J) : Option S.Stage → Diagram.{m,m,m} J
  | some a => P.stage a
  | none => tip

private def topAdvance (cone : P.Cocone tip) : {a b : Option S.Stage} →
    S.withTop.reaches a b → DiagramMap (P.topStage tip a) (P.topStage tip b)
  | some _, some _, step => P.advance step
  | some a, none, _ => cone.maps a
  | none, none, _ => identityDiagram tip
  | none, some _, impossible => False.elim impossible

/-- Adjoin a certified cocone as the new last stage, constructing all of
    the new transition maps and their composition equations. -/
def addTop (cone : P.Cocone tip) : DiagramChain S.withTop J where
  stage := P.topStage tip
  advance := P.topAdvance cone
  identity := by
    intro a i d value
    cases a with
    | none => rfl
    | some a => exact P.identity value
  compose := by
    intro a b c i d first next value
    cases a <;> cases b <;> cases c <;>
      first
      | exact False.elim first
      | exact False.elim next
      | rfl
      | exact P.compose first next value
      | exact cone.compatible first value

def colimitCocone : P.Cocone P.colimit where
  maps := P.inclusion
  compatible := P.include_move

/-- A certified limit step uses the actual colimit of the earlier chain. -/
def addLimit : DiagramChain S.withTop J := P.addTop P.colimitCocone

private def combine {A B D : Diagram.{m,m,m} J} (first : DiagramMap A B) (last : DiagramMap B D) :
    DiagramMap A D where
  component i := (first.component i).thenMap (last.component i)
  commutes arrow value := (last.commutes arrow ((first.component _).apply value)).trans
    (congrArg (last.component _).apply (first.commutes arrow value))

/-- When the predecessors have a last stage, its successor map determines
    the complete incoming cocone. -/
def principalCocone (last : S.Stage) (before : ∀ a, S.reaches a last)
    (successor : DiagramMap (P.stage last) tip) : P.Cocone tip where
  maps a := combine (P.advance (before a)) successor
  compatible {_ b i _} step value :=
    congrArg (successor.component i).apply (P.compose step (before b) value)

end DiagramChain

variable {Stages : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} Stages J}
    (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)

/-- A constructed prefix of live ledgers, with actual row and obligation transport. -/
structure LedgerHistory (P : DiagramChain.{m,m,m,m} S J) where
  live : ∀ a, LedgerStep.{m,m,m,m,m,m,m,m,m,m} R (P.stage a)
  transports : ∀ {a b} (step : S.reaches a b),
    DemandInterpretation.Map (live a).records (live b).records (P.advance step)
  retains : ∀ {a b} (step : S.reaches a b) {scope : DemandScope.{m,m,m} J}
    {env : scope.Env (P.stage a)} {test : DemandTest R scope},
    (live a).prior.records env test → (live b).prior.records (env.map (P.advance step)) test

namespace LedgerHistory

variable {R} {P : DiagramChain.{m,m,m,m} S J} (history : LedgerHistory R P)

structure Incoming {tip : Diagram.{m,m,m} J} (state : LedgerStep R tip) where
  cone : P.Cocone tip
  rows : ∀ a, DemandInterpretation.Map (history.live a).records state.records (cone.maps a)
  retains : ∀ a {scope : DemandScope.{m,m,m} J} {env : scope.Env (P.stage a)} {test : DemandTest R scope},
    (history.live a).prior.records env test → state.prior.records (env.map (cone.maps a)) test

private def topLive {tip : Diagram.{m,m,m} J} (state : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R tip) :
    (a : Option S.Stage) → LedgerStep.{m,m,m,m,m,m,m,m,m,m} R (P.topStage tip a)
  | some a => history.live a
  | none => state

def addTop {tip : Diagram.{m,m,m} J} {state : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R tip}
    (incoming : history.Incoming state) : LedgerHistory R (P.addTop incoming.cone) where
  live := history.topLive state
  transports {a b} step := by
    cases a with
    | none =>
      cases b with
      | none =>
        exact { row := fun row => row, input := fun _ _ => rfl, output := fun _ => rfl }
      | some _ => exact False.elim step
    | some a =>
      cases b with
      | none => exact incoming.rows a
      | some b => exact history.transports step
  retains {a b} step {scope env test} recorded := by
    cases a with
    | none =>
      cases b with
      | none => exact recorded
      | some _ => exact False.elim step
    | some a =>
      cases b with
      | none => exact incoming.retains a recorded
      | some b => exact history.retains step recorded

/-- All rows in the limit come from actual assigned rows at predecessors. -/
def limitInterpretation : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R P.colimit where
  Row op := (a : S.Stage) × (history.live a).records.Row op
  input {op} tagged slot :=
    ((P.inclusion tagged.1).component (R.inputSort op slot)).apply
      ((history.live tagged.1).records.input tagged.2 slot)
  output {op} tagged :=
    ((P.inclusion tagged.1).component (R.outputSort op)).apply ((history.live tagged.1).records.output tagged.2)

def limitBook : DemandBook R P.colimit where
  records env test := ∃ a, ∃ original,
    (history.live a).prior.records original test ∧ original.map (P.inclusion a) = env

/-- A limit starts with transported obligations and the domains of its actual rows. -/
def limitState (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    LedgerStep.{m,m,m,m,m,m,m,m,m,m} R P.colimit where
  records := history.limitInterpretation
  templates := templates
  prior := (history.limitBook.join (DemandBook.reverse templates history.limitInterpretation)).close

def limitIncoming (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    history.Incoming (history.limitState templates) where
  cone := P.colimitCocone
  rows a := { row := fun row => ⟨a, row⟩, input := fun _ _ => rfl, output := fun _ => rfl }
  retains a {_ _ _} recorded := .seed (Or.inl ⟨a, _, recorded, rfl⟩)

def addLimit (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) :
    LedgerHistory R P.addLimit :=
  history.addTop (history.limitIncoming templates)

variable {last : S.Stage} (before : ∀ a, S.reaches a last)
  (charts : Equations (StageAttachment.diagram (history.live last).oldRows (history.live last).ready))

def successorIncoming : history.Incoming ((history.live last).successor charts) where
  cone := P.principalCocone last before ((history.live last).transition charts)
  rows a :=
    let first := history.transports (before a)
    let next := (history.live last).interpretationMap charts
    { row := fun row => next.row (first.row row)
      input := fun row slot => (next.input (first.row row) slot).trans
        (congrArg (((history.live last).transition charts).component _).apply (first.input row slot))
      output := fun row => (next.output (first.row row)).trans
        (congrArg (((history.live last).transition charts).component _).apply (first.output row)) }
  retains a {_ _ _} recorded :=
    (history.live last).retains charts (history.retains (before a) recorded)

def addSuccessor :
    LedgerHistory R (P.addTop (history.successorIncoming before charts).cone) :=
  history.addTop (history.successorIncoming before charts)

/-- The supplied predecessor transport induces a genuine support-based row chain. -/
def rowChain : SupportBoundRowChain.{m,m,m,m,m,m,m} P where
  Operation := R.Operation
  Slot := R.Slot
  Row a := (history.live a).records.Row
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input a := (history.live a).records.input
  output a := (history.live a).records.output
  advance {_ _ _} step row := (history.transports step).row row
  input_move {_ _ _} step row slot := (history.transports step).input row slot
  output_move {_ _ _} step row := (history.transports step).output row

theorem lift_limit_inputs {op} (bounded : S.HasCommonBound (R.Slot op)) (env : (R.scopeOf op).Env P.colimit) :
    ∃ a, ∃ original : (R.scopeOf op).Env (P.stage a), original.map (P.inclusion a) = env := by
  obtain ⟨a, original, agrees⟩ := P.lift_bounded bounded (R.inputSort op) (R.inputCube op) env
  exact ⟨a, original, funext agrees⟩

theorem limit_functional (bounded : ∀ op, S.HasCommonBound (R.Slot op)) (settles : history.rowChain.Settles) :
    LedgerIteration.TargetEvaluation.Functional history.limitInterpretation := by
  intro op left right agrees
  exact history.rowChain.colimit_functional bounded settles (op := op) left right agrees

/-- Stagewise interpretations into a target are enough to interpret all old
    and backward domain obligations at the new limit. -/
structure TargetCone {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) where
  carriers : P.Cocone Y
  receives : ∀ a, DemandInterpretation.Map (history.live a).records target (carriers.maps a)
  sound : ∀ a {scope : DemandScope.{m,m,m} J} {env : scope.Env (P.stage a)} {test : DemandTest R scope},
    (history.live a).prior.records env test → test.Holds target (env.map (carriers.maps a))

namespace TargetCone

variable {history} {Y : Diagram.{m,m,m} J} {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  (cone : history.TargetCone target)

def factorRows : DemandInterpretation.Map history.limitInterpretation target cone.carriers.factor where
  row tagged := (cone.receives tagged.1).row tagged.2
  input tagged slot := (cone.receives tagged.1).input tagged.2 slot
  output tagged := (cone.receives tagged.1).output tagged.2

theorem sound_limit (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (reverse : ∀ {op} (row : target.Row op) (check : templates.Index op),
      (templates.test op check).Holds target (fun slot => target.input row slot))
    {scope : DemandScope.{m,m,m} J} {env : scope.Env P.colimit} {test : DemandTest R scope}
    (recorded : (history.limitState templates).prior.records env test) :
    test.Holds target (env.map cone.carriers.factor) := by
  apply ((history.limitBook.join (DemandBook.reverse templates history.limitInterpretation))).close_sound_over
    cone.carriers.factor target _ recorded
  intro scope env test seed
  rcases seed with old | back
  · obtain ⟨a, original, known, same⟩ := old
    have agrees : (original.map (P.inclusion a)).map cone.carriers.factor =
        original.map (cone.carriers.maps a) :=
      funext fun slot => cone.carriers.factor_include (original slot)
    rw [← same, agrees]
    exact cone.sound a known
  · cases back with
    | @onRow op row check =>
      have agrees : (DemandScope.Env.map (scope := R.scopeOf op) cone.carriers.factor
        (fun slot => history.limitInterpretation.input row slot)) =
          (fun slot => target.input (cone.factorRows.row row) slot) :=
        funext fun slot => (cone.factorRows.input row slot).symm
      rw [agrees]
      exact reverse (cone.factorRows.row row) check

theorem limit_map_unique (f : DiagramMap P.colimit Y)
    (same : ∀ a i d (value : ((P.stage a).carrier i).At d),
      (f.component i).apply (((P.inclusion a).component i).apply value) =
        ((cone.carriers.maps a).component i).apply value) :
    f = cone.carriers.factor :=
  cone.carriers.factor_unique f same

end TargetCone
end LedgerHistory

namespace OmegaLedger

open LedgerIteration

variable {Stages : DirectedStages} {Sorts : SortCategory} {C : DiagramChain.{0,0,0,0} Stages Sorts}
    {R : SupportBoundRowChain.{0,0,0,0,0,0,0} C}
    (select : Charts (R := R)) (seed : State R)

/-- The predecessor system is the actual generated sequence, with its
    transported rows and recorded demands. -/
def naturalHistory : LedgerHistory R (sequence select seed).chain where
  live n := (atStage select seed n).live
  transports {a b} steps :=
    { row row := advanceRow select seed a b steps row
      input row slot := input_advanced select seed steps row slot
      output row := output_advanced select seed steps row }
  retains {_ _} steps {_ _ _} recorded := retained_along_sequence select seed steps recorded

theorem no_last_natural : ¬ (∃ last : Nat, ∀ n : Nat, n ≤ last) := by
  rintro ⟨last, all⟩
  exact Nat.not_succ_le_self last (all (last + 1))

/-- An actual limit stage after all the generated finite stages. -/
def omega : LedgerHistory R (sequence select seed).chain.addLimit :=
  (naturalHistory select seed).addLimit seed.live.templates

theorem omega_inputs_lift {op} (bounded : DirectedStages.natural.HasCommonBound (R.Slot op))
    (env : (R.scopeOf op).Env ((sequence select seed).chain.colimit)) :
    ∃ n, ∃ original : (R.scopeOf op).Env ((sequence select seed).stage n),
      original.map ((sequence select seed).chain.inclusion n) = env :=
  LedgerHistory.lift_limit_inputs (P := (sequence select seed).chain) (R := R) bounded env

theorem omega_rows_functional (bounded : ∀ op, DirectedStages.natural.HasCommonBound (R.Slot op)) :
    TargetEvaluation.Functional (naturalHistory select seed).limitInterpretation :=
  (naturalHistory select seed).limit_functional bounded (rows_settle select seed)

/-- Resume the actual attachment policy at the limit itself. -/
def afterOmega
    (charts : Equations (StageAttachment.diagram ((omega select seed).live none).oldRows
      ((omega select seed).live none).ready)) :=
  (omega select seed).addSuccessor (last := none) (DirectedStages.natural.reaches_top) charts

end OmegaLedger

end NatCubical.Glue.Sections.PrincipalMatching
