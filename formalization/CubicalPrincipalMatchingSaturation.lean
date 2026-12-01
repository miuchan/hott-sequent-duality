import CubicalPrincipalMatchingLedger

namespace NatCubical.Glue.Sections.PrincipalMatching.LedgerIteration

open NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
    {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

variable (select : Charts (R := R)) (initial : State R)

def nextInterpretation (n : Nat) : DemandInterpretation.Map
    (atStage select initial n).live.records (atStage select initial (n + 1)).live.records
    ((sequence select initial).next n) :=
  (atStage select initial n).live.interpretationMap (select _)

/-- The actual row map iterates transport of an assigned row into the successor quotient. -/
def advanceRow (a : Nat) : (b : Nat) → a ≤ b → {op : R.Operation} →
    (atStage select initial a).live.records.Row op → (atStage select initial b).live.records.Row op
  | 0, below => by
    have same : a = 0 := Nat.eq_zero_of_le_zero below
    subst a
    exact fun row => row
  | b + 1, below =>
    if same : a = b + 1 then by
      subst a
      exact fun row => row
    else fun row => (nextInterpretation select initial b).row
      (advanceRow a b (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne below same)) row)

theorem advanceRow_same {a op} (row : (atStage select initial a).live.records.Row op) :
    advanceRow select initial a a (Nat.le_refl a) row = row := by
  cases a <;> simp [advanceRow]

theorem advanceRow_next {a b op} (below : a ≤ b) (row : (atStage select initial a).live.records.Row op) :
    advanceRow select initial a (b + 1) (Nat.le_succ_of_le below) row =
      (nextInterpretation select initial b).row (advanceRow select initial a b below row) := by
  have different : a ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le below)
  simp [advanceRow, different]

theorem input_advanced {a b op} (steps : a ≤ b)
    (row : (atStage select initial a).live.records.Row op) (slot : R.Slot op) :
    (atStage select initial b).live.records.input (advanceRow select initial a b steps row) slot =
      (((sequence select initial).advance a b steps).component (R.inputSort op slot)).apply
        ((atStage select initial a).live.records.input row slot) := by
  induction steps with
  | refl =>
    rw [advanceRow_same]
    exact ((sequence select initial).advance_refl _).symm
  | @step b before ih =>
    have advanced := advanceRow_next select initial before row
    change (atStage select initial (b + 1)).live.records.input
      (advanceRow select initial a (b + 1) (Nat.le_succ_of_le before) row) slot = _
    rw [advanced, (nextInterpretation select initial b).input, ih]
    exact ((sequence select initial).advance_step before _).symm

theorem output_advanced {a b op} (steps : a ≤ b)
    (row : (atStage select initial a).live.records.Row op) :
    (atStage select initial b).live.records.output (advanceRow select initial a b steps row) =
      (((sequence select initial).advance a b steps).component (R.outputSort op)).apply
        ((atStage select initial a).live.records.output row) := by
  induction steps with
  | refl =>
    rw [advanceRow_same]
    exact ((sequence select initial).advance_refl _).symm
  | @step b before ih =>
    have advanced := advanceRow_next select initial before row
    change (atStage select initial (b + 1)).live.records.output
      (advanceRow select initial a (b + 1) (Nat.le_succ_of_le before) row) = _
    rw [advanced, (nextInterpretation select initial b).output, ih]
    exact ((sequence select initial).advance_step before _).symm

/-- The rows of the constructed sequence, rather than a supplied chain of rows. -/
def rowChain : SupportBoundRowChain (sequence select initial).chain where
  Operation := R.Operation
  Slot := R.Slot
  Row n := (atStage select initial n).live.records.Row
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input a := (atStage select initial a).live.records.input
  output a := (atStage select initial a).live.records.output
  advance {a b op} steps row := advanceRow select initial a b steps (op := op) row
  input_move steps row slot := input_advanced select initial steps row slot
  output_move steps row := output_advanced select initial steps row

theorem advance_to_next (a : Nat) {i d} (value : (((sequence select initial).stage a).carrier i).At d) :
    (((sequence select initial).advance a (a + 1) (Nat.le_succ a)).component i).apply value =
      (((sequence select initial).next a).component i).apply value := by
  rw [(sequence select initial).advance_step (Nat.le_refl a), (sequence select initial).advance_refl]

theorem rows_settle : (rowChain select initial).Settles := by
  intro a op left right same
  change Nat at a
  let live := (atStage select initial a).live
  let charts := select (atStage select initial a)
  let transition := live.transition charts
  have agree : ∀ slot, (transition.component (R.inputSort op slot)).apply (live.records.input left slot) =
      (transition.component (R.inputSort op slot)).apply (live.records.input right slot) :=
    fun slot => congrArg (transition.component (R.inputSort op slot)).apply (same slot)
  have equal := StageAttachment.settles_old live.oldRows live.ready (live.seeds charts) left right agree
  let next : DirectedStages.natural.Stage := a + 1
  have reaches : DirectedStages.natural.reaches a next := Nat.le_succ a
  refine ⟨next, reaches, ?_⟩
  exact (advance_to_next select initial a (live.records.output left)).trans
    (equal.trans (advance_to_next select initial a (live.records.output right)).symm)

variable {scope : DemandScope.{m,m,m} J}

/-- Only the fixed profile changes names; the two syntaxes use the same slots. -/
def oldTerm : {i : J.Obj} → {d : Nat} →
    DemandTerm (rowChain select initial) scope i d → DemandTerm R scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub term => .restrict sub (oldTerm term)
  | _, _, .project arrow term => .project arrow (oldTerm term)
  | _, _, .call op terms => DemandTerm.call (R := R) (scope := scope) op (fun slot => oldTerm (terms slot))

def newTerm : {i : J.Obj} → {d : Nat} →
    DemandTerm R scope i d → DemandTerm (rowChain select initial) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub term => .restrict sub (newTerm term)
  | _, _, .project arrow term => .project arrow (newTerm term)
  | _, _, .call op terms => DemandTerm.call (R := rowChain select initial) (scope := scope) op
      (fun slot => newTerm (terms slot))

theorem old_new_term {i d} (term : DemandTerm R scope i d) :
    oldTerm select initial (newTerm select initial term) = term := by
  induction term with
  | var _ => rfl
  | restrict sub term ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow term ih => exact congrArg (DemandTerm.project arrow) ih
  | call op terms ih => exact congrArg (DemandTerm.call op) (funext ih)

theorem new_old_term {i d} (term : DemandTerm (rowChain select initial) scope i d) :
    newTerm select initial (oldTerm select initial term) = term := by
  induction term with
  | var _ => rfl
  | restrict sub term ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow term ih => exact congrArg (DemandTerm.project arrow) ih
  | call op terms ih => exact congrArg (DemandTerm.call op) (funext ih)

abbrev assembledRecords (a : Nat) : DemandInterpretation (rowChain select initial) ((sequence select initial).stage a) :=
  DemandInterpretation.stage (rowChain select initial) a

theorem eval_to_old {a i d} {env : scope.Env ((sequence select initial).stage a)}
    {term : DemandTerm (rowChain select initial) scope i d} {value : (((sequence select initial).stage a).carrier i).At d}
    (evaluation : DemandTerm.Eval (assembledRecords select initial a) env term value) :
    DemandTerm.Eval (atStage select initial a).live.records env (oldTerm select initial term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := (atStage select initial a).live.records)
      (env := env) (fun slot => oldTerm select initial (arguments slot)) row ih

theorem eval_to_new {a i d} {env : scope.Env ((sequence select initial).stage a)}
    {term : DemandTerm R scope i d} {value : (((sequence select initial).stage a).carrier i).At d}
    (evaluation : DemandTerm.Eval (atStage select initial a).live.records env term value) :
    DemandTerm.Eval (assembledRecords select initial a) env (newTerm select initial term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := assembledRecords select initial a)
      (env := env) (fun slot => newTerm select initial (arguments slot)) row ih

def oldTest : DemandTest (rowChain select initial) scope → DemandTest R scope
  | .defined term => .defined (oldTerm select initial term)
  | .equal left right => .equal (oldTerm select initial left) (oldTerm select initial right)

def newTest : DemandTest R scope → DemandTest (rowChain select initial) scope
  | .defined term => .defined (newTerm select initial term)
  | .equal left right => .equal (newTerm select initial left) (newTerm select initial right)

theorem old_new_test (test : DemandTest R scope) :
    oldTest select initial (newTest select initial test) = test := by
  cases test with
  | defined term => exact congrArg DemandTest.defined (old_new_term select initial term)
  | equal left right =>
    simp only [oldTest, newTest, old_new_term select initial left, old_new_term select initial right]

theorem holds_to_old {a} {env : scope.Env ((sequence select initial).stage a)}
    {test : DemandTest (rowChain select initial) scope}
    (holds : test.Holds (assembledRecords select initial a) env) :
    (oldTest select initial test).Holds (atStage select initial a).live.records env := by
  cases test with
  | defined term =>
    obtain ⟨value, evaluated⟩ := holds
    exact ⟨value, eval_to_old select initial evaluated⟩
  | equal left right =>
    obtain ⟨value, first, last⟩ := holds
    exact ⟨value, eval_to_old select initial first, eval_to_old select initial last⟩

abbrev ClosedBook {X : Diagram.{m,m,m} J} (book : DemandBook R X) :=
  ∀ {Γ : DemandScope.{m,m,m} J} {env : Γ.Env X} {test : DemandTest R Γ},
    book.close.records env test → book.records env test

theorem closed_close {X : Diagram.{m,m,m} J} (book : DemandBook R X) : ClosedBook book.close := by
  intro Γ env test witness
  induction witness with
  | seed already => exact already
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | restrict _ ih => exact .restrict ih
  | project _ ih => exact .project ih
  | argument slotClosure slot ih => exact .argument ih slot

/-- The initial book starts closed and already records the domains of its given rows. -/
def prepare (seed : State R) : State R where
  carrier := seed.carrier
  live :=
    { records := seed.live.records
      templates := seed.live.templates
      prior := (seed.live.prior.join (DemandBook.reverse seed.live.templates seed.live.records)).close }

theorem prepared_closed (seed : State R) : ClosedBook (prepare seed).live.prior :=
  closed_close _

theorem prepared_reverse (seed : State R) {op} (row : (prepare seed).live.records.Row op)
    (check : (prepare seed).live.templates.Index op) :
    (prepare seed).live.prior.records (scope := R.scopeOf op)
      (fun slot => (prepare seed).live.records.input row slot) ((prepare seed).live.templates.test op check) :=
  .seed (Or.inr (.onRow row check))

theorem stage_closed (atStart : ClosedBook initial.live.prior) (a : Nat) :
    ClosedBook (atStage select initial a).live.prior := by
  cases a with
  | zero => exact atStart
  | succ n => exact closed_close _

/-- The actual iterated books give each local demand-ledger rule. -/
def assembledLedger (atStart : ClosedBook initial.live.prior) (Γ : DemandScope.{m,m,m} J) :
    DemandLedger (rowChain select initial) Γ where
  demand a {_ _} env term := (atStage select initial a).live.prior.records env (.defined (oldTerm select initial term))
  transport {_ _ _ _} steps {_ _} recorded := retained_along_sequence select initial steps recorded
  restricts {a _ _ _ _ _ _} recorded := stage_closed select initial atStart a (.restrict (.seed recorded))
  projects {a _ _ _ _ _ _} recorded := stage_closed select initial atStart a (.project (.seed recorded))
  arguments {a _ _ _} recorded slot := stage_closed select initial atStart a (.argument (.seed recorded) slot)
  assigns {a op env terms} recorded values evaluations := by
    change Nat at a
    obtain ⟨row, exactInputs⟩ := services_at_successor select initial recorded values
      (fun slot => eval_to_old select initial (evaluations slot))
    let next : DirectedStages.natural.Stage := (a : Nat) + 1
    have reaches : DirectedStages.natural.reaches a next := Nat.le_succ _
    refine ⟨next, reaches, row, ?_⟩
    intro slot
    exact (exactInputs slot).trans (advance_to_next select initial a (values slot)).symm

def assembledEqualityLedger (atStart : ClosedBook initial.live.prior) (Γ : DemandScope.{m,m,m} J) :
    EqualityDemandLedger (rowChain select initial) Γ where
  toDemandLedger := assembledLedger select initial atStart Γ
  equation a {_ _} env left right := (atStage select initial a).live.prior.records env
    (.equal (oldTerm select initial left) (oldTerm select initial right))
  equation_transport {_ _ _ _} steps {_ _ _} recorded := retained_along_sequence select initial steps recorded
  equation_arguments {a _ _ _ _ _} recorded :=
    ⟨stage_closed select initial atStart a (.left (.seed recorded)),
      stage_closed select initial atStart a (.right (.seed recorded))⟩
  equation_settles {a _ _ _ _ _ _ _} recorded fromLeft fromRight := by
    change Nat at a
    have same := settles_at_successor select initial recorded
      (eval_to_old select initial fromLeft) (eval_to_old select initial fromRight)
    let next : DirectedStages.natural.Stage := (a : Nat) + 1
    have reaches : DirectedStages.natural.reaches a next := Nat.le_succ _
    exact ⟨next, reaches, (advance_to_next select initial a _).trans (same.trans
      (advance_to_next select initial a _).symm)⟩

theorem recording_translates (atStart : ClosedBook initial.live.prior) {a}
    {Γ : DemandScope.{m,m,m} J} {env : Γ.Env ((sequence select initial).stage a)}
    (test : DemandTest R Γ) :
    (assembledEqualityLedger select initial atStart Γ).recorded a env (newTest select initial test) ↔
      (atStage select initial a).live.prior.records env test := by
  cases test with
  | defined term =>
    change (atStage select initial a).live.prior.records env
      (.defined (oldTerm select initial (newTerm select initial term))) ↔ _
    rw [old_new_term select initial term]
  | equal left right =>
    change (atStage select initial a).live.prior.records env
      (.equal (oldTerm select initial (newTerm select initial left))
        (oldTerm select initial (newTerm select initial right))) ↔ _
    rw [old_new_term select initial left, old_new_term select initial right]

theorem templates_constant (n : Nat) :
    (atStage select initial n).live.templates = initial.live.templates := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

abbrev InitialReverse (initial : State R) :=
  ∀ {op} (row : initial.live.records.Row op) (check : initial.live.templates.Index op),
    initial.live.prior.records (scope := R.scopeOf op)
      (fun slot => initial.live.records.input row slot) (initial.live.templates.test op check)

theorem prepared_initial_reverse (seed : State R) : InitialReverse (prepare seed) :=
  fun row check => prepared_reverse seed row check

theorem recorded_domain (reverseStart : InitialReverse initial) (a : Nat) {op}
    (row : (atStage select initial a).live.records.Row op) (check : initial.live.templates.Index op) :
    (atStage select initial a).live.prior.records (scope := R.scopeOf op)
      (fun slot => (atStage select initial a).live.records.input row slot)
      (initial.live.templates.test op check) := by
  cases a with
  | zero => exact reverseStart row check
  | succ a =>
    have current : ∀ c : (atStage select initial (a + 1)).live.templates.Index op,
        (atStage select initial (a + 1)).live.prior.records (scope := R.scopeOf op)
          (fun slot => (atStage select initial (a + 1)).live.records.input row slot)
          ((atStage select initial (a + 1)).live.templates.test op c) :=
      fun c => reverse_at_successor select initial row c
    rw [templates_constant select initial (a + 1)] at current
    exact current check

/-- Forward and reverse domain rules are provided by the actual ledger stages. -/
def assembledDomains (atStart : ClosedBook initial.live.prior) (reverseStart : InitialReverse initial) :
    DemandDomains (rowChain select initial) where
  TestIndex := initial.live.templates.Index
  test op check := newTest select initial (initial.live.templates.test op check)
  ledger op := assembledEqualityLedger select initial atStart (R.scopeOf op)
  reverse a op row check :=
    (recording_translates select initial atStart (initial.live.templates.test op check)).mpr
      (recorded_domain select initial reverseStart a row check)
  forward {a op} env witnessed := by
    change Nat at a
    change R.Operation at op
    have converted : ∀ check : initial.live.templates.Index op,
        (initial.live.templates.test op check).Holds (atStage select initial a).live.records env := by
      intro check
      have oldHolds := holds_to_old select initial (witnessed check)
      exact old_new_test select initial (initial.live.templates.test op check) ▸ oldHolds
    have inherited : ∀ check : (atStage select initial a).live.templates.Index op,
        ((atStage select initial a).live.templates.test op check).Holds (atStage select initial a).live.records env :=
      (templates_constant select initial a).symm ▸ converted
    obtain ⟨row, exactArgs⟩ := (atStage select initial a).live.services_eligible (select _) env inherited
    let next : DirectedStages.natural.Stage := (a : Nat) + 1
    have reaches : DirectedStages.natural.reaches a next := Nat.le_succ _
    refine ⟨next, reaches, row, ?_⟩
    exact funext fun slot => (exactArgs slot).trans (advance_to_next select initial a (env slot)).symm

abbrev preparedRows (seed : State R) := rowChain select (prepare seed)

def preparedDomains (seed : State R) : DemandDomains (preparedRows select seed) :=
  assembledDomains select (prepare seed) (prepared_closed seed) (prepared_initial_reverse seed)

/-- Every recorded test of a concrete stage has its translated interpretation
    in the limit. In particular this applies to any demand placed in the seed. -/
theorem recorded_at_limit (seed : State R)
    (inputsBound : ∀ op, DirectedStages.natural.HasCommonBound (R.Slot op))
    {a : Nat} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env ((sequence select (prepare seed)).stage a)}
    {test : DemandTest R Γ}
    (recorded : (atStage select (prepare seed) a).live.prior.records env test) :
    (newTest select (prepare seed) test).Holds (DemandInterpretation.limit (preparedRows select seed))
      (env.map ((sequence select (prepare seed)).chain.inclusion a)) :=
  (assembledEqualityLedger select (prepare seed) (prepared_closed seed) Γ).discharge_test_in_colimit
    inputsBound ((recording_translates select (prepare seed) (prepared_closed seed) test).mpr recorded)

theorem seed_at_limit (seed : State R)
    (inputsBound : ∀ op, DirectedStages.natural.HasCommonBound (R.Slot op))
    {Γ : DemandScope.{m,m,m} J} {env : Γ.Env seed.carrier} {test : DemandTest R Γ}
    (recorded : seed.live.prior.records env test) :
    (newTest select (prepare seed) test).Holds (DemandInterpretation.limit (preparedRows select seed))
      (env.map ((sequence select (prepare seed)).chain.inclusion (0 : Nat))) :=
  recorded_at_limit select seed inputsBound (a := 0) (.seed (Or.inl recorded))

theorem exact_supported_limit (seed : State R)
    (inputsBound : ∀ op, DirectedStages.natural.HasCommonBound (R.Slot op))
    (testsBound : ∀ op, DirectedStages.natural.HasCommonBound (seed.live.templates.Index op))
    {op} (env : ((preparedRows select seed).scopeOf op).Env
      ((sequence select (prepare seed)).chain.colimit)) :
    (preparedRows select seed).Realized env ↔
      ∀ check, ((preparedDomains select seed).test op check).Holds
        (DemandInterpretation.limit (preparedRows select seed)) env :=
  (preparedDomains select seed).exact_domains inputsBound testsBound env

theorem functional_supported_limit (seed : State R)
    (inputsBound : ∀ op, DirectedStages.natural.HasCommonBound (R.Slot op)) :
    (preparedRows select seed).colimitRows.Functional (fun _ _ first last => first = last) :=
  (preparedRows select seed).colimit_functional inputsBound (rows_settle select (prepare seed))

/-- An explicit finite enumeration, without a decidable-equality assumption on the support. -/
structure FiniteCover (Support : Type m) where
  count : Nat
  atIndex : Fin count → Support
  indexOf : Support → Fin count
  covers : ∀ point, atIndex (indexOf point) = point

theorem FiniteCover.bounded {Support : Type m} (cover : FiniteCover Support) :
    DirectedStages.natural.HasCommonBound Support := by
  intro stages
  obtain ⟨common, later⟩ := DirectedStages.finite_bound DirectedStages.natural cover.count
    (fun slot => stages (cover.atIndex slot))
  refine ⟨common, fun point => ?_⟩
  exact (cover.covers point) ▸ later (cover.indexOf point)

theorem exact_finite_limit (seed : State R)
    (inputCover : ∀ op, FiniteCover (R.Slot op))
    (testCover : ∀ op, FiniteCover (seed.live.templates.Index op))
    {op} (env : ((preparedRows select seed).scopeOf op).Env
      ((sequence select (prepare seed)).chain.colimit)) :
    (preparedRows select seed).Realized env ↔
      ∀ check, ((preparedDomains select seed).test op check).Holds
        (DemandInterpretation.limit (preparedRows select seed)) env :=
  exact_supported_limit select seed (fun op => (inputCover op).bounded) (fun op => (testCover op).bounded) env

theorem functional_finite_limit (seed : State R)
    (inputCover : ∀ op, FiniteCover (R.Slot op)) :
    (preparedRows select seed).colimitRows.Functional (fun _ _ first last => first = last) :=
  functional_supported_limit select seed (fun op => (inputCover op).bounded)

/-- The Nat limit receives the unique map determined by compatible
    row-preserving target maps on the concrete stages. -/
theorem factor_target (seed : State R) {Y : Diagram.{m,m,m} J}
    {target : DemandInterpretation (preparedRows select seed) Y}
    (cocone : RowCocone (preparedRows select seed) target) :
    ∃ factor : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y,
      Nonempty (DemandInterpretation.Map (DemandInterpretation.limit (preparedRows select seed)) target factor) ∧
      ∀ f : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y,
        (∀ a i d (value : (((sequence select (prepare seed)).stage a).carrier i).At d),
          (f.component i).apply ((((sequence select (prepare seed)).chain.inclusion a).component i).apply value) =
            ((cocone.cone.maps a).component i).apply value) → f = factor :=
  ⟨cocone.cone.factor, ⟨cocone.factorRows⟩, fun f onStages => cocone.factor_unique f onStages⟩

end NatCubical.Glue.Sections.PrincipalMatching.LedgerIteration
