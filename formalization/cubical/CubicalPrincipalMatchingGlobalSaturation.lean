import CubicalPrincipalMatchingScheduledLanding

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {O : OrdinalShape.{m}}

namespace ScheduledLedger

/-- The obligations that every stage of the scheduler carries independently
    of its position in the ordinal. -/
structure ReadyState (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (stage : LedgerIteration.State R) : Prop where
  closed : LedgerIteration.ClosedBook stage.live.prior
  sameTemplates : stage.live.templates = templates
  reverse : LedgerIteration.InitialReverse stage

namespace ReadyState

theorem seed_ready (seed : LedgerIteration.State R) :
    ReadyState seed.live.templates (LedgerIteration.prepare seed) :=
  ⟨LedgerIteration.prepared_closed seed, rfl, LedgerIteration.prepared_initial_reverse seed⟩

end ReadyState

namespace ProcessedCut

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (charts : Equations (StageAttachment.diagram (data.history.limitState templates).oldRows
      (data.history.limitState templates).ready))

theorem tip_eq :
    (data.processed templates charts).state ⟨cut, O.before_refl cut⟩ =
      (⟨(data.history.limitState templates).next charts, (data.history.limitState templates).successor charts⟩ :
        LedgerIteration.State R) := by
  let incoming := data.history.processingIncoming templates charts
  let chain := data.chain.addTop incoming.cone
  let enlarged := data.history.addTop incoming
  have last : O.closedToTop cut ⟨cut, O.before_refl cut⟩ = none := by
    classical
    simp [OrdinalShape.closedToTop]
  exact congrArg (fun a : (O.predecessors cut data.start).withTop.Stage =>
    (⟨chain.stage a, enlarged.live a⟩ : LedgerIteration.State R)) last

theorem ready :
    ReadyState templates ((data.processed templates charts).state ⟨cut, O.before_refl cut⟩) := by
  rw [tip_eq data templates charts]
  exact ⟨LedgerIteration.closed_close _, rfl, fun row check =>
    (data.history.limitState templates).reverse_obligation charts row check⟩

theorem functional :
    LedgerIteration.TargetEvaluation.Functional ((data.processed templates charts).state ⟨cut, O.before_refl cut⟩).live.records := by
  rw [tip_eq data templates charts]
  change LedgerIteration.TargetEvaluation.Functional ((data.history.limitState templates).afterInterpretation charts)
  intro op first last same
  exact StageAttachment.next_functional (data.history.limitState templates).oldRows
    (data.history.limitState templates).ready ((data.history.limitState templates).seeds charts) first last same

end ProcessedCut

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    (charts : LedgerIteration.Charts (R := R))

theorem state_ready (cut : O.Index) :
    ReadyState seed.live.templates ((rule O seed charts).state cut) := by
  classical
  change ReadyState seed.live.templates ((rule O seed charts).closedAt cut |>.state ⟨cut, O.before_refl cut⟩)
  by_cases available : Nonempty {prior : O.Index // O.before prior cut}
  · let data : PredecessorFamily (R := R) O cut :=
      ⟨builtPast O seed charts cut, built_coherent O seed charts cut, Classical.choice available⟩
    let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
    have same : (rule O seed charts).closedAt cut = data.processed seed.live.templates (charts limit) :=
      processed_at_cut O seed charts cut available
    rw [same]
    exact ProcessedCut.ready data seed.live.templates (charts limit)
  · have same : (rule O seed charts).closedAt cut = seedClosed O cut seed := by
      rw [closedAt_eq_attach]
      unfold attach
      rw [dite_eq_right available]
    rw [same]
    exact ReadyState.seed_ready seed

theorem state_functional (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :
    LedgerIteration.TargetEvaluation.Functional ((rule O seed charts).state cut).live.records := by
  let data : PredecessorFamily (R := R) O cut :=
    ⟨builtPast O seed charts cut, built_coherent O seed charts cut, Classical.choice available⟩
  let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
  have same : (rule O seed charts).closedAt cut = data.processed seed.live.templates (charts limit) :=
    processed_at_cut O seed charts cut available
  change LedgerIteration.TargetEvaluation.Functional ((rule O seed charts).closedAt cut |>.state ⟨cut, O.before_refl cut⟩).live.records
  rw [same]
  exact ProcessedCut.functional data seed.live.templates (charts limit)

noncomputable abbrev rows (start : O.Index) := (history O seed charts start).rowChain

theorem rows_settle (start : O.Index) (later : ∀ a, ∃ b, O.before a b) :
    (rows O seed charts start).Settles := by
  intro a op first last same
  obtain ⟨b, before⟩ := later a
  let step : (O.directed start).reaches a b := Or.inr before
  let map := ((rule O seed charts).chain start).advance step
  let transport := (history O seed charts start).transports step
  have functional : LedgerIteration.TargetEvaluation.Functional ((history O seed charts start).live b).records :=
    state_functional O seed charts b ⟨⟨a, before⟩⟩
  have mapped : ∀ slot, ((history O seed charts start).live b).records.input (transport.row first) slot =
      ((history O seed charts start).live b).records.input (transport.row last) slot := by
    intro slot
    exact (transport.input first slot).trans
      ((congrArg (map.component (R.inputSort op slot)).apply (same slot)).trans (transport.input last slot).symm)
  exact ⟨b, step, (transport.output first).symm.trans
    ((functional (transport.row first) (transport.row last) mapped).trans (transport.output last))⟩

variable (start : O.Index)

variable {scope : DemandScope.{m,m,m} J}

/-- Only the fixed profile changes names; the two syntaxes use the same slots. -/
def oldTerm : {i : J.Obj} → {d : Nat} →
    DemandTerm (rows O seed charts start) scope i d → DemandTerm R scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub term => .restrict sub (oldTerm term)
  | _, _, .project arrow term => .project arrow (oldTerm term)
  | _, _, .call op terms => DemandTerm.call (R := R) (scope := scope) op (fun slot => oldTerm (terms slot))

noncomputable def newTerm : {i : J.Obj} → {d : Nat} →
    DemandTerm R scope i d → DemandTerm (rows O seed charts start) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub term => .restrict sub (newTerm term)
  | _, _, .project arrow term => .project arrow (newTerm term)
  | _, _, .call op terms => DemandTerm.call (R := rows O seed charts start) (scope := scope) op
      (fun slot => newTerm (terms slot))

theorem old_new_term {i d} (term : DemandTerm R scope i d) :
    oldTerm O seed charts start (newTerm O seed charts start term) = term := by
  induction term with
  | var _ => rfl
  | restrict sub term ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow term ih => exact congrArg (DemandTerm.project arrow) ih
  | call op terms ih => exact congrArg (DemandTerm.call op) (funext ih)

theorem new_old_term {i d} (term : DemandTerm (rows O seed charts start) scope i d) :
    newTerm O seed charts start (oldTerm O seed charts start term) = term := by
  induction term with
  | var _ => rfl
  | restrict sub term ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow term ih => exact congrArg (DemandTerm.project arrow) ih
  | call op terms ih => exact congrArg (DemandTerm.call op) (funext ih)

noncomputable abbrev assembledRecords (a : O.Index) : DemandInterpretation (rows O seed charts start) (((rule O seed charts).chain start).stage a) :=
  DemandInterpretation.stage (rows O seed charts start) a

theorem eval_to_old {a i d} {env : scope.Env (((rule O seed charts).chain start).stage a)}
    {term : DemandTerm (rows O seed charts start) scope i d} {value : ((((rule O seed charts).chain start).stage a).carrier i).At d}
    (evaluation : DemandTerm.Eval (assembledRecords O seed charts start a) env term value) :
    DemandTerm.Eval ((history O seed charts start).live a).records env (oldTerm O seed charts start term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := ((history O seed charts start).live a).records)
      (env := env) (fun slot => oldTerm O seed charts start (arguments slot)) row ih

theorem eval_to_new {a i d} {env : scope.Env (((rule O seed charts).chain start).stage a)}
    {term : DemandTerm R scope i d} {value : ((((rule O seed charts).chain start).stage a).carrier i).At d}
    (evaluation : DemandTerm.Eval ((history O seed charts start).live a).records env term value) :
    DemandTerm.Eval (assembledRecords O seed charts start a) env (newTerm O seed charts start term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := assembledRecords O seed charts start a)
      (env := env) (fun slot => newTerm O seed charts start (arguments slot)) row ih

def oldTest : DemandTest (rows O seed charts start) scope → DemandTest R scope
  | .defined term => .defined (oldTerm O seed charts start term)
  | .equal left right => .equal (oldTerm O seed charts start left) (oldTerm O seed charts start right)

noncomputable def newTest : DemandTest R scope → DemandTest (rows O seed charts start) scope
  | .defined term => .defined (newTerm O seed charts start term)
  | .equal left right => .equal (newTerm O seed charts start left) (newTerm O seed charts start right)

theorem old_new_test (test : DemandTest R scope) :
    oldTest O seed charts start (newTest O seed charts start test) = test := by
  cases test with
  | defined term => exact congrArg DemandTest.defined (old_new_term O seed charts start term)
  | equal left right =>
    simp only [oldTest, newTest, old_new_term O seed charts start left, old_new_term O seed charts start right]

theorem holds_to_old {a} {env : scope.Env (((rule O seed charts).chain start).stage a)}
    {test : DemandTest (rows O seed charts start) scope}
    (holds : test.Holds (assembledRecords O seed charts start a) env) :
    (oldTest O seed charts start test).Holds ((history O seed charts start).live a).records env := by
  cases test with
  | defined term =>
    obtain ⟨value, evaluated⟩ := holds
    exact ⟨value, eval_to_old O seed charts start evaluated⟩
  | equal left right =>
    obtain ⟨value, first, last⟩ := holds
    exact ⟨value, eval_to_old O seed charts start first, eval_to_old O seed charts start last⟩

variable (later : ∀ a, ∃ b, O.before a b)

/-- Every local ledger rule is supplied by the actual global transitions. -/
def globalLedger (Γ : DemandScope.{m,m,m} J) : DemandLedger (rows O seed charts start) Γ where
  demand a {_ _} env term := ((history O seed charts start).live a).prior.records env
    (.defined (oldTerm O seed charts start term))
  transport {_ _ _ _} step {_ _} recorded := (history O seed charts start).retains step recorded
  restricts {a _ _ _ _ _ _} recorded := (state_ready O seed charts a).closed (.restrict (.seed recorded))
  projects {a _ _ _ _ _ _} recorded := (state_ready O seed charts a).closed (.project (.seed recorded))
  arguments {a _ _ _} recorded slot := (state_ready O seed charts a).closed (.argument (.seed recorded) slot)
  assigns {a _ _ _} recorded values evaluations := by
    obtain ⟨b, earlier⟩ := later a
    obtain ⟨row, exactInputs⟩ := (global_landing O seed charts start earlier).call recorded values
      (fun slot => eval_to_old O seed charts start (evaluations slot))
    exact ⟨b, Or.inr earlier, row, exactInputs⟩

def globalEqualityLedger (Γ : DemandScope.{m,m,m} J) : EqualityDemandLedger (rows O seed charts start) Γ where
  toDemandLedger := globalLedger O seed charts start later Γ
  equation a {_ _} env left right := ((history O seed charts start).live a).prior.records env
    (.equal (oldTerm O seed charts start left) (oldTerm O seed charts start right))
  equation_transport {_ _ _ _} step {_ _ _} recorded := (history O seed charts start).retains step recorded
  equation_arguments {a _ _ _ _ _} recorded :=
    ⟨(state_ready O seed charts a).closed (.left (.seed recorded)),
      (state_ready O seed charts a).closed (.right (.seed recorded))⟩
  equation_settles {a _ _ _ _ _ _ _} recorded fromLeft fromRight := by
    obtain ⟨b, earlier⟩ := later a
    exact ⟨b, Or.inr earlier, (global_landing O seed charts start earlier).equality recorded
      (eval_to_old O seed charts start fromLeft) (eval_to_old O seed charts start fromRight)⟩

theorem recording_translates {a} {Γ : DemandScope.{m,m,m} J}
    {env : Γ.Env (((rule O seed charts).chain start).stage a)} (test : DemandTest R Γ) :
    (globalEqualityLedger O seed charts start later Γ).recorded a env (newTest O seed charts start test) ↔
      ((history O seed charts start).live a).prior.records env test := by
  cases test with
  | defined term =>
    change ((history O seed charts start).live a).prior.records env
      (.defined (oldTerm O seed charts start (newTerm O seed charts start term))) ↔ _
    rw [old_new_term O seed charts start term]
  | equal left right =>
    change ((history O seed charts start).live a).prior.records env
      (.equal (oldTerm O seed charts start (newTerm O seed charts start left))
        (oldTerm O seed charts start (newTerm O seed charts start right))) ↔ _
    rw [old_new_term O seed charts start left, old_new_term O seed charts start right]

theorem recorded_domain (a : O.Index) {op} (row : ((rule O seed charts).state a).live.records.Row op)
    (check : seed.live.templates.Index op) :
    ((rule O seed charts).state a).live.prior.records (scope := R.scopeOf op)
      (fun slot => ((rule O seed charts).state a).live.records.input row slot) (seed.live.templates.test op check) := by
  have recorded : ∀ current : ((rule O seed charts).state a).live.templates.Index op,
      ((rule O seed charts).state a).live.prior.records (scope := R.scopeOf op)
        (fun slot => ((rule O seed charts).state a).live.records.input row slot)
        (((rule O seed charts).state a).live.templates.test op current) :=
    fun current => (state_ready O seed charts a).reverse row current
  rw [(state_ready O seed charts a).sameTemplates] at recorded
  exact recorded check

/-- Both domain implications on the concrete chain, including reverse tests
    from the prepared seed and tests on newly assigned rows. -/
noncomputable def globalDomains : DemandDomains (rows O seed charts start) where
  TestIndex := seed.live.templates.Index
  test op check := newTest O seed charts start (seed.live.templates.test op check)
  ledger op := globalEqualityLedger O seed charts start later (R.scopeOf op)
  reverse a op row check :=
    (recording_translates O seed charts start later (seed.live.templates.test op check)).mpr
      (recorded_domain O seed charts a row check)
  forward {a op} env witnessed := by
    obtain ⟨b, earlier⟩ := later a
    have converted : ∀ check : seed.live.templates.Index op,
        (seed.live.templates.test op check).Holds ((history O seed charts start).live a).records env := by
      intro check
      exact old_new_test O seed charts start (seed.live.templates.test op check) ▸
        holds_to_old O seed charts start (witnessed check)
    have inherited : ∀ check : ((history O seed charts start).live b).templates.Index op,
        (((history O seed charts start).live b).templates.test op check).Holds
          ((history O seed charts start).live a).records env :=
      (state_ready O seed charts b).sameTemplates.symm ▸ converted
    obtain ⟨row, exactArgs⟩ := (global_landing O seed charts start earlier).eligible env inherited
    exact ⟨b, Or.inr earlier, row, funext exactArgs⟩

include later in
theorem seeded_test_at_limit (inputsBound : ∀ op, (O.directed start).HasCommonBound (R.Slot op))
    {a : O.Index} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env (((rule O seed charts).chain start).stage a)}
    {test : DemandTest R Γ} (recorded : ((history O seed charts start).live a).prior.records env test) :
    (newTest O seed charts start test).Holds (DemandInterpretation.limit (rows O seed charts start))
      (env.map (((rule O seed charts).chain start).inclusion a)) :=
  (globalEqualityLedger O seed charts start later Γ).discharge_test_in_colimit inputsBound
    ((recording_translates O seed charts start later test).mpr recorded)

theorem exact_supported_limit (inputsBound : ∀ op, (O.directed start).HasCommonBound (R.Slot op))
    (testsBound : ∀ op, (O.directed start).HasCommonBound (seed.live.templates.Index op))
    {op} (env : ((rows O seed charts start).scopeOf op).Env (((rule O seed charts).chain start).colimit)) :
    (rows O seed charts start).Realized env ↔
      ∀ check, ((globalDomains O seed charts start later).test op check).Holds
        (DemandInterpretation.limit (rows O seed charts start)) env :=
  (globalDomains O seed charts start later).exact_domains inputsBound testsBound env

include later in
theorem functional_supported_limit (inputsBound : ∀ op, (O.directed start).HasCommonBound (R.Slot op)) :
    (rows O seed charts start).colimitRows.Functional (fun _ _ first last => first = last) :=
  (rows O seed charts start).colimit_functional inputsBound (rows_settle O seed charts start later)

end ScheduledLedger

namespace DirectedStages

/-- A bound for a support type also bounds any subprofile embedded in it. -/
theorem bound_subprofile (S : DirectedStages.{m}) {Small Big : Type m} (bound : S.HasCommonBound Big)
    (address : Small → Big) (reflects : ∀ {first last}, address first = address last → first = last) :
    S.HasCommonBound Small := by
  classical
  intro witnesses
  let all (site : Big) : S.Stage :=
    if found : ∃ index, address index = site then witnesses (Classical.choose found) else S.start
  obtain ⟨common, above⟩ := bound all
  refine ⟨common, fun index => ?_⟩
  have found : ∃ probe, address probe = address index := ⟨index, rfl⟩
  have same := reflects (Classical.choose_spec found)
  have relation := above (address index)
  unfold all at relation
  rwa [dite_eq_left found, same] at relation

end DirectedStages

namespace ScheduledLedger

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
  (charts : LedgerIteration.Charts (R := R)) (start : O.Index)

/-- All support positions are externally supplied by the signature. -/
abbrev SignaturePositions (seed : LedgerIteration.State R) :=
  (op : R.Operation) × Sum (R.Slot op) (seed.live.templates.Index op)

structure SignatureBound : Prop where
  later : ∀ a : O.Index, ∃ b, O.before a b
  cover : (O.directed start).HasCommonBound (SignaturePositions seed)

/-- A declared common-stage principle for an ambient support bounds the
    actual signature when all its witness positions embed into that support. -/
theorem SignatureBound.of_support {Support : Type m}
    (later : ∀ a : O.Index, ∃ b, O.before a b)
    (bounded : (O.directed start).HasCommonBound Support)
    (address : SignaturePositions seed → Support)
    (reflects : ∀ {first last}, address first = address last → first = last) :
    SignatureBound O seed start :=
  ⟨later, (O.directed start).bound_subprofile bounded address reflects⟩

namespace SignatureBound

variable {O seed start} (bound : SignatureBound O seed start)

include bound in
theorem arguments (op : R.Operation) : (O.directed start).HasCommonBound (R.Slot op) :=
  (O.directed start).bound_subprofile bound.cover
    (fun slot => (⟨op, Sum.inl slot⟩ : SignaturePositions seed))
    (fun {_ _} same => Sum.inl.inj (eq_of_heq (Sigma.mk.inj same).2))

include bound in
theorem tests (op : R.Operation) : (O.directed start).HasCommonBound (seed.live.templates.Index op) :=
  (O.directed start).bound_subprofile bound.cover
    (fun check => (⟨op, Sum.inr check⟩ : SignaturePositions seed))
    (fun {_ _} same => Sum.inr.inj (eq_of_heq (Sigma.mk.inj same).2))

end SignatureBound

/-- Actual global domain exactness under one synchronized signature bound. -/
theorem exact_limit (bound : SignatureBound O seed start)
    {op} (env : ((rows O seed charts start).scopeOf op).Env (((rule O seed charts).chain start).colimit)) :
    (rows O seed charts start).Realized env ↔
      ∀ check, ((globalDomains O seed charts start bound.later).test op check).Holds
        (DemandInterpretation.limit (rows O seed charts start)) env :=
  exact_supported_limit O seed charts start bound.later bound.arguments bound.tests env

theorem functional_limit (bound : SignatureBound O seed start) :
    (rows O seed charts start).colimitRows.Functional (fun _ _ first last => first = last) :=
  functional_supported_limit O seed charts start bound.later bound.arguments

theorem recorded_test_limit (bound : SignatureBound O seed start)
    {a : O.Index} {Γ : DemandScope.{m,m,m} J} {env : Γ.Env (((rule O seed charts).chain start).stage a)}
    {test : DemandTest R Γ} (recorded : ((history O seed charts start).live a).prior.records env test) :
    (newTest O seed charts start test).Holds (DemandInterpretation.limit (rows O seed charts start))
      (env.map (((rule O seed charts).chain start).inclusion a)) :=
  seeded_test_at_limit O seed charts start bound.later bound.arguments recorded

end ScheduledLedger
end NatCubical.Glue.Sections.PrincipalMatching
