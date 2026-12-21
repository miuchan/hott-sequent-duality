import CubicalSignatureSequentialComputationComparison

namespace NatCubical.Glue.Sections.SignatureDynamicComputationSemantics

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureComputedBatches (Batch)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

abbrev Model (stage : StageType) := AdaptiveSequential.Chain.Model stage

variable {middle : StageType} (step : AdaptiveSequential.Step middle) (before : Model middle)
  (batch : Batch step.next.compiled before.carrier)

noncomputable abbrev nextSeed := SignatureAppendedComputationSemantics.seed step before.rows batch

/-- The next assignments live on the actual carrier of the intermediate
model. Closing the current batch supplies the next carrier and rows. -/
noncomputable def advance : Model step.next :=
  ⟨step.next.compiled.Free (nextSeed step before batch), step.next.compiled.freeRows (nextSeed step before batch)⟩

noncomputable abbrev advanceUnit := step.next.compiled.unit (nextSeed step before batch)

theorem advanced_full : step.next.Full (advance step before batch).rows :=
  step.next.compiled.free_is_source_model (nextSeed step before batch)

theorem advanced_separated : RowImage.Separated (advance step before batch).rows :=
  step.next.compiled.free_separated (nextSeed step before batch)

/-- Each append makes its assignments over the full intermediate
result of the preceding history. The terminal model is indexed
by those successive concrete results. -/
inductive History {original : StageType} (initial : Model original) :
    (last : StageType) → Model last → Type (m+1) where
  | nil : History initial original initial
  | snoc {middle : StageType} {before : Model middle} (prior : History initial middle before)
      (step : AdaptiveSequential.Step middle) (batch : Batch step.next.compiled before.carrier)
      (fresh : SignatureAppendedComputationSemantics.FreshOnly step batch) :
      History initial step.next (advance step before batch)

namespace History

variable {original : StageType} {initial : Model original}

def raw : ∀ {last : StageType} {terminal : Model last}, History initial last terminal → AdaptiveSequential.Chain original last
  | _, _, .nil => .nil
  | _, _, .snoc prior step _ _ => .snoc (raw prior) step

noncomputable def unit : ∀ {last : StageType} {terminal : Model last},
    History initial last terminal → DiagramMap initial.carrier terminal.carrier
  | _, _, .nil => RowImage.identity initial.carrier
  | _, _, .snoc (before := before) prior step batch _ => composeMap (unit prior) (advanceUnit step before batch)

/-- The cumulative seed map preserves the actual original rows in the
terminal model's reduct, even though intermediate carriers change. -/
noncomputable def unitRows : ∀ {last : StageType} {terminal : Model last} (history : History initial last terminal),
    DemandInterpretation.Map initial.rows (history.raw.reduct terminal.rows) history.unit
  | _, _, .nil => ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩
  | _, _, .snoc (before := before) prior step batch _ =>
    composeRows (unitRows prior) (prior.raw.restrictMap (SignatureAppendedComputationSemantics.priorOnFree step before.rows batch))

variable {last : StageType} {terminal : Model last} (history : History initial last terminal)
  {Y : Diagram.{m,m,m} J} (target : last.Rows Y) (map : DiagramMap initial.carrier Y)

/-- A strict interpretation of the actual terminal carrier over the
given original map records the function on the generated rows. -/
structure Factor where
  strict : RowImage.Strict terminal.rows target
  onSeed : composeMap history.unit strict.1 = map

namespace Factor

theorem ext {first next : Factor history target map} (same : first.strict = next.strict) : first = next := by
  rcases first with ⟨first, _⟩
  rcases next with ⟨next, _⟩
  change first = next at same
  cases same
  rfl

end Factor

private theorem unique_at_seed {stage : StageType} {Z : Diagram.{m,m,m} J}
    (seed : stage.Rows Z) (target : stage.Rows Y) (full : stage.Full target) (separated : RowImage.Separated target)
    {first next : RowImage.Strict (stage.compiled.freeRows seed) target}
    (same : composeMap (stage.compiled.unit seed) first.1 = composeMap (stage.compiled.unit seed) next.1) : first = next := by
  let unit : RowImage.Strict seed (stage.compiled.freeRows seed) := ⟨stage.compiled.unit seed, stage.compiled.unitRows seed⟩
  obtain ⟨canonical, _, unique⟩ := stage.compiled.free_strict_initial seed target full separated (unit.thenMap next)
  exact (unique first (RowImage.Strict.ext separated same)).trans (unique next rfl).symm

section LastStep

variable {middle : StageType} {before : Model middle} (prior : History initial middle before)
  (step : AdaptiveSequential.Step middle) (batch : Batch step.next.compiled before.carrier)
  (fresh : SignatureAppendedComputationSemantics.FreshOnly step batch) (destination : step.next.Rows Y)

theorem separated_reduct (separated : RowImage.Separated destination) : RowImage.Separated (step.reduct destination) :=
  (AdaptiveSequential.Chain.snoc .nil step).reduct_separated destination separated

/-- A terminal factor restricts to the actual intermediate free result. -/
noncomputable def restrictFactor (complete : Factor (.snoc prior step batch fresh) destination map) :
    Factor prior (step.reduct destination) map :=
  ⟨⟨composeMap (advanceUnit step before batch) complete.strict.1,
    composeRows (SignatureAppendedComputationSemantics.priorOnFree step before.rows batch)
      (step.restrictMap complete.strict.2)⟩, complete.onSeed⟩

/-- With its exact prior factor fixed, the next computation needs a
target witness for each whole output cube at the assigned intermediate
inputs. -/
def FreshRealized (priorFactor : Factor prior (step.reduct destination) map) : Prop :=
  ∀ site point, ∃ row, batch.Realizes destination priorFactor.strict.1 site point row

theorem restrict_realized (full : step.next.Full destination) (separated : RowImage.Separated destination)
    (complete : Factor (.snoc prior step batch fresh) destination map) :
    FreshRealized map prior step batch destination (restrictFactor map prior step batch fresh destination complete) := by
  let priorFactor := restrictFactor map prior step batch fresh destination complete
  exact ((SignatureAppendedComputationSemantics.factor_iff step before.rows batch destination priorFactor.strict.1 full separated).mp
    ⟨complete.strict, rfl⟩).2

noncomputable def extendFactor (full : step.next.Full destination) (separated : RowImage.Separated destination)
    (priorFactor : Factor prior (step.reduct destination) map)
    (realized : FreshRealized map prior step batch destination priorFactor) :
    Factor (.snoc prior step batch fresh) destination map :=
  let found := (SignatureAppendedComputationSemantics.factor_iff step before.rows batch destination priorFactor.strict.1 full separated).mpr
    ⟨⟨priorFactor.strict.2⟩, realized⟩
  ⟨Classical.choose found, (congrArg (composeMap prior.unit) (Classical.choose_spec found)).trans priorFactor.onSeed⟩

end LastStep

/-- The whole history has at most one strict factor over the original
carrier map into a separated full target. -/
theorem factor_unique (full : last.Full target) (separated : RowImage.Separated target)
    (first next : Factor history target map) : first = next := by
  induction history with
  | nil => exact Factor.ext _ target map (RowImage.Strict.ext separated (first.onSeed.trans next.onSeed.symm))
  | @snoc _ before prior step batch fresh ih =>
    let left := restrictFactor map prior step batch fresh target first
    let right := restrictFactor map prior step batch fresh target next
    have same := ih (step.reduct target) (step.reduct_full target full) (separated_reduct step target separated) left right
    apply Factor.ext
    exact unique_at_seed (nextSeed step before batch) target full separated
      (congrArg (fun factor : Factor prior (step.reduct target) map => factor.strict.1) same)

/-- Solve the factorization stage by stage. Each new cube is tested
using the unique strict map from the actual intermediate free model. -/
noncomputable def solve :
    ∀ {last : StageType} {terminal : Model last} (history : History initial last terminal)
      (destination : last.Rows Y), last.Full destination → RowImage.Separated destination →
      (map : DiagramMap initial.carrier Y) → Option (Factor history destination map)
  | _, _, .nil, destination, _, _, map => by
    classical
    exact if found : Nonempty (DemandInterpretation.Map initial.rows destination map) then
      some ⟨⟨map, Classical.choice found⟩, rfl⟩
    else none
  | _, _, .snoc prior step batch fresh, destination, full, separated, map => by
    classical
    exact (solve prior (step.reduct destination) (step.reduct_full destination full)
      (separated_reduct step destination separated) map).bind fun previous =>
      if available : FreshRealized map prior step batch destination previous then
        some (extendFactor map prior step batch fresh destination full separated previous available)
      else none

theorem solve_replay (full : last.Full target) (separated : RowImage.Separated target)
    (actual : Factor history target map) : solve history target full separated map = some actual := by
  classical
  induction history with
  | nil =>
    have available : Nonempty (DemandInterpretation.Map initial.rows target map) :=
      ⟨actual.onSeed ▸ actual.strict.2⟩
    rw (config := { transparency := .default }) [solve.eq_def]
    dsimp only
    rw [dite_eq_left available]
    exact congrArg some (factor_unique _ target map full separated _ actual)
  | snoc prior step batch fresh ih =>
    let previous := restrictFactor map prior step batch fresh target actual
    have realized := restrict_realized map prior step batch fresh target full separated actual
    rw (config := { transparency := .default }) [solve.eq_def]
    dsimp only
    rw [ih (step.reduct target) (step.reduct_full target full)
      (separated_reduct step target separated) previous, Option.bind_some, dite_eq_left realized]
    exact congrArg some (factor_unique _ target map full separated _ actual)

theorem solve_iff (full : last.Full target) (separated : RowImage.Separated target) :
    (solve history target full separated map).isSome ↔ Nonempty (Factor history target map) :=
  ⟨fun found => ⟨(solve history target full separated map).get found⟩,
    fun ⟨chosen⟩ => Option.isSome_of_eq_some (solve_replay history target map full separated chosen)⟩

section StepCriterion

variable {middle : StageType} {before : Model middle} (prior : History initial middle before)
  (step : AdaptiveSequential.Step middle) (batch : Batch step.next.compiled before.carrier)
  (fresh : SignatureAppendedComputationSemantics.FreshOnly step batch)
  (destination : step.next.Rows Y) (full : step.next.Full destination) (separated : RowImage.Separated destination)

/-- After the prior solver returns its actual factor, the only tests
remaining are realization of the new assignments under that factor. -/
theorem solve_next_iff :
    (solve (.snoc prior step batch fresh) destination full separated map).isSome ↔
      ∃ priorFactor : Factor prior (step.reduct destination) map,
        solve prior (step.reduct destination) (step.reduct_full destination full)
          (separated_reduct step destination separated) map = some priorFactor ∧
        FreshRealized map prior step batch destination priorFactor := by
  constructor
  · intro found
    let chosen := (solve (.snoc prior step batch fresh) destination full separated map).get found
    let previous := restrictFactor map prior step batch fresh destination chosen
    exact ⟨previous, solve_replay prior (step.reduct destination) map (step.reduct_full destination full)
      (separated_reduct step destination separated) previous,
      restrict_realized map prior step batch fresh destination full separated chosen⟩
  · rintro ⟨previous, _, realized⟩
    exact (solve_iff _ destination map full separated).mpr
      ⟨extendFactor map prior step batch fresh destination full separated previous realized⟩

end StepCriterion

section Concatenation

variable {middle : StageType} {between : Model middle}

def concat (before : History initial middle between) :
    ∀ {last : StageType} {terminal : Model last}, History between last terminal → History initial last terminal
  | _, _, .nil => before
  | _, _, .snoc prior step batch fresh => .snoc (concat before prior) step batch fresh

theorem raw_concat (before : History initial middle between) (after : History between last terminal) :
    (before.concat after).raw = before.raw.concat after.raw := by
  induction after with
  | nil => rfl
  | snoc prior step batch fresh ih => exact congrArg (fun rest => AdaptiveSequential.Chain.snoc rest step) ih

/-- The actual successive carrier maps compose at the same intermediate
model used by the later history. -/
theorem unit_concat (before : History initial middle between) (after : History between last terminal) :
    (before.concat after).unit = composeMap before.unit after.unit := by
  induction after with
  | nil => rfl
  | snoc prior step batch fresh ih =>
    exact congrArg (fun map => composeMap map (advanceUnit step _ batch)) ih

end Concatenation

end History

section EarlierStages

variable {original : StageType} {initial : Model original}

/-- A position in a dynamic history identifies a real earlier model,
including its carrier and every chosen row. -/
inductive Earlier : ∀ {last : StageType} {terminal : Model last},
    History initial last terminal → (chosen : StageType) → Model chosen → Type (m+1) where
  | here {last : StageType} {terminal : Model last} (history : History initial last terminal) :
      Earlier history last terminal
  | retained {middle : StageType} {before : Model middle} {prior : History initial middle before}
      {step : AdaptiveSequential.Step middle} {batch : Batch step.next.compiled before.carrier}
      {fresh : SignatureAppendedComputationSemantics.FreshOnly step batch}
      {chosen : StageType} {model : Model chosen} (position : Earlier prior chosen model) :
      Earlier (.snoc prior step batch fresh) chosen model

namespace Earlier

def beforeConcat {middle : StageType} {between : Model middle} (before : History initial middle between) :
    ∀ {last : StageType} {terminal : Model last} (after : History between last terminal),
      Earlier (before.concat after) middle between
  | _, _, .nil => .here before
  | _, _, .snoc prior _ _ _ => .retained (beforeConcat before prior)

def suffix : ∀ {last chosen : StageType} {terminal : Model last} {model : Model chosen}
    {history : History initial last terminal}, Earlier history chosen model → History model last terminal
  | _, _, _, _, _, .here _ => .nil
  | _, _, _, _, _, .retained (step := step) (batch := batch) (fresh := fresh) position =>
    .snoc (suffix position) step batch fresh

theorem beforeConcat_suffix {middle last : StageType} {between : Model middle} {terminal : Model last}
    (before : History initial middle between) (after : History between last terminal) :
    (beforeConcat before after).suffix = after := by
  induction after with
  | nil => rfl
  | snoc _ step batch fresh ih => exact congrArg (fun rest => History.snoc rest step batch fresh) ih

variable {last chosen : StageType} {terminal : Model last} {model : Model chosen}
  {history : History initial last terminal} (position : Earlier history chosen model)

/-- A term evaluated on an earlier generated row keeps that evaluation
after transport along the actual suffix units into the terminal reduct. -/
theorem earlier_evaluation {scope : DemandScope.{m,m,m} J} {i d}
    (env : scope.Env model.carrier) (code : Signature.Code chosen.signature scope i d)
    (value : (model.carrier.carrier i).At d)
    (read : DemandTerm.Eval model.rows env (code.lower C) value) :
    DemandTerm.Eval (position.suffix.raw.reduct terminal.rows) (env.map position.suffix.unit)
      (code.lower C) ((position.suffix.unit.component i).apply value) :=
  read.map position.suffix.unitRows

end Earlier

end EarlierStages

end NatCubical.Glue.Sections.SignatureDynamicComputationSemantics
