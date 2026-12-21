import CubicalPrincipalMatchingSaturation

namespace NatCubical.Glue.Sections.PrincipalMatching.LedgerIteration

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
    {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}

namespace TargetEvaluation

variable {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

def Functional : Prop :=
  ∀ {op} (left right : target.Row op),
    (∀ slot, target.input left slot = target.input right slot) →
    target.output left = target.output right

variable {Γ : DemandScope.{m,m,m} J} (env : Γ.Env Y)

/-- Expose the witnesses required by the outer constructor of a typed evaluation. -/
def Inspect : {i : J.Obj} → {d : Nat} → DemandTerm R Γ i d → (Y.carrier i).At d → Prop
  | _, _, .var name, value => env name = value
  | _, _, .restrict sub term, value =>
    ∃ child, DemandTerm.Eval target env term child ∧ (Y.carrier _).restrict child sub = value
  | _, _, .project arrow term, value =>
    ∃ child, DemandTerm.Eval target env term child ∧ (Y.arrow arrow).apply child = value
  | _, _, .call op arguments, value =>
    ∃ row : target.Row op,
      (∀ slot, DemandTerm.Eval target env (arguments slot) (target.input row slot)) ∧
        target.output row = value

theorem inspect {i d} {term : DemandTerm R Γ i d} {value : (Y.carrier i).At d}
    (evaluation : DemandTerm.Eval target env term value) : Inspect target env term value := by
  cases evaluation with
  | var _ => rfl
  | restrict _ child => exact ⟨_, child, rfl⟩
  | project _ child => exact ⟨_, child, rfl⟩
  | call _ row inputs => exact ⟨row, inputs, rfl⟩

theorem unique (functional : Functional target) {i d} (term : DemandTerm R Γ i d)
    {first last : (Y.carrier i).At d}
    (fromFirst : DemandTerm.Eval target env term first) (fromLast : DemandTerm.Eval target env term last) :
    first = last := by
  induction term with
  | var name => exact (inspect target env fromFirst).symm.trans (inspect target env fromLast)
  | restrict sub term ih =>
    obtain ⟨firstChild, firstEval, firstEq⟩ := inspect target env fromFirst
    obtain ⟨lastChild, lastEval, lastEq⟩ := inspect target env fromLast
    exact firstEq.symm.trans ((congrArg (fun value => (Y.carrier _).restrict value sub)
      (ih firstEval lastEval)).trans lastEq)
  | project arrow term ih =>
    obtain ⟨firstChild, firstEval, firstEq⟩ := inspect target env fromFirst
    obtain ⟨lastChild, lastEval, lastEq⟩ := inspect target env fromLast
    exact firstEq.symm.trans ((congrArg (Y.arrow arrow).apply (ih firstEval lastEval)).trans lastEq)
  | call op arguments ih =>
    obtain ⟨firstRow, firstEval, firstEq⟩ := inspect target env fromFirst
    obtain ⟨lastRow, lastEval, lastEq⟩ := inspect target env fromLast
    exact firstEq.symm.trans ((functional firstRow lastRow (fun slot => ih slot (firstEval slot) (lastEval slot))).trans lastEq)

end TargetEvaluation

/-- A full target supplies rows on exactly the inputs selected by its positive tests. -/
structure FullTarget {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) where
  functional : TargetEvaluation.Functional target
  eligible : ∀ {op} (input : (R.scopeOf op).Env Y),
    (∀ check, (templates.test op check).Holds target input) →
    ∃ row : target.Row op, ∀ slot, target.input row slot = input slot
  reverse : ∀ {op} (row : target.Row op) check,
    (templates.test op check).Holds target (fun slot => target.input row slot)

/-- A stage interpretation transports the assigned rows and validates the whole stored ledger. -/
structure SoundStage (stage : State R) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y) where
  map : DiagramMap stage.carrier Y
  rows : DemandInterpretation.Map stage.live.records target map
  sound : ∀ {Γ : DemandScope.{m,m,m} J} {env : Γ.Env stage.carrier} {test : DemandTest R Γ},
    stage.live.prior.records env test → test.Holds target (env.map map)

namespace SoundStage

variable {stage : State R} {Y : Diagram.{m,m,m} J}
  {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  (maps : SoundStage stage target)

abbrev Request (stage : State R) := StageAttachment.Request stage.live.oldRows stage.live.ready

structure RootWitness (request : Request stage) where
  row : target.Row request.operation
  input : ∀ slot, target.input row slot =
    (maps.map.component (R.inputSort request.operation slot)).apply (request.arguments slot)

theorem root_witness (full : FullTarget target stage.live.templates) (request : Request stage) :
    Nonempty (maps.RootWitness request) := by
  rcases request with ⟨op, inputs, ready⟩
  change
    (∀ check, (stage.live.templates.test op check).Holds stage.live.records inputs) ∨
    ∃ (Γ : DemandScope.{m,m,m} J) (env : Γ.Env stage.carrier)
      (terms : ∀ slot : R.Slot op, DemandTerm R Γ (R.inputSort op slot) (R.inputCube op slot)),
      stage.live.prior.records env (.defined (.call op terms)) ∧
        ∀ slot, DemandTerm.Eval stage.live.records env (terms slot) (inputs slot) at ready
  rcases ready with witnessed | ⟨Γ, env, terms, demanded, inputEval⟩
  · obtain ⟨row, input⟩ := full.eligible (op := op)
      (DemandScope.Env.map (scope := R.scopeOf op) maps.map inputs)
      (fun check => DemandTest.holds_map maps.rows (witnessed check))
    exact ⟨⟨row, input⟩⟩
  · obtain ⟨value, evaluated⟩ := maps.sound demanded
    obtain ⟨row, evaluatedInputs, _⟩ := TargetEvaluation.inspect target (env.map maps.map) evaluated
    exact ⟨⟨row, fun slot => TargetEvaluation.unique target (env.map maps.map) full.functional (terms slot)
      (evaluatedInputs slot) ((inputEval slot).map maps.rows)⟩⟩

noncomputable def assignedRoots (full : FullTarget target stage.live.templates) :
    ∀ request : Request stage, maps.RootWitness request :=
  fun request => Classical.choice (maps.root_witness full request)

def rootValues (roots : ∀ request : Request stage, maps.RootWitness request) :
    StageAttachment.TargetRoots stage.live.oldRows stage.live.ready Y :=
  fun request => target.output (roots request).row

theorem root_values_unique (full : FullTarget target stage.live.templates)
    (first last : ∀ request : Request stage, maps.RootWitness request) :
    maps.rootValues first = maps.rootValues last := by
  funext request
  exact full.functional (first request).row (last request).row
    (fun slot => ((first request).input slot).trans ((last request).input slot).symm)

/-- Chart equations must hold for the actual target interpretations of the admitted
    requests. Quantifying over valid row witnesses avoids a choice in the policy. -/
def SoundCharts (charts : Equations (StageAttachment.diagram stage.live.oldRows stage.live.ready)) : Prop :=
  ∀ roots : ∀ request : Request stage, maps.RootWitness request,
    ∀ {i d left right}, charts i d left right →
      (Congruence.kernel (StageAttachment.extendTo stage.live.oldRows stage.live.ready
        maps.map (maps.rootValues roots))).relation i d left right

def rawRow (roots : ∀ request : Request stage, maps.RootWitness request)
    {op} (row : (StageAttachment.rows stage.live.oldRows stage.live.ready).Row op) : target.Row op :=
  match row with
  | .inl previous => maps.rows.row previous
  | .inr fresh => (roots ⟨op, fresh.val, fresh.property⟩).row

theorem raw_input (roots : ∀ request : Request stage, maps.RootWitness request) {op}
    (row : (StageAttachment.rows stage.live.oldRows stage.live.ready).Row op) (slot : R.Slot op) :
    target.input (maps.rawRow roots row) slot =
      ((StageAttachment.extendTo stage.live.oldRows stage.live.ready maps.map (maps.rootValues roots)).component
          (R.inputSort op slot)).apply ((StageAttachment.rows stage.live.oldRows stage.live.ready).input row slot) := by
  rcases row with previous | ⟨inputs, admitted⟩
  · exact maps.rows.input previous slot
  · exact (roots ⟨op, inputs, admitted⟩).input slot

theorem raw_output (roots : ∀ request : Request stage, maps.RootWitness request) {op}
    (row : (StageAttachment.rows stage.live.oldRows stage.live.ready).Row op) :
    target.output (maps.rawRow roots row) =
      ((StageAttachment.extendTo stage.live.oldRows stage.live.ready maps.map (maps.rootValues roots)).component
          (R.outputSort op)).apply ((StageAttachment.rows stage.live.oldRows stage.live.ready).output row) := by
  rcases row with previous | ⟨inputs, admitted⟩
  · exact maps.rows.output previous
  · exact (StageAttachment.extend_root stage.live.oldRows stage.live.ready maps.map (maps.rootValues roots)
      op inputs admitted).symm

theorem raw_functional (full : FullTarget target stage.live.templates)
    (roots : ∀ request : Request stage, maps.RootWitness request) :
    (StageAttachment.rows stage.live.oldRows stage.live.ready).Functional
      (Congruence.kernel (StageAttachment.extendTo stage.live.oldRows stage.live.ready
        maps.map (maps.rootValues roots))).relation := by
  intro op left right same
  have inputsAgree : ∀ slot, target.input (maps.rawRow roots left) slot =
      target.input (maps.rawRow roots right) slot :=
    fun slot => (maps.raw_input roots left slot).trans ((same slot).trans (maps.raw_input roots right slot).symm)
  exact (maps.raw_output roots left).symm.trans
    ((full.functional (maps.rawRow roots left) (maps.rawRow roots right) inputsAgree).trans
      (maps.raw_output roots right))

theorem equations_sound (full : FullTarget target stage.live.templates)
    (charts : Equations (StageAttachment.diagram stage.live.oldRows stage.live.ready))
    (chartSound : maps.SoundCharts charts)
    (roots : ∀ request : Request stage, maps.RootWitness request)
    {i d left right} (seed : stage.live.seeds charts i d left right) :
    (Congruence.kernel (StageAttachment.extendTo stage.live.oldRows stage.live.ready
      maps.map (maps.rootValues roots))).relation i d left right := by
  rcases seed with chart | ⟨Γ, env, leftTerm, rightTerm, first, last, recorded, fromFirst, fromLast, firstEq, lastEq⟩
  · exact chartSound roots chart
  · subst left
    subst right
    obtain ⟨value, leftEval, rightEval⟩ := maps.sound recorded
    exact (TargetEvaluation.unique target (env.map maps.map) full.functional leftTerm
      (fromFirst.map maps.rows) leftEval).trans
      (TargetEvaluation.unique target (env.map maps.map) full.functional rightTerm
        (fromLast.map maps.rows) rightEval).symm

/-- One concrete successor of the sequence under a specified chart policy. -/
noncomputable def successor (full : FullTarget target stage.live.templates) (select : Charts (R := R))
    (chartSound : maps.SoundCharts (select stage)) : SoundStage (nextState select stage) target := by
  let charts := select stage
  let roots := maps.assignedRoots full
  let descended := StageAttachment.descendTo stage.live.oldRows stage.live.ready (stage.live.seeds charts)
    maps.map (maps.rootValues roots) (maps.equations_sound full charts chartSound roots)
    (maps.raw_functional full roots)
  have receives : DemandInterpretation.Map (stage.live.afterInterpretation charts) target descended :=
    { row := maps.rawRow roots
      input := fun row slot => maps.raw_input roots row slot
      output := fun row => maps.raw_output roots row }
  refine ⟨descended, receives, ?_⟩
  intro Γ env test recorded
  apply DemandBook.successor_sound_over stage.live.prior (stage.live.transition charts) stage.live.templates
    (stage.live.afterInterpretation charts) descended target receives _ full.reverse recorded
  intro scope original oldTest oldRecorded
  have agrees : (original.map (stage.live.transition charts)).map descended = original.map maps.map := by
    funext slot
    exact StageAttachment.descend_old stage.live.oldRows stage.live.ready (stage.live.seeds charts)
      maps.map (maps.rootValues roots) (maps.equations_sound full charts chartSound roots)
      (maps.raw_functional full roots) (original slot)
  exact agrees.symm ▸ maps.sound oldRecorded

theorem successor_agrees (full : FullTarget target stage.live.templates) (select : Charts (R := R))
    (chartSound : maps.SoundCharts (select stage)) {i d} (value : (stage.carrier.carrier i).At d) :
    ((maps.successor full select chartSound).map.component i).apply
        (((stage.live.transition (select stage)).component i).apply value) =
      (maps.map.component i).apply value := rfl

/-- Preparing a seed adds only domain tests that hold on the represented target rows. -/
def prepared (full : FullTarget target stage.live.templates) : SoundStage (prepare stage) target where
  map := maps.map
  rows := maps.rows
  sound recorded := by
    refine DemandBook.close_sound_over (stage.live.prior.join
      (DemandBook.reverse stage.live.templates stage.live.records)) maps.map target ?_ recorded
    intro Γ env test given
    rcases given with old | backward
    · exact maps.sound old
    · cases backward with
      | @onRow op row check =>
        have agrees : (DemandScope.Env.map (scope := R.scopeOf op) maps.map
          (fun slot => stage.live.records.input row slot)) = (fun slot => target.input (maps.rows.row row) slot) :=
          funext fun slot => (maps.rows.input row slot).symm
        exact agrees.symm ▸ full.reverse (maps.rows.row row) check

end SoundStage

variable (select : Charts (R := R)) (seed : State R)
variable {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

/-- At each concrete stage, the chart templates must be sound for the
    receiving target and the actual values of its certified requests. -/
def ChartPolicySound : Prop :=
  ∀ n (maps : SoundStage (atStage select (prepare seed) n) target),
    maps.SoundCharts (select (atStage select (prepare seed) n))

variable (full : FullTarget target seed.live.templates)
  (old : SoundStage seed target) (chartsSound : ChartPolicySound select seed target)

include full in
theorem fullAt (n : Nat) : FullTarget target (atStage select (prepare seed) n).live.templates :=
  (templates_constant select (prepare seed) n).symm ▸ full

noncomputable def mapsAt : (n : Nat) → SoundStage (atStage select (prepare seed) n) target
  | 0 => old.prepared full
  | n + 1 =>
    let prior := mapsAt n
    prior.successor (fullAt select seed target full n) select (chartsSound n prior)

theorem mapsAt_next {n i d} (value : (((sequence select (prepare seed)).stage n).carrier i).At d) :
    (((mapsAt select seed target full old chartsSound (n + 1)).map.component i).apply
      ((((sequence select (prepare seed)).next n).component i).apply value)) =
      ((mapsAt select seed target full old chartsSound n).map.component i).apply value :=
  (mapsAt select seed target full old chartsSound n).successor_agrees
    (fullAt select seed target full n) select (chartsSound n _) value

theorem mapsAt_advance {a b : Nat} (step : a ≤ b) {i d}
    (value : (((sequence select (prepare seed)).stage a).carrier i).At d) :
    ((mapsAt select seed target full old chartsSound b).map.component i).apply
        ((((sequence select (prepare seed)).advance a b step).component i).apply value) =
      ((mapsAt select seed target full old chartsSound a).map.component i).apply value := by
  induction step with
  | refl =>
    exact congrArg ((mapsAt select seed target full old chartsSound a).map.component i).apply
      ((sequence select (prepare seed)).advance_refl value)
  | @step n prior ih =>
    calc
      _ = ((mapsAt select seed target full old chartsSound (n + 1)).map.component i).apply
            ((((sequence select (prepare seed)).next n).component i).apply
              ((((sequence select (prepare seed)).advance a n prior).component i).apply value)) :=
        congrArg ((mapsAt select seed target full old chartsSound (n + 1)).map.component i).apply
          ((sequence select (prepare seed)).advance_step prior value)
      _ = ((mapsAt select seed target full old chartsSound n).map.component i).apply
            ((((sequence select (prepare seed)).advance a n prior).component i).apply value) :=
        mapsAt_next select seed target full old chartsSound _
      _ = _ := ih

/-- The assembled row profile retains precisely the target's original slots. -/
def assembledTarget : DemandInterpretation (preparedRows select seed) Y where
  Row := target.Row
  input := target.input
  output := target.output

noncomputable def targetCocone : RowCocone (preparedRows select seed) (assembledTarget select seed target) where
  cone :=
    { maps := fun a => (mapsAt select seed target full old chartsSound a).map
      compatible := fun step value => mapsAt_advance select seed target full old chartsSound step value }
  onRows a :=
    { row := (mapsAt select seed target full old chartsSound a).rows.row
      input := (mapsAt select seed target full old chartsSound a).rows.input
      output := (mapsAt select seed target full old chartsSound a).rows.output }

noncomputable def targetFactor : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y :=
  (targetCocone select seed target full old chartsSound).cone.factor

noncomputable def targetFactorRows :
    DemandInterpretation.Map (DemandInterpretation.limit (preparedRows select seed))
      (assembledTarget select seed target) (targetFactor select seed target full old chartsSound) :=
  (targetCocone select seed target full old chartsSound).factorRows

theorem targetFactor_base {i d} (value : (seed.carrier.carrier i).At d) :
    ((targetFactor select seed target full old chartsSound).component i).apply
      ((((sequence select (prepare seed)).chain.inclusion (0 : Nat)).component i).apply value) =
    (old.map.component i).apply value :=
  (targetCocone select seed target full old chartsSound).cone.factor_include (a := (0 : Nat))
    (i := i) (d := d) value

def factorOnStage (f : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y) (n : Nat) :
    DiagramMap ((sequence select (prepare seed)).stage n) Y where
  component i := ((((sequence select (prepare seed)).chain.inclusion n).component i).thenMap (f.component i))
  commutes arrow value :=
    (f.commutes arrow ((((sequence select (prepare seed)).chain.inclusion n).component _).apply value)).trans
      (congrArg (f.component _).apply (((sequence select (prepare seed)).chain.inclusion n).commutes arrow value))

theorem inclusion_next (n : Nat) {i d} (value : (((sequence select (prepare seed)).stage n).carrier i).At d) :
    ((((sequence select (prepare seed)).chain.inclusion (n + 1 : Nat)).component i).apply
      ((((sequence select (prepare seed)).next n).component i).apply value)) =
    (((sequence select (prepare seed)).chain.inclusion n).component i).apply value :=
  (congrArg (((sequence select (prepare seed)).chain.inclusion (n + 1 : Nat)).component i).apply
    (advance_to_next select (prepare seed) n value)).symm.trans
      (((sequence select (prepare seed)).chain.include_move (show DirectedStages.natural.reaches n (n + 1 : Nat)
          from Nat.le_succ n) value))

/-- Agreement on the seed suffices: each new root is an actual operation
    output, so row preservation forces its image in a functional target. -/
theorem targetFactor_unique_from_base
    (f : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y)
    (preserves : DemandInterpretation.Map (DemandInterpretation.limit (preparedRows select seed))
      (assembledTarget select seed target) f)
    (agreesOnBase : ∀ i d (value : (seed.carrier.carrier i).At d),
      ((factorOnStage select seed f 0).component i).apply value = (old.map.component i).apply value) :
    f = targetFactor select seed target full old chartsSound := by
  have compared : ∀ n i d (value : (((sequence select (prepare seed)).stage n).carrier i).At d),
      ((factorOnStage select seed f n).component i).apply value =
        ((mapsAt select seed target full old chartsSound n).map.component i).apply value := by
    intro n
    induction n with
    | zero => exact agreesOnBase
    | succ n ih =>
      let state := atStage select (prepare seed) n
      let prior := mapsAt select seed target full old chartsSound n
      let fullNow := fullAt select seed target full n
      let charts := select state
      let roots := prior.assignedRoots fullNow
      have equal : factorOnStage select seed f (n + 1) =
          (mapsAt select seed target full old chartsSound (n + 1)).map := by
        change factorOnStage select seed f (n + 1) = (prior.successor fullNow select (chartsSound n prior)).map
        apply StageAttachment.descend_unique state.live.oldRows state.live.ready (state.live.seeds charts)
          prior.map (prior.rootValues roots) (prior.equations_sound fullNow charts (chartsSound n prior) roots)
          (prior.raw_functional fullNow roots)
        · intro i d value
          change (f.component i).apply
            ((((sequence select (prepare seed)).chain.inclusion (n + 1 : Nat)).component i).apply
              ((((sequence select (prepare seed)).next n).component i).apply value)) = _
          exact (congrArg (f.component i).apply (inclusion_next select seed n value)).trans (ih i d value)
        · intro request
          let fresh : (atStage select (prepare seed) (n + 1)).live.records.Row request.operation :=
            Sum.inr ⟨request.arguments, request.admitted⟩
          let tagged : (DemandInterpretation.limit (preparedRows select seed)).Row request.operation :=
            ⟨(n + 1 : Nat), fresh⟩
          have sameInputs : ∀ slot, target.input (preserves.row tagged) slot =
              target.input (roots request).row slot := by
            intro slot
            have received := preserves.input tagged slot
            change target.input (preserves.row tagged) slot =
              (f.component (R.inputSort request.operation slot)).apply
                ((((sequence select (prepare seed)).chain.inclusion (n + 1 : Nat)).component
                  (R.inputSort request.operation slot)).apply
                    ((((sequence select (prepare seed)).next n).component
                      (R.inputSort request.operation slot)).apply (request.arguments slot))) at received
            exact received.trans ((congrArg (f.component (R.inputSort request.operation slot)).apply
              (inclusion_next select seed n (request.arguments slot))).trans
                ((ih _ _ (request.arguments slot)).trans ((roots request).input slot).symm))
          exact (preserves.output tagged).symm.trans
            (full.functional (preserves.row tagged) (roots request).row sameInputs)
      intro i d value
      exact congrArg (fun map => (map.component i).apply value) equal
  exact (targetCocone select seed target full old chartsSound).factor_unique f compared

include full chartsSound in
/-- Relative universal property for a functional target with exact domains
    and a sound interpretation of the seed and chart policy. -/
theorem relative_target_property :
    ∃ f : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y,
      Nonempty (DemandInterpretation.Map (DemandInterpretation.limit (preparedRows select seed))
        (assembledTarget select seed target) f) ∧
      (∀ i d (value : (seed.carrier.carrier i).At d),
        ((factorOnStage select seed f 0).component i).apply value = (old.map.component i).apply value) ∧
      ∀ other : DiagramMap ((sequence select (prepare seed)).chain.colimit) Y,
        DemandInterpretation.Map (DemandInterpretation.limit (preparedRows select seed))
          (assembledTarget select seed target) other →
        (∀ i d (value : (seed.carrier.carrier i).At d),
          ((factorOnStage select seed other 0).component i).apply value = (old.map.component i).apply value) →
        other = f := by
  refine ⟨targetFactor select seed target full old chartsSound,
    ⟨targetFactorRows select seed target full old chartsSound⟩, ?_, ?_⟩
  · intro i d value
    exact targetFactor_base select seed target full old chartsSound value
  · exact targetFactor_unique_from_base select seed target full old chartsSound

end NatCubical.Glue.Sections.PrincipalMatching.LedgerIteration
