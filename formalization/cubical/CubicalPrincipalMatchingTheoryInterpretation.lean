import CubicalPrincipalMatchingPositiveInduction

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {J : SortCategory.{m,m}} {S T : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S J} {D : DiagramChain.{m,m,m,m} T J}
    {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {Q : SupportBoundRowChain.{m,m,m,m,m,m,m} D}

/-- Interpret each source operation by a typed target term on the source
    argument slots. Its structural sort and result cube are fixed. -/
structure OperationDefinitions (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C)
    (Q : SupportBoundRowChain.{m,m,m,m,m,m,m} D) where
  body : ∀ op, DemandTerm Q (R.scopeOf op) (R.outputSort op) (R.outputCube op)

namespace OperationDefinitions

variable (definitions : OperationDefinitions R Q)
  {X Y : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q X)

structure Row (op : R.Operation) where
  inputs : (R.scopeOf op).Env X
  result : (X.carrier (R.outputSort op)).At (R.outputCube op)
  witnessed : DemandTerm.Eval model inputs (definitions.body op) result

def reduct : DemandInterpretation R X where
  Row := definitions.Row model
  input {_} row slot := row.inputs slot
  output {_} row := row.result

theorem functional (targetFunctional : LedgerIteration.TargetEvaluation.Functional model) :
    LedgerIteration.TargetEvaluation.Functional (definitions.reduct model) := by
  intro op first last same
  have envEq : first.inputs = last.inputs := funext same
  exact LedgerIteration.TargetEvaluation.unique model first.inputs targetFunctional (definitions.body op)
    first.witnessed (envEq.symm ▸ last.witnessed)

def reductMap {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q Y} {map : DiagramMap X Y}
    (preserves : DemandInterpretation.Map model target map) :
    DemandInterpretation.Map (definitions.reduct model) (definitions.reduct target) map where
  row {op} row :=
    ⟨row.inputs.map map, (map.component (R.outputSort op)).apply row.result, row.witnessed.map preserves⟩
  input _ _ := rfl
  output _ := rfl

variable {scope : DemandScope.{m,m,m} J}

/-- Translate application by substituting the translated arguments into its
    defining body. Structural cube and sort operations remain literal. -/
def term : {i : J.Obj} → {d : Nat} → DemandTerm R scope i d → DemandTerm Q scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub child => .restrict sub (term child)
  | _, _, .project arrow child => .project arrow (term child)
  | _, _, .call op arguments => (definitions.body op).substitutePositive (fun slot => term (arguments slot))

def test : DemandTest R scope → DemandTest Q scope
  | .defined t => .defined (definitions.term t)
  | .equal first last => .equal (definitions.term first) (definitions.term last)

theorem eval_translates {env : scope.Env X} {i d} {term : DemandTerm R scope i d}
    {value : (X.carrier i).At d} (evaluation : DemandTerm.Eval (definitions.reduct model) env term value) :
    DemandTerm.Eval model env (definitions.term term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih => exact row.witnessed.substitutePositive ih

theorem test_translates {env : scope.Env X} {test : DemandTest R scope}
    (holds : test.Holds (definitions.reduct model) env) :
    (definitions.test test).Holds model env := by
  cases test with
  | defined term =>
    obtain ⟨value, evaluation⟩ := holds
    exact ⟨value, definitions.eval_translates model evaluation⟩
  | equal first last =>
    obtain ⟨value, firstEval, lastEval⟩ := holds
    exact ⟨value, definitions.eval_translates model firstEval, definitions.eval_translates model lastEval⟩

/-- The local domain condition says that an interpreted operation is
    evaluable exactly on the original retained positive tests. -/
def ExactDomains (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R) : Prop :=
  ∀ op (inputs : (R.scopeOf op).Env X),
    (∀ check, (templates.test op check).Holds (definitions.reduct model) inputs) ↔
      ∃ value, DemandTerm.Eval model inputs (definitions.body op) value

theorem full_of_domains (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (functional : LedgerIteration.TargetEvaluation.Functional model)
    (exactness : definitions.ExactDomains model templates) :
    LedgerIteration.FullTarget (definitions.reduct model) templates where
  functional := definitions.functional model functional
  eligible {op} inputs witnessed := by
    obtain ⟨value, evaluation⟩ := (exactness op inputs).mp witnessed
    exact ⟨⟨inputs, value, evaluation⟩, fun _ => rfl⟩
  reverse {op} row check := (exactness op row.inputs).mpr ⟨row.result, row.witnessed⟩ check

end OperationDefinitions
namespace ConstructorCharts

namespace OperationDefinitions

variable (definitions : OperationDefinitions R Q) {X : Diagram.{m,m,m} J}
  (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q X)

def TranslatedEquations (source : Theory R) : Prop :=
  ∀ {i d} (rule : source.Rule i d) (env : (source.declare rule).scope.Env X),
    (∀ premise, (definitions.test ((source.declare rule).test premise)).Holds model env) →
    (definitions.test (.equal (source.declare rule).left (source.declare rule).right)).Holds model env

/-- Licensing gives source evaluations of both sides. The target equation
    identifies them by deterministic evaluation of the translated terms. -/
theorem reduct_models {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    (source : LicensedTheory templates)
    (deterministic : LedgerIteration.TargetEvaluation.Functional model)
    (exactness : definitions.ExactDomains model templates)
    (laws : TranslatedEquations definitions model source.theory) :
    source.theory.Models (definitions.reduct model) := by
  intro i d rule env premises
  obtain ⟨⟨first, firstEval⟩, ⟨last, lastEval⟩⟩ :=
    source.definedSides (definitions.full_of_domains model templates deterministic exactness) rule env premises
  obtain ⟨_, leftEval, rightEval⟩ := laws rule env (fun test => definitions.test_translates model (premises test))
  have firstEq := LedgerIteration.TargetEvaluation.unique model env deterministic
    (definitions.term (source.theory.declare rule).left) (definitions.eval_translates model firstEval) leftEval
  have lastEq := LedgerIteration.TargetEvaluation.unique model env deterministic
    (definitions.term (source.theory.declare rule).right) (definitions.eval_translates model lastEval) rightEval
  have outputs : first = last := firstEq.trans lastEq.symm
  exact ⟨first, firstEval, outputs.symm ▸ lastEval⟩

end OperationDefinitions

/-- A definition-preserving interpretation of licensed positive theories.
    It checks the local domain behavior and the translated declared equations
    in each full target model. -/
structure DefinitionalInterpretation
    {sourceTemplates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {targetTemplates : ReverseTemplates.{m,m,m,m,m,m,m,m} Q}
    (source : LicensedTheory sourceTemplates) (target : LicensedTheory targetTemplates) where
  definitions : PrincipalMatching.OperationDefinitions R Q
  domains : ∀ {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q X),
    LedgerIteration.FullTarget model targetTemplates → target.theory.Models model →
      definitions.ExactDomains model sourceTemplates
  equations : ∀ {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q X),
    LedgerIteration.FullTarget model targetTemplates → target.theory.Models model →
      OperationDefinitions.TranslatedEquations definitions model source.theory

namespace DefinitionalInterpretation

variable {sourceTemplates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    {targetTemplates : ReverseTemplates.{m,m,m,m,m,m,m,m} Q}
    {source : LicensedTheory sourceTemplates} {target : LicensedTheory targetTemplates}
    (interpretation : DefinitionalInterpretation source target)
    {X : Diagram.{m,m,m} J} (model : DemandInterpretation.{m,m,m,m,m,m,m,m,m} Q X)

theorem reduct_full (full : LedgerIteration.FullTarget model targetTemplates) (laws : target.theory.Models model) :
    LedgerIteration.FullTarget (interpretation.definitions.reduct model) sourceTemplates :=
  interpretation.definitions.full_of_domains model sourceTemplates full.functional (interpretation.domains model full laws)

theorem reduct_laws (full : LedgerIteration.FullTarget model targetTemplates) (laws : target.theory.Models model) :
    source.theory.Models (interpretation.definitions.reduct model) :=
  OperationDefinitions.reduct_models interpretation.definitions model source full.functional
    (interpretation.domains model full laws) (interpretation.equations model full laws)

end DefinitionalInterpretation
end ConstructorCharts
namespace ConstructorCharts.DefinitionalInterpretation

variable {sourceSeed : LedgerIteration.State R} {targetSeed : LedgerIteration.State Q}
    {source : LicensedTheory sourceSeed.live.templates} {target : LicensedTheory targetSeed.live.templates}
    (interpretation : DefinitionalInterpretation source target)

noncomputable abbrev reducedCanonical :=
  interpretation.definitions.reduct (target.theory.canonicalRecords targetSeed)

theorem canonicalFull :
    LedgerIteration.FullTarget interpretation.reducedCanonical sourceSeed.live.templates :=
  interpretation.reduct_full (target.theory.canonicalRecords targetSeed)
    (target.theory.canonical_full targetSeed) (target.canonical_models targetSeed)

theorem canonicalLaws : source.theory.Models interpretation.reducedCanonical :=
  interpretation.reduct_laws (target.theory.canonicalRecords targetSeed)
    (target.theory.canonical_full targetSeed) (target.canonical_models targetSeed)

variable (seedLift : LedgerIteration.SoundStage sourceSeed
  (interpretation.definitions.reduct targetSeed.live.records))

/-- The seed comparison is transported to the actual canonical target by
    functoriality of evaluation in defining bodies. -/
noncomputable def canonicalSeedMap : LedgerIteration.SoundStage sourceSeed interpretation.reducedCanonical where
  map := ScheduledTarget.composeMap seedLift.map (target.theory.canonicalSeed targetSeed).map
  rows := ScheduledTarget.composeRows seedLift.rows
    (interpretation.definitions.reductMap targetSeed.live.records (target.theory.canonicalSeed targetSeed).rows)
  sound {_ _ _} recorded := DemandTest.holds_map
    (interpretation.definitions.reductMap targetSeed.live.records (target.theory.canonicalSeed targetSeed).rows)
    (seedLift.sound recorded)

theorem canonicalPolicy :
    ScheduledTarget.SoundPolicy (source.theory.index sourceSeed) sourceSeed source.theory.charts interpretation.reducedCanonical :=
  source.theory.soundPolicy _ sourceSeed interpretation.canonicalLaws interpretation.canonicalFull.functional

noncomputable def canonicalMap :
    DiagramMap (source.theory.canonicalChain sourceSeed).colimit (target.theory.canonicalChain targetSeed).colimit :=
  ScheduledTarget.targetFactor (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) interpretation.reducedCanonical (source.theory.least sourceSeed)
    interpretation.canonicalFull (interpretation.canonicalSeedMap seedLift) interpretation.canonicalPolicy

noncomputable def canonicalRows : DemandInterpretation.Map (source.theory.canonicalRecords sourceSeed)
    interpretation.reducedCanonical (interpretation.canonicalMap seedLift) :=
  ScheduledTarget.targetFactorRows (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) interpretation.reducedCanonical (source.theory.least sourceSeed)
    interpretation.canonicalFull (interpretation.canonicalSeedMap seedLift) interpretation.canonicalPolicy

/-- A mapped source constructor result is the exact evaluated defining body
    in the target, on the images of its actual retained inputs. -/
theorem canonical_computation {op} (row : (source.theory.canonicalRecords sourceSeed).Row op) :
    DemandTerm.Eval (target.theory.canonicalRecords targetSeed)
      (fun slot => ((interpretation.canonicalMap seedLift).component (R.inputSort op slot)).apply
        ((source.theory.canonicalRecords sourceSeed).input row slot))
      (interpretation.definitions.body op)
      (((interpretation.canonicalMap seedLift).component (R.outputSort op)).apply
        ((source.theory.canonicalRecords sourceSeed).output row)) := by
  let delivered := (interpretation.canonicalRows seedLift).row row
  have inputs : delivered.inputs = fun slot => ((interpretation.canonicalMap seedLift).component (R.inputSort op slot)).apply
      ((source.theory.canonicalRecords sourceSeed).input row slot) :=
    funext ((interpretation.canonicalRows seedLift).input row)
  have output : delivered.result = (((interpretation.canonicalMap seedLift).component (R.outputSort op)).apply
      ((source.theory.canonicalRecords sourceSeed).output row)) := (interpretation.canonicalRows seedLift).output row
  exact output ▸ inputs ▸ delivered.witnessed

theorem canonical_seed {i d} (value : (sourceSeed.carrier.carrier i).At d) :
    ((interpretation.canonicalMap seedLift).component i).apply
      (((source.theory.canonicalSeed sourceSeed).map.component i).apply value) =
    ((target.theory.canonicalSeed targetSeed).map.component i).apply ((seedLift.map.component i).apply value) := by
  let stateEq := ScheduledTarget.initial_state (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) (source.theory.least sourceSeed)
  let atLeast := ((ScheduledTarget.castMap stateEq.symm).component i).apply value
  exact (congrArg ((interpretation.canonicalMap seedLift).component i).apply
    (ScheduledTarget.cast_back_value stateEq.symm
      (source.theory.canonicalStageSound sourceSeed (source.theory.start sourceSeed)) value)).trans
    ((ScheduledTarget.targetFactor_on_seed (source.theory.index sourceSeed) sourceSeed source.theory.charts
      (source.theory.start sourceSeed) interpretation.reducedCanonical (source.theory.least sourceSeed)
      interpretation.canonicalFull (interpretation.canonicalSeedMap seedLift) interpretation.canonicalPolicy atLeast).trans
      (ScheduledTarget.castSound_value stateEq.symm
        ((interpretation.canonicalSeedMap seedLift).prepared interpretation.canonicalFull) value))

/-- The comparison is determined by its row action and the original
    seed comparison, not by a choice of ordinal presentations. -/
theorem canonical_unique (map : DiagramMap (source.theory.canonicalChain sourceSeed).colimit
      (target.theory.canonicalChain targetSeed).colimit)
    (rows : DemandInterpretation.Map (source.theory.canonicalRecords sourceSeed) interpretation.reducedCanonical map)
    (onSeed : ∀ i d (value : (sourceSeed.carrier.carrier i).At d),
      (map.component i).apply (((source.theory.canonicalSeed sourceSeed).map.component i).apply value) =
        ((target.theory.canonicalSeed targetSeed).map.component i).apply ((seedLift.map.component i).apply value)) :
    map = interpretation.canonicalMap seedLift := by
  apply ScheduledTarget.unique_at_limit (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) interpretation.reducedCanonical (source.theory.least sourceSeed)
    interpretation.canonicalFull.functional map (interpretation.canonicalMap seedLift)
    rows (interpretation.canonicalRows seedLift)
  intro i d value
  let stateEq := ScheduledTarget.initial_state (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) (source.theory.least sourceSeed)
  let original := ((ScheduledTarget.castMap stateEq).component i).apply value
  have same := ScheduledTarget.castSound_value stateEq
    (source.theory.canonicalStageSound sourceSeed (source.theory.start sourceSeed)) value
  exact (congrArg (map.component i).apply same.symm).trans
    ((onSeed i d original).trans ((interpretation.canonical_seed seedLift original).symm.trans
      (congrArg ((interpretation.canonicalMap seedLift).component i).apply same)))

def identityDiagram (X : Diagram.{m,m,m} J) : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

private def identityRows {X : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X) :
    DemandInterpretation.Map records records (identityDiagram X) where
  row value := value
  input _ _ := rfl
  output _ := rfl

/-- A strict row comparison from the double reduct and an inverse seed
    comparison suffice to identify the round trip on the canonical model. -/
theorem canonical_roundtrip (back : DefinitionalInterpretation target source)
    (backSeed : LedgerIteration.SoundStage targetSeed (back.definitions.reduct sourceSeed.live.records))
    (recovered : DemandInterpretation.Map
      (interpretation.definitions.reduct back.reducedCanonical) (source.theory.canonicalRecords sourceSeed)
      (identityDiagram (source.theory.canonicalChain sourceSeed).colimit))
    (oldRoundtrip : ∀ i d (value : (sourceSeed.carrier.carrier i).At d),
      (backSeed.map.component i).apply ((seedLift.map.component i).apply value) = value) :
    ScheduledTarget.composeMap (interpretation.canonicalMap seedLift) (back.canonicalMap backSeed) =
      identityDiagram (source.theory.canonicalChain sourceSeed).colimit := by
  let there := interpretation.canonicalMap seedLift
  let returnMap := back.canonicalMap backSeed
  let round := ScheduledTarget.composeMap there returnMap
  have toDouble : DemandInterpretation.Map (source.theory.canonicalRecords sourceSeed)
      (interpretation.definitions.reduct back.reducedCanonical) round :=
    ScheduledTarget.composeRows (interpretation.canonicalRows seedLift)
      (interpretation.definitions.reductMap (target.theory.canonicalRecords targetSeed) (back.canonicalRows backSeed))
  let identity := identityDiagram (source.theory.canonicalChain sourceSeed).colimit
  have withIdentity : ScheduledTarget.composeMap round identity = round :=
    DiagramMap.ext_components fun _ _ _ => rfl
  have preserves : DemandInterpretation.Map (source.theory.canonicalRecords sourceSeed)
      (source.theory.canonicalRecords sourceSeed) round :=
    withIdentity ▸ ScheduledTarget.composeRows toDouble recovered
  apply ScheduledTarget.unique_at_limit (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) (source.theory.canonicalRecords sourceSeed) (source.theory.least sourceSeed)
    (source.theory.canonical_full sourceSeed).functional round _
    preserves (identityRows (source.theory.canonicalRecords sourceSeed))
  intro i d value
  let stateEq := ScheduledTarget.initial_state (source.theory.index sourceSeed) sourceSeed source.theory.charts
    (source.theory.start sourceSeed) (source.theory.least sourceSeed)
  let original := ((ScheduledTarget.castMap stateEq).component i).apply value
  have represented := ScheduledTarget.castSound_value stateEq
    (source.theory.canonicalStageSound sourceSeed (source.theory.start sourceSeed)) value
  have computation :
      (round.component i).apply (((source.theory.canonicalSeed sourceSeed).map.component i).apply original) =
        ((source.theory.canonicalSeed sourceSeed).map.component i).apply original :=
    (congrArg (returnMap.component i).apply (interpretation.canonical_seed seedLift original)).trans
      ((back.canonical_seed backSeed ((seedLift.map.component i).apply original)).trans
        (congrArg ((source.theory.canonicalSeed sourceSeed).map.component i).apply (oldRoundtrip i d original)))
  exact (congrArg (round.component i).apply represented.symm).trans (computation.trans represented)

theorem canonical_reversible (back : DefinitionalInterpretation target source)
    (backSeed : LedgerIteration.SoundStage targetSeed (back.definitions.reduct sourceSeed.live.records))
    (sourceRows : DemandInterpretation.Map
      (interpretation.definitions.reduct back.reducedCanonical) (source.theory.canonicalRecords sourceSeed)
      (identityDiagram (source.theory.canonicalChain sourceSeed).colimit))
    (targetRows : DemandInterpretation.Map
      (back.definitions.reduct interpretation.reducedCanonical) (target.theory.canonicalRecords targetSeed)
      (identityDiagram (target.theory.canonicalChain targetSeed).colimit))
    (sourceSeedInverse : ∀ i d (value : (sourceSeed.carrier.carrier i).At d),
      (backSeed.map.component i).apply ((seedLift.map.component i).apply value) = value)
    (targetSeedInverse : ∀ i d (value : (targetSeed.carrier.carrier i).At d),
      (seedLift.map.component i).apply ((backSeed.map.component i).apply value) = value) :
    ScheduledTarget.composeMap (interpretation.canonicalMap seedLift) (back.canonicalMap backSeed) =
        identityDiagram (source.theory.canonicalChain sourceSeed).colimit ∧
      ScheduledTarget.composeMap (back.canonicalMap backSeed) (interpretation.canonicalMap seedLift) =
        identityDiagram (target.theory.canonicalChain targetSeed).colimit :=
  ⟨interpretation.canonical_roundtrip seedLift back backSeed sourceRows sourceSeedInverse,
   back.canonical_roundtrip backSeed interpretation seedLift targetRows targetSeedInverse⟩

end ConstructorCharts.DefinitionalInterpretation
end NatCubical.Glue.Sections.PrincipalMatching
