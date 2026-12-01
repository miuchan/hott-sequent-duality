import CubicalParameterValueConfluence
import CubicalParameterContextSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionPath)

/-- Evaluate a node when its written operands are values and its
original checker produces an exact reading. -/
private def computeReady {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    Option {target : ParameterRaw scope // (valueOnlyRule registry).moves source target} :=
  if ready : source.isEvaluationReady = true then
    match checked : source.infer registry with
    | none => none
    | some input =>
      some ⟨suppliedReading input.inferredMember,
        .computed ((isEvaluationReady_iff source).mp ready) (infer_sound checked)⟩
  else none

private theorem computeReady_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope}
    (move : (valueOnlyRule registry).moves source target) :
    computeReady registry source = some ⟨target, move⟩ := by
  cases move with
  | computed ready checked =>
    rw [computeReady, dite_eq_left ((isEvaluationReady_iff source).mpr ready)]
    split
    · rename_i missing
      rw [(infer_iff _ _ _).mpr checked] at missing
      contradiction
    · rename_i seen selected
      cases Option.some.inj (selected.symm.trans ((infer_iff _ _ _).mpr checked))
      rfl

/-- The selector for value-only execution uses only the existing
inference and a finite inspection of the written operand shapes. -/
def valueOnlySelector (registry : Conversions) : RootSelector (valueOnlyRule registry) where
  next := computeReady registry
  exhausted _ failed _ move := (Option.some_ne_none _) ((computeReady_complete move).symm.trans failed)

theorem valueOnlySelector_none_iff (registry : Conversions)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope) :
    (valueOnlySelector registry).next source = none ↔
      ∀ target, ¬ (valueOnlyRule registry).moves source target := by
  constructor
  · exact (valueOnlySelector registry).exhausted source
  · intro absent
    cases found : (valueOnlySelector registry).next source with
    | none => rfl
    | some chosen => exact (absent chosen.val chosen.property).elim

def normalizeValueOnly {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    FinishedReduction (valueOnlyRule registry) source :=
  let selector := valueOnlySelector registry
  normalizeWith (valueOnly_decreases registry) selector.locate
    (fun term missing => (selector.locate_none_iff term).mp missing) source

private theorem valueOnly_step_of_evaluation_at_size {registry : Conversions} :
    ∀ size, ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {source target : ParameterRaw scope} {input : Typed scope}, source.reductionSize = size →
      ParameterElaborates registry source input → EvaluationStep registry source target →
      ∃ next, ContextStep (valueOnlyRule registry) source next := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size earlier =>
    intro _ _ _ source target input sized accepted step
    rcases step.root_or_operand with root | ⟨index, inner, move, _⟩
    · have head := (valueEvaluation_root_shapes root).1
      have path := valueOnly_computes accepted head
      cases path with
      | refl => cases head
      | more first _ => exact ⟨_, first⟩
    · obtain ⟨_, operandRead⟩ := accepted_operand accepted index
      have smaller : (source.layer.2 index).reductionSize < size :=
        sized ▸ operand_reductionSize_lt source index
      obtain ⟨next, found⟩ := earlier _ smaller rfl operandRead move
      exact ⟨source.layer.1.build (Operator.replace source.layer.2 index next), (show
        OperandStep (valueOnlyRule registry) source
          (source.layer.1.build (Operator.replace source.layer.2 index next))
        from ⟨index, next, found, rfl⟩).step⟩

/-- If a full step is available at an accepted term, the value-only
locator can also take a step. The two targets need not be the same. -/
theorem valueOnly_step_of_evaluation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} {input : Typed scope}
    (accepted : ParameterElaborates registry source input) (step : EvaluationStep registry source target) :
    ∃ next, ContextStep (valueOnlyRule registry) source next :=
  valueOnly_step_of_evaluation_at_size source.reductionSize rfl accepted step

theorem valueOnly_terminal_iff_evaluation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {input : Typed scope}
    (accepted : ParameterElaborates registry source input) :
    Terminal (valueOnlyRule registry) source ↔ Terminal (valueEvaluationRule registry) source := by
  constructor
  · intro terminal _ step
    obtain ⟨next, move⟩ := valueOnly_step_of_evaluation accepted step
    exact terminal next move
  · intro terminal next move
    exact terminal next (move.mapRoot (fun value => Or.inr value))

/-- Normalize in the smaller executable relation and certify
terminality in the entire compatible evaluation relation. -/
def normalizeValueEvaluation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {input : Typed scope}
    (accepted : source.infer registry = some input) : FinishedReduction (valueEvaluationRule registry) source :=
  let computed := normalizeValueOnly registry source
  have finalTerminal : Terminal (valueEvaluationRule registry) computed.normal := by
    obtain ⟨_, read, _⟩ := computed.path.recheck (valueOnly_preserves registry) accepted
    exact (valueOnly_terminal_iff_evaluation (infer_sound read)).mp computed.terminal
  ⟨computed.normal, computed.path.mapRoot (fun value => Or.inr value), finalTerminal⟩

theorem normalizeValueEvaluation_recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {input : Typed scope}
    (accepted : source.infer registry = some input) :
    ∃ output, (normalizeValueEvaluation accepted).normal.infer registry = some output ∧
      output.inferredMember = input.inferredMember := by
  obtain ⟨output, found, preserved⟩ :=
    (normalizeValueEvaluation accepted).path.recheck (valueEvaluation_preserves registry) accepted
  exact ⟨output, found, preserved.symm⟩

/-- The executable result agrees literally with every reachable
terminal term of the full evaluation relation on this input. -/
theorem normalizeValueEvaluation_unique {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source final : ParameterRaw scope} {input : Typed scope}
    (accepted : source.infer registry = some input) (branch : EvaluationSteps registry source final)
    (terminal : Terminal (valueEvaluationRule registry) final) :
    (normalizeValueEvaluation accepted).normal = final := by
  obtain ⟨_, earlier, later⟩ := valueEvaluation_confluent registry (infer_sound accepted)
    (normalizeValueEvaluation accepted).path branch
  exact (ReductionPath.eq_of_normal (normalizeValueEvaluation accepted).terminal earlier).trans
    (ReductionPath.eq_of_normal terminal later).symm

theorem normalizeValueEvaluation_computes {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {input : Typed scope}
    (accepted : source.infer registry = some input) (head : source.computes = true) :
    (normalizeValueEvaluation accepted).normal = suppliedReading input.inferredMember :=
  normalizeValueEvaluation_unique accepted
    ((valueOnly_computes (infer_sound accepted) head).mapRoot (fun value => Or.inr value))
    (valueEvaluation_supplied_terminal registry input.inferredMember)

structure CheckedValueNormalization {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) where
  input : Typed scope
  accepted : source.infer registry = some input
  run : FinishedReduction (valueEvaluationRule registry) source

/-- An executable entry point for untrusted terms. Failure is exactly
failure of the input checker. The output includes a finite path of
the full evaluation relation and a proof of full terminality. -/
def inferNormalizeValueEvaluation {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    Option (CheckedValueNormalization registry source) :=
  match ready : source.infer registry with
  | none => none
  | some input => some ⟨input, ready, normalizeValueEvaluation ready⟩

theorem inferNormalizeValueEvaluation_failure {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    inferNormalizeValueEvaluation registry source = none ↔ source.infer registry = none := by
  unfold inferNormalizeValueEvaluation
  split <;> simp_all

theorem inferNormalizeValueEvaluation_reading {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    (inferNormalizeValueEvaluation registry source).bind
      (fun result => (result.run.normal.infer registry).map Typed.inferredMember) =
        (source.infer registry).map Typed.inferredMember := by
  unfold inferNormalizeValueEvaluation
  split
  · rename_i empty
    simp [empty]
  · rename_i input accepted
    obtain ⟨output, reread, same⟩ := normalizeValueEvaluation_recheck accepted
    simp [accepted, reread, same]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
