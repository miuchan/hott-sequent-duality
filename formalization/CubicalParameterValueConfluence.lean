import CubicalParameterValueEvaluation
import CubicalParameterOperandTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin ReductionPath)

def valueOnlyRule (registry : Conversions) : RootRule := ⟨@ValueEvaluationRoot registry⟩

theorem valueOnly_preserves (registry : Conversions) : CheckPreserving (valueOnlyRule registry) registry := by
  intro _ _ _ _ _ move _ readable
  exact move.preserve readable

theorem valueOnly_decreases (registry : Conversions) : RootDecreasing (valueOnlyRule registry) :=
  fun move => move.decreases

private theorem value_at_size {registry : Conversions} :
    ∀ size, ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {source : ParameterRaw scope} {reading : Typed scope}, source.reductionSize = size →
      ParameterElaborates registry source reading →
        ∃ value, ContextSteps (valueOnlyRule registry) source value ∧ value.IsValue ∧
          (source.computes = true → value = suppliedReading reading.inferredMember) := by
  classical
  intro size
  induction size using Nat.strongRecOn with
  | ind size earlier =>
    intro context count scope source reading sized accepted
    cases head : source.computes with
    | false =>
      exact ⟨source, .refl _, (isValue_iff_computes_false source).mpr head, fun impossible => by
        cases impossible⟩
    | true =>
      have choices : ∀ index : Fin source.layer.1.arity,
          ∃ value, ContextSteps (valueOnlyRule registry) (source.layer.2 index) value ∧ value.IsValue := by
        intro index
        obtain ⟨_, operandRead⟩ := accepted_operand accepted index
        have smaller : (source.layer.2 index).reductionSize < size :=
          sized ▸ operand_reductionSize_lt source index
        obtain ⟨value, path, ready, _⟩ := earlier _ smaller rfl operandRead
        exact ⟨value, path, ready⟩
      let operands : source.layer.1.Operands := fun index => Classical.choose (choices index)
      have operandsReady : ∀ index, (operands index).IsValue :=
        fun index => (Classical.choose_spec (choices index)).2
      let rebuilt := source.layer.1.build operands
      have gather : ContextSteps (valueOnlyRule registry) source rebuilt := by
        have changes := source.layer.1.buildPointwise source.layer.2 operands
          (fun index => (Classical.choose_spec (choices index)).1)
        simpa only [layer_build_back] using changes
      have ready : rebuilt.EvaluationReady := by
        refine ⟨(computes_build _ _).trans head, ?_⟩
        have layerSame : rebuilt.layer = ⟨source.layer.1, operands⟩ :=
          Operator.layer_build source.layer.1 operands
        rw [layerSame]
        exact operandsReady
      obtain ⟨rebuiltRead, acceptedAgain, same⟩ := gather.recheck (valueOnly_preserves registry)
        ((infer_iff _ _ _).mpr accepted)
      let value := suppliedReading (scope := scope) reading.inferredMember
      have evaluated : ContextStep (valueOnlyRule registry) rebuilt (suppliedReading rebuiltRead.inferredMember) :=
        .root (.computed ready (infer_sound acceptedAgain))
      have finishes : ContextStep (valueOnlyRule registry) rebuilt value := by
        change ContextStep (valueOnlyRule registry) rebuilt (suppliedReading reading.inferredMember)
        rw [same]
        exact evaluated
      exact ⟨value, gather.trans (.single finishes), .inl True.intro, fun _ => rfl⟩

/-- Value reachability holds for every accepted term of the entire
parameter grammar. An observation head reaches the literal supplied
form of its original inferred reading. -/
theorem valueOnly_reaches_value {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {source : ParameterRaw scope} {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ∃ value, ContextSteps (valueOnlyRule registry) source value ∧ value.IsValue ∧
      (source.computes = true → value = suppliedReading input.inferredMember) :=
  value_at_size source.reductionSize rfl accepted

theorem valueOnly_computes {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {source : ParameterRaw scope} {input : Typed scope} (accepted : ParameterElaborates registry source input)
    (head : source.computes = true) :
    ContextSteps (valueOnlyRule registry) source (suppliedReading input.inferredMember) := by
  obtain ⟨result, path, _, same⟩ := valueOnly_reaches_value accepted
  exact same head ▸ path

private theorem supplied_path {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {source : ParameterRaw scope} {input : Typed scope} (accepted : ParameterElaborates registry source input)
    (shape : (source.computes || source.isSupplied) = true) :
    EvaluationSteps registry source (suppliedReading input.inferredMember) := by
  rw [Bool.or_eq_true] at shape
  rcases shape with compute | supplied
  · exact ContextSteps.mapRoot (fun move => Or.inr move) (valueOnly_computes accepted compute)
  · obtain ⟨_, _, _, rfl⟩ := (isSupplied_iff source).mp supplied
    cases accepted
    exact .refl _

/-- Every root-touching peak joins at the original supplied reading.
An inherited root result may first perform another computation, in
which case value reachability supplies the rest of that branch. -/
theorem valueEvaluation_root_peaks (registry : Conversions) :
    CheckedRootPeaksJoin registry (valueEvaluationRule registry) := by
  intro _ _ scope source left right input accepted head branch
  have first := valueEvaluation_root_shapes head
  have second : (right.computes || right.isSupplied) = true := by
    rcases branch.root_or_operand with competing | inside
    · exact (valueEvaluation_root_shapes competing).2
    · simp only [operandStep_preserves_computes inside, first.1, Bool.true_or]
  obtain ⟨leftRead, acceptedLeft, keepsLeft⟩ :=
    (ContextStep.root head).preserve (valueEvaluation_preserves registry) accepted
  obtain ⟨rightRead, acceptedRight, keepsRight⟩ :=
    branch.preserve (valueEvaluation_preserves registry) accepted
  have pathLeft := supplied_path acceptedLeft first.2
  have pathRight := supplied_path acceptedRight second
  refine ⟨suppliedReading (scope := scope) input.inferredMember, ?_, ?_⟩
  · rw [keepsLeft]
    exact pathLeft
  · rw [keepsRight]
    exact pathRight

theorem valueEvaluation_confluent (registry : Conversions) :
    CheckedConfluent registry (valueEvaluationRule registry) :=
  (checkedConfluence_iff_root_peaks (valueEvaluation_preserves registry) (valueEvaluation_decreases registry)).mpr
    (valueEvaluation_root_peaks registry)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
