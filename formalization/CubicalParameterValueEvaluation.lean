import CubicalParameterSuppliedEliminators

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin ReductionPath)

namespace Operator

/-- Only eliminations and explicit administrative operations are
evaluated by the new rule. Bare introductions remain written. -/
def computes : {scope : RawScope} → Operator scope → Bool
  | _, .given .. | _, .variable .. | _, .lambda .. | _, .pair ..
  | _, .pathAbstract .. | _, .pathAbstractAt .. | _, .glue .. => false
  | _, _ => true

end Operator

def computes {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) : Bool :=
  term.layer.1.computes

theorem isValue_iff_computes_false {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) : term.IsValue ↔ term.computes = false := by
  cases term <;> simp only [IsValue, IsLeaf, isIntroduction, computes, layer, Operator.computes] <;> decide

theorem computes_build {scope : RawScope} (head : Operator scope) (operands : head.Operands) :
    (head.build operands).computes = head.computes := by
  unfold computes
  rw [Operator.layer_build]

/-- Values are required in every actual operand scope. For Kan this
includes its cap and each whole wall in its own dependent telescope. -/
structure EvaluationReady {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) : Prop where
  head : term.computes = true
  operands : ∀ index, (term.layer.2 index).IsValue

def isEvaluationReady {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) : Bool :=
  term.computes && (List.finRange term.layer.1.arity).all (fun index => !(term.layer.2 index).computes)

theorem isEvaluationReady_iff {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) : term.isEvaluationReady = true ↔ term.EvaluationReady := by
  have negate (observed : Bool) : (!observed) = true ↔ observed = false := by
    cases observed <;> decide
  simp only [isEvaluationReady, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    negate, ← isValue_iff_computes_false]
  exact ⟨fun checked => ⟨checked.1, checked.2⟩, fun checked => ⟨checked.head, checked.operands⟩⟩

inductive ValueEvaluationRoot (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | computed {context : Presheaf.{0}} {scope : Telescope context count}
      {source : ParameterRaw scope} {reading : Typed scope}
      (ready : source.EvaluationReady) (checked : ParameterElaborates registry source reading) :
      ValueEvaluationRoot registry source (suppliedReading reading.inferredMember)

theorem ValueEvaluationRoot.target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} {input : Typed scope}
    (move : ValueEvaluationRoot registry source target) (checked : ParameterElaborates registry source input) :
    target = suppliedReading input.inferredMember := by
  cases move with
  | computed _ found => cases found.unique checked; rfl

theorem ValueEvaluationRoot.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source next : ParameterRaw scope} {input : Typed scope}
    (move : ValueEvaluationRoot registry source next) (checked : ParameterElaborates registry source input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  rw [move.target checked]
  exact ⟨_, .given input.inferredMember.formation input.inferredMember.member, rfl⟩

theorem computes_size {context : Presheaf.{0}} {scope : Telescope context count}
    {source : ParameterRaw scope} (compute : source.computes = true) :
    1 < source.reductionSize := by
  cases source
  case pathApply operand coordinate =>
    have positive := reductionSize_pos operand
    simp only [reductionSize]
    omega
  case compose form cap walls =>
    have positive := reductionSize_pos cap
    simp only [reductionSize]
    omega
  case substitute operand _ _ =>
    have positive := reductionSize_pos operand
    simp only [reductionSize]
    omega
  all_goals simp only [computes, layer, Operator.computes, Bool.false_eq_true] at compute
  all_goals
    rename_i operand
    have positive := reductionSize_pos operand
    simp only [reductionSize]
    omega

theorem ValueEvaluationRoot.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (move : ValueEvaluationRoot registry source target) :
    target.reductionSize < source.reductionSize := by
  cases move with
  | computed ready checked => exact computes_size ready.head

def valueEvaluationRule (registry : Conversions) : RootRule where
  moves first next := (suppliedEliminatorRule registry).moves first next ∨ ValueEvaluationRoot registry first next

abbrev EvaluationStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :=
  ContextStep (valueEvaluationRule registry) (scope := scope)

abbrev EvaluationSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :=
  ContextSteps (valueEvaluationRule registry) (scope := scope)

theorem valueEvaluation_preserves (registry : Conversions) : CheckPreserving (valueEvaluationRule registry) registry := by
  intro _ _ _ _ _ move _ checked
  rcases move with old | current
  · exact suppliedEliminator_preserves registry old checked
  · exact current.preserve checked

theorem valueEvaluation_decreases (registry : Conversions) : RootDecreasing (valueEvaluationRule registry) := by
  intro _ _ _ _ _ move
  rcases move with old | current
  · exact suppliedEliminator_decreases registry old
  · exact current.decreases

theorem valueEvaluation_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) :
    WellFounded (fun next first : ParameterRaw scope => EvaluationStep registry first next) :=
  ContextStep.stronglyNormalizing (valueEvaluation_decreases registry)

theorem SuppliedEliminatorSteps.toValueEvaluation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope}
    (steps : SuppliedEliminatorSteps registry source target) : EvaluationSteps registry source target :=
  ContextSteps.mapRoot (fun x => Or.inl x) steps

theorem valueEvaluation_supplied_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (reading : InferredMember context) :
    Terminal (valueEvaluationRule registry) (suppliedReading (scope := scope) reading) := by
  intro _ step
  unfold suppliedReading at step
  cases step with
  | root alternative =>
    rcases alternative with older | evaluated
    · exact supplied_terminal registry _ _ _ (.root older)
    · cases evaluated with
      | computed ready checked => cases ready.head

theorem computes_of_supplied_eliminator {context : Presheaf.{0}} {scope : Telescope context count}
    {source : ParameterRaw scope} (head : source.hasSuppliedPrincipal = true) : source.computes = true := by
  cases source <;> simp only [hasSuppliedPrincipal, Bool.false_eq_true] at head
  all_goals rfl

/-- Earlier principal steps are all still present. Every principal
step begins with a computation head, and ends with a computation
or a literal supplied member. -/
theorem valueEvaluation_root_shapes {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope}
    (root : (valueEvaluationRule registry).moves source target) :
    source.computes = true ∧ (target.computes || target.isSupplied) = true := by
  rcases root with (((((principal | admin) | introMove) | beta) | supplied) | evaluation)
  · cases principal with
    | ordinary step => cases step <;> exact ⟨rfl, rfl⟩
    | path step =>
      cases step with
      | inferredBeta => exact ⟨rfl, rfl⟩
      | declaredBeta => exact ⟨rfl, rfl⟩
      | endpoint _ _ _ _ _ side _ => cases side <;> exact ⟨rfl, rfl⟩
    | glue step => cases step <;> exact ⟨rfl, rfl⟩
    | russell step => cases step <;> exact ⟨rfl, rfl⟩
    | kan step => cases step <;> exact ⟨rfl, rfl⟩
    | leaf step => cases step <;> exact ⟨rfl, rfl⟩
  · cases admin <;> exact ⟨rfl, rfl⟩
  · cases introMove <;> exact ⟨rfl, rfl⟩
  · cases beta <;> exact ⟨rfl, rfl⟩
  · cases supplied with
    | computed head checked => exact ⟨computes_of_supplied_eliminator head, rfl⟩
  · cases evaluation with
    | computed ready checked => exact ⟨ready.head, rfl⟩

theorem operandStep_preserves_computes {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} {source target : ParameterRaw scope} (step : OperandStep rule source target) :
    target.computes = source.computes := by
  obtain ⟨index, next, _, rfl⟩ := step
  exact computes_build _ _

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
