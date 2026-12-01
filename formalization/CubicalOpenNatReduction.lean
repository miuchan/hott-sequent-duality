import CubicalOpenNatConversion
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.OpenNatElimination

open NatCubical.SimpleFunctions (ReductionPath)

/-- The compatible closure of the two principal Nat cuts and the
reading of a checked affine annotation. The annotation is an atomic
source field, while all three fields of a recursor can themselves step. -/
inductive Step (d : Nat) : {scope : Nat} → Source d scope → Source d scope → Prop
  | annotation (term : RecursiveAnnotatedNat.Term scope d) (checked : term.symbolicCheck = true) :
      Step d (.annotated term checked) (Source.ofAffine Source.var term.affineRead)
  | zeroCut (atZero : Source d scope) (method : Source d (scope+2)) :
      Step d (.eliminate .zero atZero method) atZero
  | successorCut (predecessor atZero : Source d scope) (method : Source d (scope+2)) :
      Step d (.eliminate (.succ predecessor) atZero method) (Source.contractSuccessor predecessor atZero method)
  | succ : Step d first next → Step d (.succ first) (.succ next)
  | eliminateInput (atZero : Source d scope) (method : Source d (scope+2)) :
      Step d first next → Step d (.eliminate first atZero method) (.eliminate next atZero method)
  | eliminateZero (input : Source d scope) (method : Source d (scope+2)) :
      Step d first next → Step d (.eliminate input first method) (.eliminate input next method)
  | eliminateMethod (input atZero : Source d scope) :
      Step d first next → Step d (.eliminate input atZero first) (.eliminate input atZero next)

abbrev Steps {d scope : Nat} :=
  ReductionPath (Step d : Source d scope → Source d scope → Prop)

theorem Step.conversion (step : Step d (scope := scope) first next) : Conversion d first next := by
  induction step with
  | annotation term checked => exact .annotation term checked
  | zeroCut atZero method => exact .zeroCut atZero method
  | successorCut predecessor atZero method => exact .successorCut predecessor atZero method
  | succ _ child => exact .succ child
  | eliminateInput atZero method _ child => exact .eliminate child (.refl atZero) (.refl method)
  | eliminateZero input method _ child => exact .eliminate (.refl input) child (.refl method)
  | eliminateMethod input atZero _ child => exact .eliminate (.refl input) (.refl atZero) child

theorem Step.normalize (step : Step d (scope := scope) first next) : first.normalize = next.normalize :=
  step.conversion.normalize

theorem steps_conversion (path : Steps (d := d) (scope := scope) first next) : Conversion d first next := by
  induction path with
  | refl term => exact .refl term
  | more step _ ih => exact .trans step.conversion ih

def Irreducible (term : Source d scope) : Prop :=
  ∀ reduct, ¬ Step d term reduct

abbrev Reduct (term : Source d scope) :=
  { target : Source d scope // Step d term target }

def Source.headReduct (input atZero : Source d scope) (method : Source d (scope+2)) :
    Option (Reduct (.eliminate input atZero method)) :=
  match input with
  | .zero => some ⟨atZero, .zeroCut atZero method⟩
  | .succ predecessor => some ⟨Source.contractSuccessor predecessor atZero method,
      .successorCut predecessor atZero method⟩
  | .var _ | .annotated _ _ | .eliminate _ _ _ => none

/-- Look for a principal cut, then search the scrutinee, zero method
and bound successor method in order. -/
def Source.nextStep : ∀ {scope} (term : Source d scope), Option (Reduct term)
  | _, .var _ | _, .zero => none
  | _, .succ child =>
    child.nextStep.map fun found => ⟨.succ found.val, .succ found.property⟩
  | _, .annotated term checked =>
    some ⟨Source.ofAffine Source.var term.affineRead, .annotation term checked⟩
  | _, .eliminate input atZero method =>
    (input.headReduct atZero method).orElse fun _ =>
      (input.nextStep.map (fun found => ⟨.eliminate found.val atZero method,
        .eliminateInput atZero method found.property⟩)).orElse fun _ =>
      (atZero.nextStep.map (fun found => ⟨.eliminate input found.val method,
        .eliminateZero input method found.property⟩)).orElse fun _ =>
      method.nextStep.map (fun found => ⟨.eliminate input atZero found.val,
        .eliminateMethod input atZero found.property⟩)
termination_by structural _ term => term

theorem Step.nextStep_isSome (step : Step d (scope := scope) first next) :
    first.nextStep.isSome = true := by
  induction step with
  | annotation => rfl
  | zeroCut => rfl
  | successorCut => rfl
  | succ _ found => simpa only [Source.nextStep, Option.isSome_map] using found
  | eliminateInput _ _ _ found => simp [Source.nextStep, found]
  | eliminateZero _ _ _ found => simp [Source.nextStep, found]
  | eliminateMethod _ _ _ found => simp [Source.nextStep, found]

theorem Source.nextStep_none_iff (term : Source d scope) :
    term.nextStep = none ↔ Irreducible term := by
  constructor
  · intro exhausted reduct move
    have found := move.nextStep_isSome
    rw [exhausted] at found
    cases found
  · intro normal
    cases found : term.nextStep with
    | none => rfl
    | some reduct => exact (normal reduct.val reduct.property).elim

private def Source.constructorInput : Source d scope → Bool
  | .zero | .succ _ => true
  | .var _ | .annotated _ _ | .eliminate _ _ _ => false

private theorem Neutral.quote_constructorInput (code : Neutral scope) (d : Nat) :
    (code.quote d).constructorInput = false := by
  cases code <;> rfl

private theorem eliminate_irreducible (input atZero : Source d scope) (method : Source d (scope+2))
    (stopped : input.constructorInput = false)
    (inputNormal : Irreducible input) (zeroNormal : Irreducible atZero) (methodNormal : Irreducible method) :
    Irreducible (.eliminate input atZero method) := by
  intro result step
  cases step with
  | zeroCut => contradiction
  | successorCut => contradiction
  | eliminateInput _ _ reduced => exact inputNormal _ reduced
  | eliminateZero _ _ reduced => exact zeroNormal _ reduced
  | eliminateMethod _ _ reduced => exact methodNormal _ reduced

mutual

theorem Normal.quote_irreducible (d : Nat) : ∀ code : Normal scope, Irreducible (code.quote d)
  | .zero => by intro _ step; cases step
  | .succ child => by
    intro _ step
    cases step with
    | succ reduced => exact Normal.quote_irreducible d child _ reduced
  | .neutral code => Neutral.quote_irreducible d code
termination_by code => sizeOf code

theorem Neutral.quote_irreducible (d : Nat) : ∀ code : Neutral scope, Irreducible (code.quote d)
  | .var _ => by intro _ step; cases step
  | .stopped input atZero method =>
    eliminate_irreducible _ _ _ (input.quote_constructorInput d) (Neutral.quote_irreducible d input)
      (Normal.quote_irreducible d atZero) (Normal.quote_irreducible d method)
termination_by code => sizeOf code

end

private theorem Source.irreducible_is_quote :
    ∀ {scope} (term : Source d scope), Irreducible term → ∃ code : Normal scope, code.quote d = term
  | _, .var name, _ => ⟨.variable name, rfl⟩
  | _, .zero, _ => ⟨.zero, rfl⟩
  | _, .succ child, stopped => by
    obtain ⟨code, quoted⟩ := Source.irreducible_is_quote child
      (fun _ reduced => stopped _ (.succ reduced))
    exact ⟨.succ code, congrArg Source.succ quoted⟩
  | _, .annotated term checked, stopped => (stopped _ (.annotation term checked)).elim
  | _, .eliminate input atZero method, stopped => by
    obtain ⟨inputCode, inputQuoted⟩ := Source.irreducible_is_quote input
      (fun _ reduced => stopped _ (.eliminateInput atZero method reduced))
    obtain ⟨zeroCode, zeroQuoted⟩ := Source.irreducible_is_quote atZero
      (fun _ reduced => stopped _ (.eliminateZero input method reduced))
    obtain ⟨methodCode, methodQuoted⟩ := Source.irreducible_is_quote method
      (fun _ reduced => stopped _ (.eliminateMethod input atZero reduced))
    subst input
    cases inputCode with
    | zero => exact (stopped _ (.zeroCut atZero method)).elim
    | succ predecessor => exact (stopped _ (.successorCut (predecessor.quote d) atZero method)).elim
    | neutral inputCode =>
      refine ⟨.neutral (.stopped inputCode zeroCode methodCode), ?_⟩
      rw [← zeroQuoted, ← methodQuoted]
      rfl
termination_by _ term _ => sizeOf term

/-- Irreducible source terms are recovered literally by finite readback. -/
theorem Source.irreducible_quote {term : Source d scope} (normal : Irreducible term) :
    term.normalize.quote d = term := by
  obtain ⟨code, rfl⟩ := term.irreducible_is_quote normal
  rw [Normal.quote_normalize]

/-- Termination of compatible source steps implies reachability of the
code returned by the independent readback algorithm. -/
theorem Source.steps_quote_normalize
    (terminates : WellFounded (fun reduct current : Source d scope => Step d current reduct))
    (term : Source d scope) : Steps term (term.normalize.quote d) := by
  induction term using terminates.induction with
  | h current earlier =>
    cases search : current.nextStep with
    | none =>
      rw [current.irreducible_quote ((current.nextStep_none_iff).mp search)]
      exact .refl current
    | some reduct =>
      rw [reduct.property.normalize]
      exact .more reduct.property (earlier reduct.val reduct.property)

/-- A compatible reduction path can always be joined with any other
path out of the same source, at the shared readback. -/
theorem steps_confluent
    (terminates : WellFounded (fun reduct current : Source d scope => Step d current reduct))
    {term left right : Source d scope} (toLeft : Steps term left) (toRight : Steps term right) :
    ∃ join, Steps left join ∧ Steps right join := by
  have leftEq := (steps_conversion toLeft).normalize
  have rightEq := (steps_conversion toRight).normalize
  refine ⟨term.normalize.quote d, ?_, ?_⟩
  · rw [leftEq]
    exact left.steps_quote_normalize terminates
  · rw [rightEq]
    exact right.steps_quote_normalize terminates

theorem steps_joinable_iff_conversion
    (terminates : WellFounded (fun reduct current : Source d scope => Step d current reduct))
    (first next : Source d scope) :
    (∃ join, Steps first join ∧ Steps next join) ↔ Conversion d first next := by
  constructor
  · rintro ⟨_, left, right⟩
    exact (steps_conversion left).trans (steps_conversion right).symm
  · intro conversion
    refine ⟨first.normalize.quote d, first.steps_quote_normalize terminates, ?_⟩
    rw [conversion.normalize]
    exact next.steps_quote_normalize terminates


namespace Example

private def stopWithCutInMethod : Source 1 1 :=
  .eliminate (.var 0) .zero (.eliminate .zero (.var 1) .zero)

private def stopWithReducedMethod : Source 1 1 :=
  .eliminate (.var 0) .zero (.var 1)

example : stopWithCutInMethod.nextStep.map Subtype.val = some stopWithReducedMethod := rfl

end Example

end NatCubical.Glue.Sections.OpenNatElimination
