import CubicalLexicalBetaSubstitution
import CubicalLexicalDevelopment
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)

namespace ParallelTerm

private theorem lambdaBody_step {term next : LexicalTerm n d} {body : LexicalTerm (n + 1) d}
    (step : ParallelTerm term next) (found : term.lambdaBody = some body) :
    ∃ result, next.lambdaBody = some result ∧ ParallelTerm body result := by
  cases step
  case lambda inside =>
    cases Option.some.inj found
    exact ⟨_, rfl, inside⟩
  case annotate typeStep termStep =>
    cases typeStep
    case pi =>
      cases termStep
      case lambda inside =>
        cases Option.some.inj found
        exact ⟨_, rfl, inside⟩
      all_goals simp [LexicalTerm.lambdaBody] at found
    all_goals simp [LexicalTerm.lambdaBody] at found
  all_goals simp [LexicalTerm.lambdaBody] at found

private theorem pairFields_step {term next left right : LexicalTerm n d}
    (step : ParallelTerm term next) (found : term.pairFields = some (left, right)) :
    ∃ lhs rhs, next.pairFields = some (lhs, rhs) ∧ ParallelTerm left lhs ∧ ParallelTerm right rhs := by
  cases step
  case pair leftStep rightStep =>
    cases Option.some.inj found
    exact ⟨_, _, rfl, leftStep, rightStep⟩
  case annotate typeStep termStep =>
    cases typeStep
    case sigma =>
      cases termStep
      case pair leftStep rightStep =>
        cases Option.some.inj found
        exact ⟨_, _, rfl, leftStep, rightStep⟩
      all_goals simp [LexicalTerm.pairFields] at found
    all_goals simp [LexicalTerm.pairFields] at found
  all_goals simp [LexicalTerm.pairFields] at found

private theorem pathBody_step {term next : LexicalTerm n d} {body : LexicalTerm n (d + 1)}
    (step : ParallelTerm term next) (found : term.pathBody = some body) :
    ∃ result, next.pathBody = some result ∧ ParallelTerm body result := by
  cases step
  case pathAbstract inside =>
    cases Option.some.inj found
    exact ⟨_, rfl, inside⟩
  case annotate typeStep termStep =>
    cases typeStep
    case path =>
      cases termStep
      case pathAbstract inside =>
        cases Option.some.inj found
        exact ⟨_, rfl, inside⟩
      all_goals simp [LexicalTerm.pathBody] at found
    all_goals simp [LexicalTerm.pathBody] at found
  all_goals simp [LexicalTerm.pathBody] at found

private theorem betaLambda_at {function argument nextArgument : LexicalTerm n d}
    {body nextBody : LexicalTerm (n + 1) d}
    (found : function.lambdaBody = some body) (step : ParallelTerm body nextBody)
    (arg : ParallelTerm argument nextArgument) :
    ParallelTerm (.apply function argument) (nextBody.subst (.singleTerm nextArgument)) := by
  cases function
  case lambda =>
    cases Option.some.inj found
    exact .betaLambda step arg
  case annotate type operand =>
    cases type
    case pi domain codomain =>
      cases operand
      case lambda =>
        cases Option.some.inj found
        exact .betaAnnotatedLambda domain codomain step arg
      all_goals simp [LexicalTerm.lambdaBody] at found
    all_goals simp [LexicalTerm.lambdaBody] at found
  all_goals simp [LexicalTerm.lambdaBody] at found

private theorem betaFirst_at {argument left right nextLeft : LexicalTerm n d}
    (found : argument.pairFields = some (left, right)) (step : ParallelTerm left nextLeft) :
    ParallelTerm (.first argument) nextLeft := by
  cases argument
  case pair =>
    cases Option.some.inj found
    exact .betaFirst step
  case annotate type operand =>
    cases type
    case sigma domain codomain =>
      cases operand
      case pair =>
        cases Option.some.inj found
        exact .betaAnnotatedFirst domain codomain step
      all_goals simp [LexicalTerm.pairFields] at found
    all_goals simp [LexicalTerm.pairFields] at found
  all_goals simp [LexicalTerm.pairFields] at found

private theorem betaSecond_at {argument left right nextRight : LexicalTerm n d}
    (found : argument.pairFields = some (left, right)) (step : ParallelTerm right nextRight) :
    ParallelTerm (.second argument) nextRight := by
  cases argument
  case pair =>
    cases Option.some.inj found
    exact .betaSecond step
  case annotate type operand =>
    cases type
    case sigma domain codomain =>
      cases operand
      case pair =>
        cases Option.some.inj found
        exact .betaAnnotatedSecond domain codomain step
      all_goals simp [LexicalTerm.pairFields] at found
    all_goals simp [LexicalTerm.pairFields] at found
  all_goals simp [LexicalTerm.pairFields] at found

private theorem betaPath_at {argument : LexicalTerm n d} {body nextBody : LexicalTerm n (d + 1)}
    (position : Dimension d) (found : argument.pathBody = some body) (step : ParallelTerm body nextBody) :
    ParallelTerm (.pathApply argument position) (nextBody.subst (.singleDimension position)) := by
  cases argument
  case pathAbstract =>
    cases Option.some.inj found
    exact .betaPath position step
  case annotate type operand =>
    cases type
    case path family lower upper =>
      cases operand
      case pathAbstract =>
        cases Option.some.inj found
        exact .betaAnnotatedPath family lower upper position step
      all_goals simp [LexicalTerm.pathBody] at found
    all_goals simp [LexicalTerm.pathBody] at found
  all_goals simp [LexicalTerm.pathBody] at found

end ParallelTerm

private theorem toDevelopmentBelow (fuel : Nat) :
    (∀ {n d : Nat} {source target : LexicalType n d}, ParallelType source target →
      source.weight < fuel → ParallelType target source.develop) ∧
    (∀ {n d : Nat} {source target : LexicalTerm n d}, ParallelTerm source target →
      source.weight < fuel → ParallelTerm target source.develop) ∧
    (∀ {n d : Nat} {source target : LexicalWalls n d}, ParallelWalls source target →
      source.weight < fuel → ParallelWalls target source.develop) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    all_goals intro _ _ _ _ _ impossible
    all_goals exact (Nat.not_lt_zero _ impossible).elim
  | succ fuel ih =>
    obtain ⟨typeIH, termIH, wallsIH⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro n d source target step bound
      cases step with
      | name label => exact .name label
      | pi domain codomain => exact .pi (typeIH domain (by simp only [LexicalType.weight] at bound <;> omega)) (typeIH codomain (by simp only [LexicalType.weight] at bound <;> omega))
      | sigma domain codomain => exact .sigma (typeIH domain (by simp only [LexicalType.weight] at bound <;> omega)) (typeIH codomain (by simp only [LexicalType.weight] at bound <;> omega))
      | path family low high => exact .path (typeIH family (by simp only [LexicalType.weight] at bound <;> omega)) (termIH low (by simp only [LexicalType.weight] at bound <;> omega)) (termIH high (by simp only [LexicalType.weight] at bound <;> omega))
    · intro n d source target step bound
      cases step with
      | name label => exact .name label
      | «variable» index => exact .variable index
      | lambda body => exact .lambda (termIH body (by simp only [LexicalTerm.weight] at bound <;> omega))
      | pair lhs rhs => exact .pair (termIH lhs (by simp only [LexicalTerm.weight] at bound <;> omega)) (termIH rhs (by simp only [LexicalTerm.weight] at bound <;> omega))
      | pathAbstract body => exact .pathAbstract (termIH body (by simp only [LexicalTerm.weight] at bound <;> omega))
      | glue base part => exact .glue (termIH base (by simp only [LexicalTerm.weight] at bound <;> omega)) (termIH part (by simp only [LexicalTerm.weight] at bound <;> omega))
      | unglue operand => exact .unglue (termIH operand (by simp only [LexicalTerm.weight] at bound <;> omega))
      | annotate type operand => exact .annotate (typeIH type (by simp only [LexicalTerm.weight] at bound <;> omega)) (termIH operand (by simp only [LexicalTerm.weight] at bound <;> omega))
      | compose family cap walls => exact .compose (typeIH family (by simp only [LexicalTerm.weight] at bound <;> omega)) (termIH cap (by simp only [LexicalTerm.weight] at bound <;> omega)) (wallsIH walls (by simp only [LexicalTerm.weight] at bound <;> omega))
      | apply fn arg =>
        rename_i function nextFunction argument nextArgument
        have fnDeveloped := (termIH fn (by simp only [LexicalTerm.weight] at bound <;> omega))
        have argDeveloped := (termIH arg (by simp only [LexicalTerm.weight] at bound <;> omega))
        rw [LexicalTerm.develop_apply]
        cases selected : function.lambdaBody with
        | none => exact .apply fnDeveloped argDeveloped
        | some body =>
          obtain ⟨_, nextBody, _⟩ := ParallelTerm.lambdaBody_step fn selected
          obtain ⟨_, developedBody, moved⟩ := ParallelTerm.lambdaBody_step fnDeveloped nextBody
          rw [LexicalTerm.develop_lambdaBody selected] at developedBody
          cases Option.some.inj developedBody
          exact ParallelTerm.betaLambda_at nextBody moved argDeveloped
      | first pair =>
        rename_i operand nextOperand
        have operandDeveloped := (termIH pair (by simp only [LexicalTerm.weight] at bound <;> omega))
        rw [LexicalTerm.develop_first]
        cases selected : operand.pairFields with
        | none => exact .first operandDeveloped
        | some fields =>
          rcases fields with ⟨lhs, rhs⟩
          obtain ⟨_, _, nextFields, _, _⟩ := ParallelTerm.pairFields_step pair selected
          obtain ⟨_, _, developedFields, leftSteps, _⟩ := ParallelTerm.pairFields_step operandDeveloped nextFields
          rw [LexicalTerm.develop_pairFields selected] at developedFields
          cases Option.some.inj developedFields
          exact ParallelTerm.betaFirst_at nextFields leftSteps
      | second pair =>
        rename_i operand nextOperand
        have operandDeveloped := (termIH pair (by simp only [LexicalTerm.weight] at bound <;> omega))
        rw [LexicalTerm.develop_second]
        cases selected : operand.pairFields with
        | none => exact .second operandDeveloped
        | some fields =>
          rcases fields with ⟨lhs, rhs⟩
          obtain ⟨_, _, nextFields, _, _⟩ := ParallelTerm.pairFields_step pair selected
          obtain ⟨_, _, developedFields, _, rightSteps⟩ := ParallelTerm.pairFields_step operandDeveloped nextFields
          rw [LexicalTerm.develop_pairFields selected] at developedFields
          cases Option.some.inj developedFields
          exact ParallelTerm.betaSecond_at nextFields rightSteps
      | pathApply position path =>
        rename_i operand nextOperand
        have operandDeveloped := (termIH path (by simp only [LexicalTerm.weight] at bound <;> omega))
        rw [LexicalTerm.develop_pathApply]
        cases selected : operand.pathBody with
        | none => exact .pathApply position operandDeveloped
        | some body =>
          obtain ⟨_, nextBody, _⟩ := ParallelTerm.pathBody_step path selected
          obtain ⟨_, developedBody, moved⟩ := ParallelTerm.pathBody_step operandDeveloped nextBody
          rw [LexicalTerm.develop_pathBody selected] at developedBody
          cases Option.some.inj developedBody
          exact ParallelTerm.betaPath_at position nextBody moved
      | betaLambda body argument =>
        have bodyDeveloped := termIH body (by simp only [LexicalTerm.weight] at bound <;> omega)
        have argumentDeveloped := termIH argument (by simp only [LexicalTerm.weight] at bound <;> omega)
        exact bodyDeveloped.substRelated (ParallelSubstitution.singleTerm argumentDeveloped)
      | betaAnnotatedLambda _ _ body argument =>
        have bodyDeveloped := termIH body (by simp only [LexicalTerm.weight, LexicalType.weight] at bound <;> omega)
        have argumentDeveloped := termIH argument (by simp only [LexicalTerm.weight, LexicalType.weight] at bound <;> omega)
        exact bodyDeveloped.substRelated (ParallelSubstitution.singleTerm argumentDeveloped)
      | betaFirst left | betaAnnotatedFirst _ _ left =>
        have developed := termIH left (by simp only [LexicalTerm.weight, LexicalType.weight] at bound <;> omega)
        exact developed
      | betaSecond right | betaAnnotatedSecond _ _ right =>
        have developed := termIH right (by simp only [LexicalTerm.weight, LexicalType.weight] at bound <;> omega)
        exact developed
      | betaPath position body | betaAnnotatedPath _ _ _ position body =>
        exact (termIH body (by simp only [LexicalTerm.weight, LexicalType.weight] at bound <;> omega)).subst (.singleDimension position)
    · intro n d source target step bound
      cases step with
      | empty => exact .empty
      | extend guard line rest => exact .extend guard (termIH line (by simp only [LexicalWalls.weight] at bound <;> omega)) (wallsIH rest (by simp only [LexicalWalls.weight] at bound <;> omega))

theorem ParallelType.toDevelopment {source target : LexicalType n d} (step : ParallelType source target) :
    ParallelType target source.develop :=
  (toDevelopmentBelow (source.weight + 1)).1 step (Nat.lt_succ_self _)

theorem ParallelTerm.toDevelopment {source target : LexicalTerm n d} (step : ParallelTerm source target) :
    ParallelTerm target source.develop :=
  (toDevelopmentBelow (source.weight + 1)).2.1 step (Nat.lt_succ_self _)

theorem ParallelWalls.toDevelopment {source target : LexicalWalls n d} (step : ParallelWalls source target) :
    ParallelWalls target source.develop :=
  (toDevelopmentBelow (source.weight + 1)).2.2 step (Nat.lt_succ_self _)

open SimpleFunctions (ReductionPath)

theorem ParallelType.diamond {source left right : LexicalType n d}
    (first : ParallelType source left) (second : ParallelType source right) :
    ∃ join, ParallelType left join ∧ ParallelType right join :=
  ⟨source.develop, first.toDevelopment, second.toDevelopment⟩

theorem ParallelTerm.diamond {source left right : LexicalTerm n d}
    (first : ParallelTerm source left) (second : ParallelTerm source right) :
    ∃ join, ParallelTerm left join ∧ ParallelTerm right join :=
  ⟨source.develop, first.toDevelopment, second.toDevelopment⟩

theorem ParallelWalls.diamond {source left right : LexicalWalls n d}
    (first : ParallelWalls source left) (second : ParallelWalls source right) :
    ∃ join, ParallelWalls left join ∧ ParallelWalls right join :=
  ⟨source.develop, first.toDevelopment, second.toDevelopment⟩

theorem ParallelType.confluent {source left right : LexicalType n d}
    (first : ReductionPath ParallelType source left) (second : ReductionPath ParallelType source right) :
    ∃ join, ReductionPath ParallelType left join ∧ ReductionPath ParallelType right join :=
  ReductionPath.confluent ParallelType.diamond first second

theorem ParallelTerm.confluent {source left right : LexicalTerm n d}
    (first : ReductionPath ParallelTerm source left) (second : ReductionPath ParallelTerm source right) :
    ∃ join, ReductionPath ParallelTerm left join ∧ ReductionPath ParallelTerm right join :=
  ReductionPath.confluent ParallelTerm.diamond first second

theorem ParallelWalls.confluent {source left right : LexicalWalls n d}
    (first : ReductionPath ParallelWalls source left) (second : ReductionPath ParallelWalls source right) :
    ∃ join, ReductionPath ParallelWalls left join ∧ ReductionPath ParallelWalls right join :=
  ReductionPath.confluent ParallelWalls.diamond first second

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
