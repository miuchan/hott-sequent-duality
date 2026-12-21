import CubicalParameterIntroductionReduction
import CubicalParameterAdministrativeSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

namespace AdministrativeDecisions

variable {registry : Conversions}

private def chooseIntroduction (registry : Conversions)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    Option {target : ParameterRaw scope // IntroductionRootStep registry term target} :=
  match term with
  | .ascribe form operand => chooseAscribedIntroduction registry form operand
  | _ => none

private theorem chooseIntroduction_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {term target : ParameterRaw scope} (step : IntroductionRootStep registry term target) :
    chooseIntroduction registry term = some ⟨target, step⟩ := by
  cases step with
  | ascribed form operand shaped picked =>
    exact chooseAscribedIntroduction_complete (.ascribed form operand shaped picked)

/-- The complete selector for the extended relation keeps all older
administrative and principal choices ahead of introduction ascriptions. -/
def introductionSelector (decisions : AdministrativeDecisions registry) : RootSelector (introductionRule registry) where
  next term :=
    ((decisions.rootSelector.next term).map fun hit => ⟨hit.val, Or.inl hit.property⟩).orElse fun _ =>
      (chooseIntroduction registry term).map fun hit => ⟨hit.val, Or.inr hit.property⟩
  exhausted term absent target move := by
    cases lower : decisions.rootSelector.next term with
    | some hit => simp [lower, Option.orElse] at absent
    | none =>
      have noIntroduction : chooseIntroduction registry term = none := by
        simpa only [lower, Option.map_none, Option.orElse, Option.map_eq_none_iff] using absent
      rcases move with old | new
      · exact decisions.rootSelector.exhausted term lower target old
      · exact (Option.some_ne_none _) ((chooseIntroduction_complete new).symm.trans noIntroduction)

theorem introductionSelector_priority (decisions : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {term : ParameterRaw scope}
    {hit : {target : ParameterRaw scope // (administrativeRule registry).moves term target}}
    (selected : decisions.rootSelector.next term = some hit) :
    decisions.introductionSelector.next term = some ⟨hit.val, Or.inl hit.property⟩ := by
  simp only [introductionSelector, selected, Option.map_some, Option.orElse]

theorem introductionSelector_none_iff (decisions : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    decisions.introductionSelector.next term = none ↔
      ∀ target, ¬ (introductionRule registry).moves term target := by
  constructor
  · exact decisions.introductionSelector.exhausted term
  · intro noHead
    cases found : decisions.introductionSelector.next term with
    | none => rfl
    | some step => exact (noHead step.val step.property).elim

def normalizeIntroductions (decisions : AdministrativeDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} (term : ParameterRaw scope) :
    FinishedReduction (introductionRule registry) term :=
  let selector := decisions.introductionSelector
  normalizeWith (introduction_decreases registry) selector.locate
    (fun term missing => (selector.locate_none_iff term).mp missing) term

theorem normalizeIntroductions_recheck (decisions : AdministrativeDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} {term : ParameterRaw scope} {input : Typed scope}
    (accepted : term.infer registry = some input) :
    Terminal (introductionRule registry) (decisions.normalizeIntroductions term).normal ∧
      ∃ output, (decisions.normalizeIntroductions term).normal.infer registry = some output ∧
        input.inferredMember = output.inferredMember :=
  ⟨(decisions.normalizeIntroductions term).terminal,
    IntroductionSteps.recheck (decisions.normalizeIntroductions term).path accepted⟩

/-- On an accepted ascribed introduction the executable strategy
produces the same literal supplied term as the local joining theorem. -/
theorem normalizeIntroductions_ascribed (decisions : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {type : ScheduledRussellProducts.Small context}
    {form : FormationCompiler.Derivation context type} {operand : ParameterRaw scope}
    {input : Typed scope} (shaped : operand.isIntroduction = true)
    (accepted : (ParameterRaw.ascribe form operand).infer registry = some input) :
    (decisions.normalizeIntroductions (.ascribe form operand)).normal = suppliedReading input.inferredMember := by
  let result := decisions.normalizeIntroductions (.ascribe form operand)
  have remaining := (ascribed_introduction_confluent_from shaped accepted).2 result.path
  have stopped := result.terminal
  change result.normal = _
  generalize result.normal = normal at remaining stopped ⊢
  cases remaining with
  | refl => rfl
  | more step _ => exact (stopped _ step).elim

end AdministrativeDecisions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
