import CubicalParameterLambdaConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open NatCubical.SimpleFunctions (ReductionJoin)

def isSupplied {context : Presheaf.{0}} {scope : Telescope context count} : ParameterRaw scope → Bool
  | .given .. => true
  | _ => false

/-- An eliminator whose principal operand is an actual supplied
section. The ordinary application still reads its written argument. -/
def hasSuppliedPrincipal {context : Presheaf.{0}} {scope : Telescope context count} : ParameterRaw scope → Bool
  | .apply _ _ fn _ | .first _ _ fn | .second _ _ fn | .pathApply fn _ | .unglue fn => fn.isSupplied
  | _ => false

/-- The existing checker evaluates the requested elimination at the
actual supplied operand. Its declaration and result fibre are kept. -/
inductive SuppliedEliminatorRoot (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | computed {context : Presheaf.{0}} {scope : Telescope context count}
      {source : ParameterRaw scope} {output : Typed scope}
      (shape : source.hasSuppliedPrincipal = true) (checked : ParameterElaborates registry source output) :
      SuppliedEliminatorRoot registry source (suppliedReading output.inferredMember)

theorem SuppliedEliminatorRoot.target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source next : ParameterRaw scope} {input : Typed scope}
    (step : SuppliedEliminatorRoot registry source next) (checked : ParameterElaborates registry source input) :
    next = suppliedReading input.inferredMember := by
  cases step with
  | computed _ found => cases found.unique checked; rfl

theorem SuppliedEliminatorRoot.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source next : ParameterRaw scope} {input : Typed scope}
    (step : SuppliedEliminatorRoot registry source next) (checked : ParameterElaborates registry source input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  rw [step.target checked]
  exact ⟨_, .given input.inferredMember.formation input.inferredMember.member, rfl⟩

private theorem size_of_supplied_eliminator {context : Presheaf.{0}} {scope : Telescope context count}
    {source : ParameterRaw scope} (head : source.hasSuppliedPrincipal = true) :
    1 < source.reductionSize := by
  cases source
  case pathApply operand coordinate =>
    have positive := reductionSize_pos operand
    simp only [reductionSize]
    omega
  all_goals simp only [hasSuppliedPrincipal, Bool.false_eq_true] at head
  all_goals
    rename_i operand
    first
    | have positive := reductionSize_pos operand
      simp only [reductionSize]
      omega
    | contradiction

theorem SuppliedEliminatorRoot.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source next : ParameterRaw scope} (step : SuppliedEliminatorRoot registry source next) :
    next.reductionSize < source.reductionSize := by
  cases step with
  | computed head checked => exact size_of_supplied_eliminator head

/-- The previous lambda-level rules keep their original meaning. -/
def suppliedEliminatorRule (registry : Conversions) : RootRule where
  moves first next := (lambdaBetaRule registry).moves first next ∨ SuppliedEliminatorRoot registry first next

abbrev SuppliedEliminatorStep {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) := ContextStep (suppliedEliminatorRule registry) (scope := scope)

abbrev SuppliedEliminatorSteps {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) := ContextSteps (suppliedEliminatorRule registry) (scope := scope)

theorem suppliedEliminator_preserves (registry : Conversions) :
    CheckPreserving (suppliedEliminatorRule registry) registry := by
  intro _ _ _ _ _ step _ checked
  rcases step with old | computed
  · exact lambdaBeta_preserves registry old checked
  · exact computed.preserve checked

theorem suppliedEliminator_decreases (registry : Conversions) : RootDecreasing (suppliedEliminatorRule registry) := by
  intro _ _ _ _ _ step
  rcases step with old | computed
  · exact lambdaBeta_decreases registry old
  · exact computed.decreases

theorem suppliedEliminator_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) :
    WellFounded (fun next first : ParameterRaw scope => SuppliedEliminatorStep registry first next) :=
  ContextStep.stronglyNormalizing (suppliedEliminator_decreases registry)

theorem LambdaStep.toSuppliedEliminators {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (step : LambdaStep registry source target) :
    SuppliedEliminatorStep registry source target :=
  ContextStep.mapRoot (fun x => Or.inl x) step

theorem LambdaSteps.toSuppliedEliminators {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (steps : LambdaSteps registry source target) :
    SuppliedEliminatorSteps registry source target :=
  ContextSteps.mapRoot (fun x => Or.inl x) steps

/-- This branch needs no further search over annotations or extra
conversion hypotheses beyond checking the original eliminator. -/
def chooseSuppliedElimination {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    Option {target : ParameterRaw scope // SuppliedEliminatorRoot registry source target} :=
  if shape : source.hasSuppliedPrincipal = true then
    match checked : source.infer registry with
    | none => none
    | some output => some ⟨_, .computed (output := output) shape (infer_sound checked)⟩
  else none

theorem chooseSuppliedElimination_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source target : ParameterRaw scope) :
    (chooseSuppliedElimination registry source).map Subtype.val = some target ↔
      SuppliedEliminatorRoot registry source target := by
  constructor
  · intro selected
    obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact result.property
  · intro root
    cases root with
    | computed shape checked =>
      simp only [chooseSuppliedElimination, dite_eq_left shape]
      split
      · rename_i absent
        rw [(infer_iff _ _ _).mpr checked] at absent
        contradiction
      · rename_i actual found
        cases Option.some.inj (found.symm.trans ((infer_iff _ _ _).mpr checked))
        rfl

theorem isSupplied_iff {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    term.isSupplied = true ↔
      ∃ (type : Small context) (form : FormationCompiler.Derivation context type) (member : Section type),
        term = .given form member := by
  constructor
  · intro shape
    cases term <;> first | exact ⟨_, _, _, rfl⟩ | cases shape
  · rintro ⟨_, _, _, rfl⟩
    rfl

theorem lambda_roots_have_no_supplied_principal {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope}
    (move : (lambdaBetaRule registry).moves source target) :
    source.hasSuppliedPrincipal = false := by
  rcases move with (((principal | admin) | introMove) | beta)
  · cases principal <;> rename_i step <;> cases step <;> rfl
  · cases admin <;> rfl
  · cases introMove <;> rfl
  · cases beta <;> rfl

theorem supplied_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : Small context} (formation : FormationCompiler.Derivation context type)
    (value : Section type) : Terminal (suppliedEliminatorRule registry) (.given (scope := scope) formation value) := by
  intro _ step
  cases step with
  | root move =>
    rcases move with (((principal | admin) | introMove) | beta) | compute
    · cases principal <;> rename_i impossible <;> cases impossible
    · cases admin
    · cases introMove
    · cases beta
    · cases compute with
      | computed shape checked => cases shape

private theorem rejects_supplied_operand_step {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {operand target : ParameterRaw scope}
    (literal : operand.isSupplied = true) (step : SuppliedEliminatorStep registry operand target) : False := by
  obtain ⟨_, form, member, rfl⟩ := (isSupplied_iff operand).mp literal
  exact supplied_terminal registry form member _ step

/-- Only the ordinary argument may be reduced inside a supported
eliminator. It leaves the supplied principal operand in place. -/
theorem supplied_compatible_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source other : ParameterRaw scope}
    (shape : source.hasSuppliedPrincipal = true) (branch : SuppliedEliminatorStep registry source other) :
    SuppliedEliminatorRoot registry source other ∨ other.hasSuppliedPrincipal = true := by
  cases branch with
  | root alternative =>
    rcases alternative with old | compute
    · rw [lambda_roots_have_no_supplied_principal old] at shape
      cases shape
    · exact .inl compute
  | applyArg _ _ _ _ => exact .inr shape
  | applyFn _ _ _ inside => exact (rejects_supplied_operand_step shape inside).elim
  | projectFirst _ _ inside => exact (rejects_supplied_operand_step shape inside).elim
  | projectSecond _ _ inside => exact (rejects_supplied_operand_step shape inside).elim
  | application _ inside => exact (rejects_supplied_operand_step shape inside).elim
  | unglue inside => exact (rejects_supplied_operand_step shape inside).elim
  | _ => cases shape

/-- The computed result is the same literal supplied term regardless
of a competing step, including a change to the actual checked
argument of an application. -/
theorem SuppliedEliminatorRoot.join_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source result other : ParameterRaw scope}
    {input : Typed scope} (root : SuppliedEliminatorRoot registry source result)
    (branch : SuppliedEliminatorStep registry source other) (checked : ParameterElaborates registry source input) :
    ReductionJoin (SuppliedEliminatorStep registry) result other := by
  have target := root.target checked
  cases root with
  | computed shape evaluated =>
    rcases supplied_compatible_cases shape branch with competing | sameShape
    · rw [competing.target checked, target]
      exact .refl _ _
    · obtain ⟨new, readable, same⟩ := branch.preserve (suppliedEliminator_preserves registry) checked
      have reading := congrArg (suppliedReading (scope := scope)) same
      have replay : SuppliedEliminatorStep registry other (suppliedReading new.inferredMember) :=
        .root (.inr (.computed sameShape readable))
      exact ⟨_, .refl _, .single ((target.trans reading).symm ▸ replay)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
