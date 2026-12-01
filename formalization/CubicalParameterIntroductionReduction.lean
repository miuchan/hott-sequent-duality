import CubicalParameterAdministrativeReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- The introduction head is syntactic. The rule below requires both
the complete checked derivation and the selected outer conversion. -/
def isIntroduction {context : Presheaf.{0}} {scope : Telescope context count} : ParameterRaw scope → Bool
  | .lambda _ _ | .pair _ _ _ _ | .pathAbstract _ | .pathAbstractAt _ _ _ _ | .glue _ _ _ _ => true
  | _ => false

inductive IntroductionRootStep (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | ascribed {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (operand : ParameterRaw scope)
      (shape : operand.isIntroduction = true) (picked : ParameterSelectedArgument registry form operand) :
      IntroductionRootStep registry (.ascribe form operand) (.given form picked.checked.member)

theorem IntroductionRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} {input : Typed scope}
    (step : IntroductionRootStep registry first next) (accepted : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | ascribed form operand shape picked =>
    cases accepted with
    | ascribe _ read fits =>
      have actual := picked.exact read fits
      cases actual
      obtain ⟨_, _, same⟩ := (picked.inferred.coerceTo_exact registry form _).mp picked.chosen
      refine ⟨_, .given form picked.checked.member, ?_⟩
      rw [same]
      rfl

theorem IntroductionRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope}
    (step : IntroductionRootStep registry first next) : next.reductionSize < first.reductionSize := by
  cases step with
  | ascribed _ operand _ _ =>
    have positive := operand.reductionSize_pos
    simp only [reductionSize]
    omega

def chooseAscribedIntroduction {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (operand : ParameterRaw scope) :
    Option {target : ParameterRaw scope // IntroductionRootStep registry (.ascribe form operand) target} :=
  if shape : operand.isIntroduction = true then
    (ParameterSelectedArgument.select registry form operand).map fun picked =>
      ⟨_, .ascribed form operand shape picked⟩
  else none

theorem chooseAscribedIntroduction_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {operand target : ParameterRaw scope} (move : IntroductionRootStep registry (.ascribe form operand) target) :
    chooseAscribedIntroduction registry form operand = some ⟨target, move⟩ := by
  cases move with
  | ascribed _ _ shape picked =>
    simp only [chooseAscribedIntroduction, dite_eq_left shape, picked.select_complete, Option.map_some]

theorem chooseAscribedIntroduction_exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (operand target : ParameterRaw scope) :
    (chooseAscribedIntroduction registry form operand).map Subtype.val = some target ↔
      IntroductionRootStep registry (.ascribe form operand) target := by
  constructor
  · intro computed
    obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp computed
    exact found.property
  · intro available
    rw [chooseAscribedIntroduction_complete available, Option.map_some]

def introductionRule (registry : Conversions) : RootRule :=
  ⟨fun first next => (administrativeRule registry).moves first next ∨ IntroductionRootStep registry first next⟩

abbrev IntroductionStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop :=
  ContextStep (introductionRule registry)

abbrev IntroductionSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop :=
  ContextSteps (introductionRule registry)

theorem introduction_preserves (registry : Conversions) :
    CheckPreserving (introductionRule registry) registry := by
  intro _ _ _ _ _ move _ accepted
  rcases move with old | chosen
  · exact administrative_preserves registry old accepted
  · exact chosen.preserve accepted

theorem introduction_decreases (registry : Conversions) : RootDecreasing (introductionRule registry) := by
  intro _ _ _ _ _ move
  rcases move with old | chosen
  · exact administrative_decreases registry old
  · exact chosen.decreases

theorem introduction_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) : WellFounded (fun next first : ParameterRaw scope => IntroductionStep registry first next) :=
  ContextStep.stronglyNormalizing (introduction_decreases registry)

theorem IntroductionSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} {input : Typed scope}
    (path : IntroductionSteps registry first next) (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember :=
  ContextSteps.recheck path (introduction_preserves registry) accepted

theorem introduction_given_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : Small context} (form : Derivation context type) (member : Section type) :
    Terminal (introductionRule registry) (.given (scope := scope) form member) := by
  intro next move
  cases move with
  | root head =>
    change (administrativeRule registry).moves _ _ ∨ IntroductionRootStep registry _ _ at head
    rcases head with old | chosen
    · exact administrative_given_terminal registry form member next (.root old)
    · cases chosen

theorem AdministrativeStep.introduction {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (step : AdministrativeStep registry first next) :
    IntroductionStep registry first next := by
  induction step with
  | root head => exact .root (.inl head)
  | lambda form _ ih => exact .lambda form ih
  | abstract _ ih => exact .abstract ih
  | declaredLower form upper body _ ih => exact .declaredLower form upper body ih
  | declaredUpper form lower body _ ih => exact .declaredUpper form lower body ih
  | declaredBody form lower upper _ ih => exact .declaredBody form lower upper ih
  | application position _ ih => exact .application position ih
  | substitute target written _ ih => exact .substitute target written ih
  | ascribe form _ ih => exact .ascribe form ih
  | composeCap written walls _ ih => exact .composeCap written walls ih
  | composeWall written cap index _ others ih => exact .composeWall written cap index ih others
  | applyFn head tail argument _ ih => exact .applyFn head tail argument ih
  | applyArg head tail function _ ih => exact .applyArg head tail function ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | projectFirst head tail _ ih => exact .projectFirst head tail ih
  | projectSecond head tail _ ih => exact .projectSecond head tail ih
  | glueBase form agreement part _ ih => exact .glueBase form agreement part ih
  | gluePart form agreement base _ ih => exact .gluePart form agreement base ih
  | unglue _ ih => exact .unglue ih
  | russellCode form meaning value _ ih => exact .russellCode form meaning value ih
  | russellValue form meaning code _ ih => exact .russellValue form meaning code ih

theorem AdministrativeSteps.introduction {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (path : AdministrativeSteps registry first next) :
    IntroductionSteps registry first next := by
  induction path with
  | refl => exact .refl _
  | more move _ ih => exact .more (AdministrativeStep.introduction move) ih

theorem IntroductionRootStep.target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} {input : Typed scope}
    (move : IntroductionRootStep registry first next) (accepted : first.infer registry = some input) :
    next = suppliedReading input.inferredMember := by
  cases move with
  | ascribed form operand shaped picked =>
    obtain ⟨output, checked, same⟩ := (IntroductionRootStep.ascribed form operand shaped picked).preserve
      (ParameterRaw.infer_sound accepted)
    cases checked
    exact (congrArg (suppliedReading (scope := scope)) same).symm

theorem ascribed_introduction_to_given {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {operand : ParameterRaw scope} {input : Typed scope} (shaped : operand.isIntroduction = true)
    (accepted : (ParameterRaw.ascribe form operand).infer registry = some input) :
    IntroductionRootStep registry (.ascribe form operand) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | ascribe _ read fits =>
    rename_i actual chosen
    let picked : ParameterSelectedArgument registry form operand := ⟨actual, chosen, read, fits⟩
    let step := IntroductionRootStep.ascribed form operand shaped picked
    exact (step.target accepted) ▸ step

/-- Under the extended relation, steps in a bare introduction are
steps in its premises, so they preserve the introduction head. -/
theorem IntroductionStep.keeps_introduction {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (move : IntroductionStep registry first next)
    (shaped : first.isIntroduction = true) : next.isIntroduction = true := by
  cases first <;> simp only [isIntroduction, Bool.false_eq_true] at shaped
  all_goals
    cases move
    all_goals try rfl
    all_goals
      rename_i head
      change (administrativeRule registry).moves _ _ ∨ IntroductionRootStep registry _ _ at head
      rcases head with old | chosen
      · change PrincipalStep registry _ _ ∨ AdministrativeRootStep registry _ _ at old
        rcases old with principal | administrative
        · cases principal <;> rename_i root <;> cases root
        · cases administrative
      · cases chosen

private theorem ascribed_introduction_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {operand next : ParameterRaw scope} (shaped : operand.isIntroduction = true)
    (move : IntroductionStep registry (.ascribe form operand) next) :
    IntroductionRootStep registry (.ascribe form operand) next ∨
      ∃ rebuilt : ParameterRaw scope, rebuilt.isIntroduction = true ∧ next = .ascribe form rebuilt := by
  cases move with
  | ascribe _ child =>
    exact .inr ⟨_, IntroductionStep.keeps_introduction child shaped, rfl⟩
  | root head =>
    change (administrativeRule registry).moves _ _ ∨ IntroductionRootStep registry _ _ at head
    rcases head with old | chosen
    · change PrincipalStep registry _ _ ∨ AdministrativeRootStep registry _ _ at old
      rcases old with principal | administrative
      · cases principal <;> rename_i root <;> cases root <;> cases shaped
      · cases administrative <;> cases shaped
    · exact .inl chosen

private theorem ascribed_introduction_join_trace {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source reached : ParameterRaw scope} (trace : IntroductionSteps registry source reached) :
    ∀ {type : Small context} {form : Derivation context type} {operand : ParameterRaw scope} {input : Typed scope},
      source = .ascribe form operand → operand.isIntroduction = true →
      source.infer registry = some input →
      IntroductionSteps registry reached (suppliedReading input.inferredMember) := by
  induction trace with
  | refl =>
    intro _ _ _ _ rfl shaped accepted
    exact .single (.root (.inr (ascribed_introduction_to_given shaped accepted)))
  | more move tail ih =>
    intro _ _ _ input rfl shaped accepted
    rcases ascribed_introduction_cases shaped move with contraction | ⟨rebuilt, rebuiltShape, rfl⟩
    · have leaf := contraction.target accepted
      cases tail with
      | refl =>
        rw [leaf]
        exact .refl _
      | more cannot _ =>
        rw [leaf] at cannot
        exact (introduction_given_terminal registry input.inferredMember.formation input.inferredMember.member _ cannot).elim
    · obtain ⟨rebuiltTyped, checked, same⟩ := ContextStep.recheck move (introduction_preserves registry) accepted
      have remaining := ih rfl rebuiltShape checked
      rw [← same] at remaining
      exact remaining

/-- From an accepted ascribed introduction, all finite branches join
at the exact supplied reading, even after reductions in the premises. -/
theorem ascribed_introduction_confluent_from {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {operand : ParameterRaw scope} {input : Typed scope} (shaped : operand.isIntroduction = true)
    (accepted : (ParameterRaw.ascribe form operand).infer registry = some input) :
    Terminal (introductionRule registry) (suppliedReading (scope := scope) input.inferredMember) ∧
      ∀ {reached}, IntroductionSteps registry (.ascribe form operand) reached →
        IntroductionSteps registry reached (suppliedReading input.inferredMember) :=
  ⟨introduction_given_terminal registry input.inferredMember.formation input.inferredMember.member,
    fun trace => ascribed_introduction_join_trace trace rfl shaped accepted⟩

def IsValue {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) : Prop :=
  term.IsLeaf ∨ term.isIntroduction = true

theorem ascribed_value_to_given {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {operand : ParameterRaw scope} {input : Typed scope} (value : operand.IsValue)
    (accepted : (ParameterRaw.ascribe form operand).infer registry = some input) :
    IntroductionStep registry (.ascribe form operand) (suppliedReading input.inferredMember) := by
  rcases value with leaf | intro
  · exact AdministrativeStep.introduction (ascription_reduces_to_leaf leaf accepted)
  · exact .root (.inr (ascribed_introduction_to_given intro accepted))

/-- At two stacked ascriptions, fusing the conversions and reducing
the checked inner introduction also reach the same literal leaf. -/
theorem fused_introduction_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {middle after : Small context}
    {middleForm : Derivation context middle} {finalForm : Derivation context after}
    {operand fused supplied : ParameterRaw scope} {input : Typed scope}
    (fusion : AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm operand)) fused)
    (inner : IntroductionRootStep registry (.ascribe middleForm operand) supplied)
    (accepted : (ParameterRaw.ascribe finalForm (.ascribe middleForm operand)).infer registry = some input) :
    IntroductionStep registry fused (suppliedReading input.inferredMember) ∧
    IntroductionStep registry (.ascribe finalForm supplied) (suppliedReading input.inferredMember) := by
  have shaped : operand.isIntroduction = true := by cases inner; assumption
  have leaf : supplied.IsLeaf := by cases inner; trivial
  have first : IntroductionStep registry (.ascribe finalForm (.ascribe middleForm operand)) fused :=
    .root (.inl (.inr fusion))
  have next : IntroductionStep registry (.ascribe finalForm (.ascribe middleForm operand))
      (.ascribe finalForm supplied) := .ascribe finalForm (.root (.inr inner))
  obtain ⟨leftRead, leftAccepted, leftSame⟩ := ContextStep.recheck first (introduction_preserves registry) accepted
  obtain ⟨rightRead, rightAccepted, rightSame⟩ := ContextStep.recheck next (introduction_preserves registry) accepted
  cases fusion
  have left := ascribed_value_to_given (.inr shaped) leftAccepted
  have right := ascribed_value_to_given (.inl leaf) rightAccepted
  rw [← leftSame] at left
  rw [← rightSame] at right
  exact ⟨left, right⟩

private theorem ascribed_path {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} (form : Derivation context type)
    {first next : ParameterRaw scope} (path : IntroductionSteps registry first next) :
    IntroductionSteps registry (.ascribe form first) (.ascribe form next) := by
  induction path with
  | refl => exact .refl _
  | more move _ ih => exact .more (.ascribe form move) ih

private theorem substitute_path {context new : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    (newScope : Telescope new newCount) {change : Map new context} (cut : MixedSubstitution.Code new scope change)
    {first next : ParameterRaw scope} (path : IntroductionSteps registry first next) :
    IntroductionSteps registry (.substitute newScope cut first) (.substitute newScope cut next) := by
  induction path with
  | refl => exact .refl _
  | more move _ ih => exact .more (.substitute newScope cut move) ih

private theorem substituted_ascribed_value_to_given {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {body : ParameterRaw scope} {newScope : Telescope new newCount} {change : Map new context}
    {written : MixedSubstitution.Code new scope change} {input : Typed newScope} (value : body.IsValue)
    (accepted : (ParameterRaw.substitute newScope written (.ascribe form body)).infer registry = some input) :
    IntroductionSteps registry (.substitute newScope written (.ascribe form body)) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | substitute _ _ read =>
    rename_i observed
    have inner := ascribed_value_to_given value ((ParameterRaw.infer_iff _ _ _).mpr read)
    refine .more (.substitute newScope written inner) (.single ?_)
    exact .root (.inl (.inl (.leaf (.given newScope written observed.inferredMember.formation
      observed.inferredMember.member))))

/-- The declared endpoint branches join when the body and the
selected endpoint reduce to values in their own scopes. The common
term is exactly the original supplied reading. -/
theorem declared_endpoint_join_of_values {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} (endpoint : Geometry.AtEndpoint position side)
    {bodyValue : ParameterRaw (.dimension scope)} {endValue : ParameterRaw scope}
    (bodySteps : IntroductionSteps registry body bodyValue)
    (endpointSteps : IntroductionSteps registry (if side then upper else lower) endValue)
    (bodyReady : bodyValue.IsValue) (endpointReady : endValue.IsValue) {input : Typed scope}
    (accepted : (ParameterRaw.pathApply (.pathAbstractAt written lower upper body) position).infer registry = some input) :
    IntroductionSteps registry (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    IntroductionSteps registry (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) ∧
    Terminal (introductionRule registry) (suppliedReading (scope := scope) input.inferredMember) := by
  obtain ⟨betaRead, betaAccepted, betaSame⟩ :=
    (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨endpointRead, endpointAccepted, endpointSame⟩ :=
    (PathRootStep.endpoint written lower upper body position side endpoint).recheck accepted
  let cut := (MixedSubstitution.Code.factor scope (Map.identityMap context)).dimension position.interpret
  have betaPrefix := substitute_path scope cut (ascribed_path written.formation bodySteps)
  obtain ⟨bodyRead, bodyAccepted, bodySame⟩ := IntroductionSteps.recheck betaPrefix betaAccepted
  have betaPath := betaPrefix.trans (substituted_ascribed_value_to_given bodyReady bodyAccepted)
  have endPrefix : IntroductionSteps registry (declaredEndpoint written lower upper side)
      (.ascribe (written.endpointFormation side) endValue) := by
    cases side
    · exact ascribed_path (written.endpointFormation false) endpointSteps
    · exact ascribed_path (written.endpointFormation true) endpointSteps
  obtain ⟨endpointValue, valueAccepted, valueSame⟩ := IntroductionSteps.recheck endPrefix endpointAccepted
  have endPath := endPrefix.trans (.single (ascribed_value_to_given endpointReady valueAccepted))
  rw [← bodySame, ← betaSame] at betaPath
  rw [← valueSame, ← endpointSame] at endPath
  exact ⟨betaPath, endPath, introduction_given_terminal registry input.inferredMember.formation input.inferredMember.member⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
