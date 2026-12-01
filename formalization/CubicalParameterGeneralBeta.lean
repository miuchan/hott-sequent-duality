import CubicalParameterIntroductionSearch
import CubicalParameterOrdinarySearch
import CubicalParameterConfluenceCriterion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)

/-- The declared codomain is the actual formation of the written
body in its binder scope. A particular spelling is not required. -/
structure CheckedLambdaBody {context : Presheaf.{0}} {scope : Telescope context count}
    {domain : Small context} {codomain : Small domain.family.total} (registry : Conversions)
    (form : Derivation domain.family.total codomain) (body : ParameterRaw (.term scope domain)) where
  typed : TypedAt (.term scope domain) codomain
  read : ParameterElaborates registry body ⟨codomain, typed⟩
  formation : typed.derivation.formation = form

namespace CheckedLambdaBody

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total} {registry : Conversions}
variable {form : Derivation domain.family.total codomain} {body : ParameterRaw (.term scope domain)}

theorem replay {next : ParameterRaw (.term scope domain)} {new : Typed (.term scope domain)}
    (prior : CheckedLambdaBody registry form body)
    (read : ParameterElaborates registry next new)
    (same : (⟨codomain, prior.typed⟩ : Typed (.term scope domain)).inferredMember = new.inferredMember) :
    Nonempty (CheckedLambdaBody registry form next) := by
  obtain ⟨actualType, actual⟩ := new
  have typeSame : codomain = actualType := congrArg InferredMember.type same
  subst actualType
  exact ⟨⟨actual, read, (TypedAt.observed_formation_eq same).symm.trans prior.formation⟩⟩

end CheckedLambdaBody

/-- Product beta at the actually checked lambda body. This remains a
root rule after its body ascription has itself been contracted. -/
inductive LambdaBetaRoot (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | beta {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {codomain : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation domain.family.total codomain) (body : ParameterRaw (.term scope domain))
      (arg : ParameterRaw scope) (ready : CheckedLambdaBody registry tail body)
      (actual : ParameterSelectedArgument registry head arg)
      (identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity (domain.pi codomain))) :
      LambdaBetaRoot registry (.apply head tail (.lambda head body) arg)
        (instantiateTerm actual.checked.member body)

theorem LambdaBetaRoot.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (move : LambdaBetaRoot registry source target)
    {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ∃ output, ParameterElaborates registry target output ∧ input.inferredMember = output.inferredMember := by
  cases move with
  | beta head tail body arg ready actual identity =>
    cases accepted with
    | apply _ _ fnRead argRead fnFits argFits =>
      have argSame := actual.exact argRead argFits
      cases argSame
      cases fnRead with
      | lambda _ bodyRead =>
        have reading := bodyRead.unique ready.read
        cases reading
        have sameFn := Typed.selected_identity_member
          (Typed.lambda_formation_of_body head ready.formation) identity fnFits
        refine ⟨_, .substitute scope _ ready.read, ?_⟩
        simp only [Typed.inferredMember, Typed.apply, Typed.substitute, Judgement.formation]
        rw [sameFn, ready.formation]
        exact congrArg (fun result => InferredMember.mk _ result (.pull tail actual.checked.member.member))
          (section_eq_of_member (pi_beta _ actual.checked.member))

theorem LambdaBetaRoot.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (move : LambdaBetaRoot registry source target) :
    target.reductionSize < source.reductionSize := by
  cases move <;> simp only [instantiateTerm, reductionSize] <;> omega

def lambdaBetaRule (registry : Conversions) : RootRule where
  moves first next := (introductionRule registry).moves first next ∨ LambdaBetaRoot registry first next

abbrev LambdaStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :=
  ContextStep (lambdaBetaRule registry) (scope := scope)

abbrev LambdaSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :=
  ContextSteps (lambdaBetaRule registry) (scope := scope)

theorem lambdaBeta_preserves (registry : Conversions) : CheckPreserving (lambdaBetaRule registry) registry := by
  intro _ _ _ _ _ move _ accepted
  rcases move with old | beta
  · exact introduction_preserves registry old accepted
  · exact beta.preserve accepted

theorem lambdaBeta_decreases (registry : Conversions) : RootDecreasing (lambdaBetaRule registry) := by
  intro _ _ _ _ _ move
  rcases move with old | beta
  · exact introduction_decreases registry old
  · exact beta.decreases

/-- Every accepted old beta instance is also an instance of the body
formation rule, with the same original substitution and reduct. -/
theorem OrdinaryRootStep.beta_covered {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {codomain : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
    {body : ParameterRaw (.term scope domain)} {arg : ParameterRaw scope}
    {actual : ParameterSelectedArgument registry head arg}
    {identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity (domain.pi codomain))}
    {input : Typed scope}
    (accepted : ParameterElaborates registry (.apply head tail (.lambda head (.ascribe tail body)) arg) input) :
    LambdaBetaRoot registry (.apply head tail (.lambda head (.ascribe tail body)) arg)
      (instantiateTerm actual.checked.member (.ascribe tail body)) := by
  cases accepted with
  | apply _ _ function _ _ _ =>
    cases function with
    | lambda _ ready =>
      cases ready with
      | ascribe _ checked query =>
        exact .beta head tail (.ascribe tail body) arg
          ⟨_, .ascribe tail checked query, Typed.selected_formation query⟩ actual identity

private theorem lambda_step_under_body {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {head : Derivation context domain}
    {body : ParameterRaw (.term scope domain)} {target : ParameterRaw scope}
    (move : LambdaStep registry (.lambda head body) target) :
    ∃ child, target = .lambda head child ∧ LambdaStep registry body child := by
  cases move with
  | lambda _ step => exact ⟨_, rfl, step⟩
  | root move =>
    rcases move with (((principal | admin) | introMove) | beta)
    · cases principal <;> rename_i rule <;> cases rule
    · cases admin
    · cases introMove
    · cases beta

private theorem beta_root_target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {codomain : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
    {body : ParameterRaw (.term scope domain)} {arg target : ParameterRaw scope}
    (actual : ParameterSelectedArgument registry head arg)
    (move : (lambdaBetaRule registry).moves (.apply head tail (.lambda head body) arg) target) :
    target = instantiateTerm actual.checked.member body := by
  rcases move with (((principal | admin) | introMove) | beta)
  · cases principal with
    | ordinary ordinary =>
      cases ordinary with
      | beta _ _ _ _ other _ =>
        rw [actual.exact other.read other.chosen]
    | _ =>
      rename_i impossible
      cases impossible
  · cases admin
  · cases introMove
  · cases beta with
    | beta _ _ _ _ _ other _ =>
      rw [actual.exact other.read other.chosen]

/-- Every peak with a principal product beta joins, including a step
removing an ascription inside the lambda body or a checked change
of the actual argument in its own scope. -/
theorem LambdaBetaRoot.join_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (beta : LambdaBetaRoot registry source target) (branch : LambdaStep registry source other) :
    ReductionJoin (LambdaStep registry) target other := by
  cases beta with
  | beta head tail body arg ready actual identity =>
    cases branch with
    | root alternative =>
      rw [beta_root_target actual alternative]
      exact .refl _ _
    | applyFn _ _ _ inside =>
      obtain ⟨next, rfl, bodyMove⟩ := lambda_step_under_body inside
      obtain ⟨_, checked, same⟩ := bodyMove.preserve (lambdaBeta_preserves registry) ready.read
      obtain ⟨kept⟩ := ready.replay checked same
      exact ⟨instantiateTerm actual.checked.member next,
        .single (.substitute scope _ bodyMove),
        .single (.root (.inr (.beta head tail next arg kept actual identity)))⟩
    | applyArg _ _ _ inside =>
      obtain ⟨_, checked, same⟩ := inside.preserve (lambdaBeta_preserves registry) actual.read
      obtain ⟨replacement, sameMember⟩ := actual.replay checked same
      let step := LambdaBetaRoot.beta head tail body _ ready replacement identity
      refine ⟨instantiateTerm actual.checked.member body, .refl _, .single (.root (.inr ?_))⟩
      rw [sameMember]
      exact step

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
