import CubicalParameterGeneralBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)

private theorem principal_lambda {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (step : PrincipalStep registry source target) :
    LambdaStep registry source target :=
  .root (.inl (.inl (.inl step)))

private theorem lambda_given_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} (form : Derivation context type) (member : Section type) :
    Terminal (lambdaBetaRule registry) (.given (scope := scope) form member) := by
  intro _ step
  cases step with
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal <;> rename_i head <;> cases head
    · cases admin
    · cases introStep
    · cases beta

private theorem lambda_kan_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity} {cap result : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (move : written.ParameterHeadStep registry cap walls result) :
    Terminal (lambdaBetaRule registry) result := by
  cases move <;> exact lambda_given_terminal _ _

private theorem lambda_kan_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity} {cap result : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (move : (lambdaBetaRule registry).moves (.compose written cap walls) result) :
    written.ParameterHeadStep registry cap walls result := by
  rcases move with (((principal | admin) | introStep) | beta)
  · cases principal with
    | kan head => exact head
    | _ => rename_i impossible; cases impossible
  · cases admin
  · cases introStep
  · cases beta

private theorem lambda_kan_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity} {cap result : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (step : LambdaStep registry (.compose written cap walls) result) :
    written.ParameterHeadStep registry cap walls result ∨
      ∃ newCap newWalls, result = .compose written newCap newWalls := by
  cases step with
  | root move => exact .inl (lambda_kan_root move)
  | composeCap _ _ _ => exact .inr ⟨_, walls, rfl⟩
  | composeWall _ _ _ _ _ => exact .inr ⟨cap, _, rfl⟩

private theorem lambda_join_kan_trace {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source final : ParameterRaw scope} (branch : LambdaSteps registry source final) :
    ∀ {arity} {written : CodedComposition scope arity} {cap : ParameterRaw scope}
      {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} {target : ParameterRaw scope} {input : Typed scope},
      source = .compose written cap walls →
      written.ParameterHeadStep registry cap walls target →
      ParameterElaborates registry (.compose written cap walls) input →
      LambdaSteps registry final target := by
  induction branch with
  | refl =>
    intro _ _ _ _ _ _ rfl head _
    exact .single (principal_lambda (.kan head))
  | more step later ih =>
    intro _ _ _ _ _ _ rfl head checked
    rcases lambda_kan_cases step with collapsed | ⟨_, _, rfl⟩
    · have accepted := (infer_iff _ _ _).mpr checked
      have same := collapsed.unique_target head accepted
      cases later with
      | refl => exact same ▸ .refl _
      | more bad _ => exact (lambda_kan_terminal collapsed _ bad).elim
    · obtain ⟨_, replaced, agrees⟩ := step.preserve (lambdaBeta_preserves registry) checked
      have before := (infer_iff _ _ _).mpr checked
      have after := (infer_iff _ _ _).mpr replaced
      exact ih rfl (head.replay before after agrees) replaced

/-- Every compatible branch from a checked Kan box with an available
head contraction reaches that same literal terminal term. This also
covers a competing contraction using the other Kan head rule. -/
theorem lambda_kan_confluent_from {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity} {cap target : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} {input : Typed scope}
    (head : written.ParameterHeadStep registry cap walls target)
    (accepted : ParameterElaborates registry (.compose written cap walls) input) :
    Terminal (lambdaBetaRule registry) target ∧
      ∀ {reached}, LambdaSteps registry (.compose written cap walls) reached → LambdaSteps registry reached target :=
  ⟨lambda_kan_terminal head, fun branch => lambda_join_kan_trace branch rfl head accepted⟩

theorem lambda_kan_join_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {arity : Nat} {written : CodedComposition scope arity}
    {cap target other : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)} {input : Typed scope}
    (head : written.ParameterHeadStep registry cap walls target)
    (accepted : ParameterElaborates registry (.compose written cap walls) input)
    (branch : LambdaStep registry (.compose written cap walls) other) :
    ReductionJoin (LambdaStep registry) target other :=
  ⟨target, .refl _, (lambda_kan_confluent_from head accepted).2 (.single branch)⟩

private theorem lambda_unglue_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term target : ParameterRaw scope}
    (move : (lambdaBetaRule registry).moves (.unglue term) target) :
    GlueRootStep (.unglue term) target := by
  rcases move with (((principal | admin) | introStep) | beta)
  · cases principal with
    | glue head => exact head
    | _ => rename_i impossible; cases impossible
  · cases admin
  · cases introStep
  · cases beta

private theorem lambda_glue_interior {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {formed : DependentGlue.Formation context}
    {agreement : DependentGlue.BoundaryCheck formed.input} {base target : ParameterRaw scope}
    {part : ParameterRaw (.face scope formed.input.face)}
    (interior : LambdaStep registry (.glue formed agreement base part) target) :
    (∃ next, target = .glue formed agreement next part ∧ LambdaStep registry base next) ∨
      (∃ next, target = .glue formed agreement base next ∧ LambdaStep registry part next) := by
  cases interior with
  | glueBase _ _ _ step => exact .inl ⟨_, rfl, step⟩
  | gluePart _ _ _ step => exact .inr ⟨_, rfl, step⟩
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal <;> rename_i impossible <;> cases impossible
    · cases admin
    · cases introStep
    · cases beta

/-- Glue projection retains the written base and its ascription. An
inner base step remains possible under that same ascription, while
an inner partial-section step is discarded by projection. -/
theorem GlueRootStep.join_lambda_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (head : GlueRootStep source target) (branch : LambdaStep registry source other) :
    ReductionJoin (LambdaStep registry) target other := by
  cases head with
  | beta formed agreement base part =>
    cases branch with
    | root alternative =>
      cases lambda_unglue_root alternative with
      | beta => exact .refl _ _
    | unglue inside =>
      rcases lambda_glue_interior inside with ⟨next, rfl, baseMove⟩ | ⟨next, rfl, _⟩
      · exact ⟨.ascribe formed.base next, .single (.ascribe formed.base baseMove),
          .single (principal_lambda (.glue (.beta formed agreement next part)))⟩
      · exact ⟨.ascribe formed.base base, .refl _,
          .single (principal_lambda (.glue (.beta formed agreement base next)))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
