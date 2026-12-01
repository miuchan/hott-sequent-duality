import CubicalParameterAscriptionChains
import CubicalParameterPathPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionJoin)

private theorem given_lambda_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : Small context} (formation : Derivation context type) (member : Section type) :
    Terminal (lambdaBetaRule registry) (.given (scope := scope) formation member) := by
  intro _ step
  cases step with
  | root move =>
    rcases move with old | beta
    · exact introduction_given_terminal registry _ _ _ (.root old)
    · cases beta

private theorem variable_lambda_terminal {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) (index : Fin count) :
    Terminal (lambdaBetaRule registry) (.variable scope index) := by
  intro _ step
  cases step with
  | root move =>
    rcases move with (((principal | admin) | introMove) | beta)
    · cases principal <;> rename_i impossible <;> cases impossible
    · cases admin
    · cases introMove
    · cases beta

private theorem keeps_value {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {before after : ParameterRaw scope} (move : LambdaStep registry before after)
    (value : before.IsValue) : after.IsValue := by
  rcases value with leaf | introHead
  · cases before with
    | given form member => exact (given_lambda_terminal registry form member _ move).elim
    | «variable» scope index => exact (variable_lambda_terminal scope registry index _ move).elim
    | _ => cases leaf
  · apply Or.inr
    cases before <;> simp only [isIntroduction, Bool.false_eq_true] at introHead
    all_goals
      cases move
      all_goals try rfl
      all_goals
        rename_i root
        rcases root with (((principal | admin) | introMove) | beta)
        · cases principal <;> rename_i impossible <;> cases impossible
        · cases admin
        · cases introMove
        · cases beta

private theorem supplied_target_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {type : Small context}
    {formation : Derivation context type} {member : Section type} {input : Typed scope}
    (step : LambdaStep registry source (.given formation member))
    (accepted : ParameterElaborates registry source input) :
    .given (scope := scope) formation member = suppliedReading input.inferredMember := by
  obtain ⟨_, checked, same⟩ := step.preserve (lambdaBeta_preserves registry) accepted
  cases checked
  exact (congrArg (suppliedReading (scope := scope)) same).symm

private theorem ascription_root_cases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {body target : ParameterRaw scope}
    (root : (lambdaBetaRule registry).moves (.ascribe form body) target) :
    (∃ picked : ParameterSelectedArgument registry form body,
      body.IsValue ∧ target = .given form picked.checked.member) ∨
      ∃ (intermediate : Small context) (inner : Derivation context intermediate) (base : ParameterRaw scope),
        body = .ascribe inner base ∧ target = .ascribe form base := by
  rcases root with (((principal | admin) | introMove) | beta)
  · cases principal with
    | leaf leaf =>
      cases leaf with
      | ascribed _ _ _ picked => exact .inl ⟨picked, .inl True.intro, rfl⟩
    | _ => rename_i impossible; cases impossible
  · cases admin with
    | ascribedVariable _ _ picked => exact .inl ⟨picked, .inl True.intro, rfl⟩
    | fuseAscriptions inner _ base _ _ _ _ _ _ _ => exact .inr ⟨_, inner, base, rfl, rfl⟩
  · cases introMove with
    | ascribed _ _ shaped picked => exact .inl ⟨picked, .inr shaped, rfl⟩
  · cases beta

private theorem ascription_is_not_value {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} (form : Derivation context type) (base : ParameterRaw scope) :
    ¬(.ascribe form base : ParameterRaw scope).IsValue := by
  intro value
  rcases value with leaf | introHead
  · cases leaf
  · cases introHead

private theorem collapse_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {body other : ParameterRaw scope} {member : Section type} {input : Typed scope}
    (value : body.IsValue) (atHead : LambdaStep registry (.ascribe form body) (.given form member))
    (branch : LambdaStep registry (.ascribe form body) other)
    (accepted : ParameterElaborates registry (.ascribe form body) input) :
    ReductionJoin (LambdaStep registry) (.given form member) other := by
  have computed := supplied_target_eq atHead accepted
  cases branch with
  | root alternate =>
    rcases ascription_root_cases alternate with ⟨_, _, rfl⟩ | ⟨_, inner, base, rfl, _⟩
    · have same := supplied_target_eq (.root alternate) accepted
      rw [computed.trans same.symm]
      exact .refl _ _
    · exact (ascription_is_not_value inner base value).elim
  | ascribe _ inside =>
    obtain ⟨after, checked, same⟩ := (ContextStep.ascribe form inside).preserve (lambdaBeta_preserves registry) accepted
    have path := ascribed_value_to_given (keeps_value inside value) ((infer_iff _ _ _).mpr checked)
    have leafSame := congrArg (suppliedReading (scope := scope)) same
    exact ⟨.given form member, .refl _, .single ((computed.trans leafSame).symm ▸ path.toLambda)⟩

private theorem fuse_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes)
    {middle after : Small context} {inner : Derivation context middle} {outer : Derivation context after}
    {base other : ParameterRaw scope} {input : Typed scope}
    (branch : LambdaStep registry (.ascribe outer (.ascribe inner base)) other)
    (accepted : ParameterElaborates registry (.ascribe outer (.ascribe inner base)) input) :
    ReductionJoin (LambdaStep registry) (.ascribe outer base) other := by
  cases branch with
  | root alternate =>
    rcases ascription_root_cases alternate with ⟨_, impossible, _⟩ | ⟨_, _, _, same, rfl⟩
    · exact (ascription_is_not_value inner base impossible).elim
    · cases same
      exact .refl _ _
  | ascribe _ inside =>
    cases inside with
    | ascribe _ bodyStep =>
      have preserved := ContextStep.ascribe outer (ContextStep.ascribe inner bodyStep)
      obtain ⟨_, checked, _⟩ := preserved.preserve (lambdaBeta_preserves registry) accepted
      exact ⟨_, .single (.ascribe outer bodyStep),
        .single (.root (.inl (.inl (.inr (AdministrativeRootStep.fusion_of_acceptance composes checked)))))⟩
    | root innerMove =>
      rcases ascription_root_cases innerMove with ⟨picked, ready, rfl⟩ | ⟨_, nested, rest, rfl, rfl⟩
      · let direct := AdministrativeRootStep.fusion_of_acceptance composes accepted
        obtain ⟨directRead, directChecked, directSame⟩ := direct.preserve accepted
        obtain ⟨otherRead, otherChecked, otherSame⟩ :=
          (ContextStep.ascribe outer (.root innerMove)).preserve (lambdaBeta_preserves registry) accepted
        have directPath := ascribed_value_to_given ready ((infer_iff _ _ _).mpr directChecked)
        have givenValue : (ParameterRaw.given (scope := scope) inner picked.checked.member).IsValue :=
          .inl True.intro
        have otherPath := ascribed_value_to_given givenValue ((infer_iff _ _ _).mpr otherChecked)
        have linked := congrArg (suppliedReading (scope := scope)) (otherSame.symm.trans directSame)
        exact ⟨_, .single directPath.toLambda, .single (linked ▸ otherPath.toLambda)⟩
      · obtain ⟨common, first, second⟩ := adjacent_fusions_join composes accepted
        exact ⟨common, IntroductionSteps.toLambda first, IntroductionSteps.toLambda second⟩

theorem IntroductionRootStep.join_lambda_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (root : IntroductionRootStep registry source target) (branch : LambdaStep registry source other)
    {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ReductionJoin (LambdaStep registry) target other := by
  cases root with
  | ascribed _ _ shaped picked =>
    exact collapse_peak (.inr shaped) (.root (.inl (.inr (.ascribed _ _ shaped picked)))) branch accepted

theorem AdministrativeRootStep.join_lambda_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (composes : registry.Composes) {source target other : ParameterRaw scope}
    (root : AdministrativeRootStep registry source target) (branch : LambdaStep registry source other)
    {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ReductionJoin (LambdaStep registry) target other := by
  cases root with
  | ascribedVariable form index picked =>
    exact collapse_peak (body := .variable scope index) (.inl True.intro)
      (.root (.inl (.inl (.inr (.ascribedVariable form index picked))))) branch accepted
  | fuseAscriptions => exact fuse_peak composes branch accepted

theorem LeafRootStep.join_lambda_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (root : LeafRootStep registry source target) (branch : LambdaStep registry source other)
    {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ReductionJoin (LambdaStep registry) target other := by
  cases root with
  | ascribed found member form picked =>
    exact collapse_peak (body := .given found member) (.inl True.intro)
      (.root (.inl (.inl (.inl (.leaf (.ascribed found member form picked)))))) branch accepted
  | given | lookup =>
    cases branch with
    | substitute _ _ inside =>
      first
      | exact (given_lambda_terminal registry _ _ _ inside).elim
      | exact (variable_lambda_terminal _ registry _ _ inside).elim
    | root alternative =>
      rcases alternative with (((principal | admin) | introMove) | beta)
      · cases principal with
        | leaf leaf => cases leaf; exact .refl _ _
        | _ => rename_i impossible; cases impossible
      · cases admin
      · cases introMove
      · cases beta

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
