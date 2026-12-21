import CubicalParameterGeneralBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NatCubical.SimpleFunctions (ReductionJoin)

private theorem pair_step_in_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {codomain : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
    {left right target : ParameterRaw scope}
    (move : LambdaStep registry (.pair head tail left right) target) :
    (∃ next, target = .pair head tail next right ∧ LambdaStep registry left next) ∨
      (∃ next, target = .pair head tail left next ∧ LambdaStep registry right next) := by
  cases move with
  | root move =>
    rcases move with (((principal | admin) | introMove) | beta)
    · cases principal <;> rename_i rule <;> cases rule
    · cases admin
    · cases introMove
    · cases beta
  | pairLeft _ _ _ changed => exact .inl ⟨_, rfl, changed⟩
  | pairRight _ _ _ changed => exact .inr ⟨_, rfl, changed⟩

private theorem at_ordinary_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (root : OrdinaryRootStep registry first next) :
    LambdaStep registry first next := .root (.inl (.inl (.inl (.ordinary root))))

private theorem first_root_target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {codomain : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
    {left right target : ParameterRaw scope}
    (move : (lambdaBetaRule registry).moves (.first head tail (.pair head tail left right)) target) :
    target = .ascribe head left := by
  rcases move with (((principal | admin) | introMove) | beta)
  · cases principal with
    | ordinary ordinary => cases ordinary; rfl
    | _ => rename_i impossible; cases impossible
  · cases admin
  · cases introMove
  · cases beta

private theorem second_root_target {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {codomain : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total codomain}
    {left right target : ParameterRaw scope}
    (actual : ParameterSelectedArgument registry head left)
    (move : (lambdaBetaRule registry).moves (.second head tail (.pair head tail left right)) target) :
    target = .ascribe (.pull tail actual.checked.member.member) right := by
  rcases move with (((principal | admin) | introMove) | beta)
  · cases principal with
    | ordinary ordinary =>
      cases ordinary with
      | second _ _ _ _ other _ =>
        rw [actual.exact other.read other.chosen]
    | _ => rename_i impossible; cases impossible
  · cases admin
  · cases introMove
  · cases beta

/-- All ordinary principal peaks against the compatible relation of
the extension join. The second projection retains the actual
selected first member, hence literally the same fibre annotation. -/
theorem OrdinaryRootStep.join_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target other : ParameterRaw scope}
    (ordinary : OrdinaryRootStep registry source target) (branch : LambdaStep registry source other)
    {input : Typed scope} (accepted : ParameterElaborates registry source input) :
    ReductionJoin (LambdaStep registry) target other := by
  cases ordinary with
  | beta head tail body arg actual identity =>
    have extended := OrdinaryRootStep.beta_covered (actual := actual) (identity := identity) accepted
    exact extended.join_peak branch
  | first head tail left right identity =>
    cases branch with
    | root alternative =>
      rw [first_root_target alternative]
      exact .refl _ _
    | projectFirst _ _ inside =>
      rcases pair_step_in_operand inside with ⟨next, rfl, insideLeft⟩ | ⟨next, rfl, insideRight⟩
      · exact ⟨.ascribe head next, .single (.ascribe head insideLeft),
          .single (at_ordinary_root (.first head tail next right identity))⟩
      · exact ⟨.ascribe head left, .refl _, .single (at_ordinary_root (.first head tail left next identity))⟩
  | second head tail left right actual identity =>
    cases branch with
    | root alternative =>
      rw [second_root_target actual alternative]
      exact .refl _ _
    | projectSecond _ _ inside =>
      rcases pair_step_in_operand inside with ⟨next, rfl, insideLeft⟩ | ⟨next, rfl, insideRight⟩
      · obtain ⟨_, checked, keeps⟩ := insideLeft.preserve (lambdaBeta_preserves registry) actual.read
        obtain ⟨replacement, sameMember⟩ := actual.replay checked keeps
        refine ⟨.ascribe (.pull tail actual.checked.member.member) right, .refl _, .single ?_⟩
        rw [sameMember]
        exact at_ordinary_root (.second head tail next right replacement identity)
      · exact ⟨.ascribe (.pull tail actual.checked.member.member) next,
          .single (.ascribe _ insideRight),
          .single (at_ordinary_root (.second head tail left next actual identity))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
