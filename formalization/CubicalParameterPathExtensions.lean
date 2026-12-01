import CubicalParameterPathPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

/-- A rule extension under which the Path peak argument works. Its two
shape conditions exclude new root overlaps on bare introductions or on
an application with an abstracted Path operand. -/
structure PathRuleExtension (registry : Conversions) (rule : RootRule) where
  includes : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {first next : ParameterRaw scope}, (introductionRule registry).moves first next → rule.moves first next
  preserves : CheckPreserving rule registry
  noBareIntroduction : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {first next : ParameterRaw scope}, first.isIntroduction = true → rule.moves first next → False
  pathOnly : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {operand first next : ParameterRaw scope} {position : WrittenPosition scope},
    PathRootStep (.pathApply operand position) first → rule.moves (.pathApply operand position) next →
      PathRootStep (.pathApply operand position) next

abbrev ReachesValueUnder {context : Presheaf.{0}} {scope : Telescope context count}
    (rule : RootRule) (operand : ParameterRaw scope) : Prop :=
  ∃ value, ContextSteps rule operand value ∧ value.IsValue

def PathEndpointValuesUnder {context : Presheaf.{0}} {scope : Telescope context count}
    (rule : RootRule) : ParameterRaw scope → Prop
  | .pathApply (.pathAbstractAt _ lower upper body) position =>
    ∀ side, Geometry.AtEndpoint position side →
      ReachesValueUnder rule body ∧ ReachesValueUnder rule (if side then upper else lower)
  | _ => True

namespace PathRuleExtension

variable {registry : Conversions} {rule : RootRule} (extension : PathRuleExtension registry rule)
include extension

theorem path_move {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope}
    (path : PathRootStep first next) : rule.moves first next :=
  extension.includes (.inl (.inl (.path path)))

private theorem ascribed_value {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {form : Derivation context type}
    {body : ParameterRaw scope} {input : Typed scope}
    (value : body.IsValue) (accepted : (ParameterRaw.ascribe form body).infer registry = some input) :
    ContextStep rule (.ascribe form body) (suppliedReading input.inferredMember) :=
  ContextStep.mapRoot extension.includes (ascribed_value_to_given value accepted)

private theorem substituted_value {context new : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {form : Derivation context type} {body : ParameterRaw scope}
    {newScope : Telescope new newCount} {change : Map new context} {cut : Code new scope change}
    {input : Typed newScope} (value : body.IsValue)
    (accepted : (ParameterRaw.substitute newScope cut (.ascribe form body)).infer registry = some input) :
    ContextSteps rule (.substitute newScope cut (.ascribe form body)) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | substitute _ _ read =>
    rename_i observed
    have inner := extension.ascribed_value value ((ParameterRaw.infer_iff _ _ _).mpr read)
    refine .more (.substitute newScope cut inner) (.single ?_)
    exact .root (extension.includes (.inl (.inl (.leaf (.given newScope cut observed.inferredMember.formation
      observed.inferredMember.member)))))

private theorem declared_targets {context : Presheaf.{0}} {scope : Telescope context count}
    {written : WrittenPathAbstraction context} {lower upper : ParameterRaw scope}
    {body : ParameterRaw (.dimension scope)} {position : WrittenPosition scope} {side : Bool} {input : Typed scope}
    (values : PathEndpointValuesUnder rule (.pathApply (.pathAbstractAt written lower upper body) position))
    (selected : Geometry.AtEndpoint position side)
    (checked : ParameterElaborates registry (.pathApply (.pathAbstractAt written lower upper body) position) input) :
    ContextSteps rule (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    ContextSteps rule (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) := by
  have accepted := (ParameterRaw.infer_iff _ _ _).mpr checked
  obtain ⟨betaRead, betaAccepted, betaSame⟩ :=
    (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨endRead, endAccepted, endSame⟩ :=
    (PathRootStep.endpoint written lower upper body position side selected).recheck accepted
  obtain ⟨⟨bodyValue, bodyPath, bodyReady⟩, ⟨endValue, endPath, endReady⟩⟩ := values side selected
  let cut := (Code.factor scope (Map.identityMap context)).dimension position.interpret
  have betaPrefix : ContextSteps rule (instantiatePosition position (.ascribe written.formation body))
      (instantiatePosition position (.ascribe written.formation bodyValue)) :=
    bodyPath.lift (fun term => instantiatePosition position (.ascribe written.formation term))
      (fun moved => .single (.substitute scope cut (.ascribe written.formation moved)))
  obtain ⟨bodyRead, bodyAccepted, bodySame⟩ := ContextSteps.recheck betaPrefix extension.preserves betaAccepted
  have betaPath := betaPrefix.trans (extension.substituted_value bodyReady bodyAccepted)
  have endPrefix : ContextSteps rule (declaredEndpoint written lower upper side)
      (.ascribe (written.endpointFormation side) endValue) := by
    cases side
    · exact endPath.lift (ParameterRaw.ascribe (written.endpointFormation false))
        (fun move => .single (ContextStep.ascribe (written.endpointFormation false) move))
    · exact endPath.lift (ParameterRaw.ascribe (written.endpointFormation true))
        (fun move => .single (ContextStep.ascribe (written.endpointFormation true) move))
  obtain ⟨valueRead, valueAccepted, valueSame⟩ := ContextSteps.recheck endPrefix extension.preserves endAccepted
  have endPath := endPrefix.trans (.single (extension.ascribed_value endReady valueAccepted))
  rw [← bodySame, ← betaSame] at betaPath
  rw [← valueSame, ← endSame] at endPath
  exact ⟨betaPath, endPath⟩

theorem join_path_roots {context : Presheaf.{0}} {scope : Telescope context count}
    {source left right : ParameterRaw scope} {input : Typed scope}
    (first : PathRootStep source left) (next : PathRootStep source right)
    (accepted : ParameterElaborates registry source input) (values : PathEndpointValuesUnder rule source) :
    ReductionJoin (ContextStep rule) left right := by
  cases first with
  | inferredBeta =>
    cases next
    exact ⟨_, .refl _, .refl _⟩
  | declaredBeta =>
    cases next with
    | declaredBeta => exact ⟨_, .refl _, .refl _⟩
    | endpoint _ _ _ _ _ _ choices =>
      have joined := extension.declared_targets values choices accepted
      exact ⟨suppliedReading input.inferredMember, joined.1, joined.2⟩
  | endpoint _ _ _ _ _ _ firstEnd =>
    cases next with
    | declaredBeta =>
      have joined := extension.declared_targets values firstEnd accepted
      exact ⟨suppliedReading input.inferredMember, joined.2, joined.1⟩
    | endpoint _ _ _ _ _ _ nextEnd =>
      exact ⟨suppliedReading input.inferredMember, (extension.declared_targets values firstEnd accepted).2,
        (extension.declared_targets values nextEnd accepted).2⟩

/-- The generic Path obligation. Readiness is needed at simultaneous
Path roots, and arbitrary inside steps have a structural joining diagram. -/
theorem join_path_peak {context : Presheaf.{0}} {scope : Telescope context count}
    {source left right : ParameterRaw scope} {input : Typed scope}
    (path : PathRootStep source left) (other : ContextStep rule source right)
    (accepted : ParameterElaborates registry source input) (values : PathEndpointValuesUnder rule source) :
    ReductionJoin (ContextStep rule) left right := by
  have shape : ∃ operand position, source = .pathApply operand position := by
    cases path <;> exact ⟨_, _, rfl⟩
  obtain ⟨operand, position, rfl⟩ := shape
  cases other with
  | root chosen =>
    exact extension.join_path_roots path (extension.pathOnly path chosen) accepted values
  | application _ changed =>
    exact path.join_operand_for extension.path_move extension.noBareIntroduction changed

end PathRuleExtension

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
