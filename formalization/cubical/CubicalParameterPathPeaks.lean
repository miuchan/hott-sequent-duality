import CubicalParameterIntroductionReduction
import CubicalParameterGeneralBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin)
open MixedSubstitution (Code)

private theorem lift_path_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source target : ParameterRaw scope} (step : PathRootStep source target) :
    IntroductionStep registry source target :=
  .root (.inl (.inl (.path step)))

private theorem no_introduction_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source next : ParameterRaw scope} (shaped : source.isIntroduction = true)
    (move : (introductionRule registry).moves source next) : False := by
  change (administrativeRule registry).moves source next ∨ IntroductionRootStep registry source next at move
  rcases move with old | introduction
  · change PrincipalStep registry source next ∨ AdministrativeRootStep registry source next at old
    rcases old with principal | administrative
    · cases principal <;> rename_i root <;> cases root <;> cases shaped
    · cases administrative <;> cases shaped
  · cases introduction
    cases shaped

private theorem path_application_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {path target : ParameterRaw scope} {position : WrittenPosition scope}
    (move : (introductionRule registry).moves (.pathApply path position) target) :
    PathRootStep (.pathApply path position) target := by
  change (administrativeRule registry).moves _ _ ∨ IntroductionRootStep registry _ _ at move
  rcases move with old | introduction
  · change PrincipalStep registry _ _ ∨ AdministrativeRootStep registry _ _ at old
    rcases old with principal | administrative
    · cases principal with
      | path step => exact step
      | _ => rename_i step; cases step
    · cases administrative
  · cases introduction

/-- An arbitrarily deep operand step can be replayed after the Path
contraction. Steps in discarded operands leave the reduct unchanged. -/
theorem PathRootStep.join_operand_for {context : Presheaf.{0}} {scope : Telescope context count}
    {operand rebuilt left : ParameterRaw scope} {position : WrittenPosition scope}
    {rule : RootRule}
    (includePath : ∀ {first next : ParameterRaw scope}, PathRootStep first next → rule.moves first next)
    (noBareIntro : ∀ {first next : ParameterRaw scope}, first.isIntroduction = true → rule.moves first next → False)
    (root : PathRootStep (.pathApply operand position) left)
    (inside : ContextStep rule operand rebuilt) :
    ReductionJoin (ContextStep rule) left (.pathApply rebuilt position) := by
  have lift {first next : ParameterRaw scope} (path : PathRootStep first next) : ContextStep rule first next :=
    .root (includePath path)
  cases root with
  | inferredBeta body position =>
    cases inside with
    | root impossible => exact (noBareIntro rfl impossible).elim
    | abstract changed =>
      rename_i nextBody
      let insert := (Code.factor scope (Map.identityMap context)).dimension position.interpret
      exact ⟨instantiatePosition position nextBody, .single (.substitute scope insert changed),
        .single (lift (.inferredBeta nextBody position))⟩
  | declaredBeta written lower upper body position =>
    cases inside with
    | root impossible => exact (noBareIntro rfl impossible).elim
    | declaredLower _ _ _ changed =>
      rename_i nextLower
      exact ⟨_, .refl _, .single (lift (.declaredBeta written nextLower upper body position))⟩
    | declaredUpper _ _ _ changed =>
      rename_i nextUpper
      exact ⟨_, .refl _, .single (lift (.declaredBeta written lower nextUpper body position))⟩
    | declaredBody _ _ _ changed =>
      rename_i nextBody
      let insert := (Code.factor scope (Map.identityMap context)).dimension position.interpret
      exact ⟨instantiatePosition position (.ascribe written.formation nextBody),
        .single (.substitute scope insert (.ascribe written.formation changed)),
        .single (lift (.declaredBeta written lower upper nextBody position))⟩
  | endpoint written lower upper body position side atEnd =>
    cases inside with
    | root impossible => exact (noBareIntro rfl impossible).elim
    | declaredLower _ _ _ changed =>
      rename_i nextLower
      cases side
      · exact ⟨_, .single (.ascribe (written.endpointFormation false) changed),
          .single (lift (.endpoint written nextLower upper body position false atEnd))⟩
      · exact ⟨_, .refl _, .single (lift (.endpoint written nextLower upper body position true atEnd))⟩
    | declaredUpper _ _ _ changed =>
      rename_i nextUpper
      cases side
      · exact ⟨_, .refl _, .single (lift (.endpoint written lower nextUpper body position false atEnd))⟩
      · exact ⟨_, .single (.ascribe (written.endpointFormation true) changed),
          .single (lift (.endpoint written lower nextUpper body position true atEnd))⟩
    | declaredBody _ _ _ changed =>
      rename_i nextBody
      exact ⟨_, .refl _, .single (lift (.endpoint written lower upper nextBody position side atEnd))⟩

theorem PathRootStep.join_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {operand rebuilt left : ParameterRaw scope} {position : WrittenPosition scope}
    (root : PathRootStep (.pathApply operand position) left)
    (inside : IntroductionStep registry operand rebuilt) :
    ReductionJoin (IntroductionStep registry) left (.pathApply rebuilt position) :=
  root.join_operand_for (fun move => .inl (.inl (.path move))) no_introduction_root inside

theorem PathRootStep.join_lambda_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {operand rebuilt left : ParameterRaw scope} {position : WrittenPosition scope}
    (root : PathRootStep (.pathApply operand position) left) (inside : LambdaStep registry operand rebuilt) :
    ReductionJoin (LambdaStep registry) left (.pathApply rebuilt position) := by
  apply root.join_operand_for (rule := lambdaBetaRule registry) (fun move => .inl (.inl (.inl (.path move)))) ?_ inside
  intro source next shaped move
  rcases move with old | beta
  · exact no_introduction_root shaped old
  · cases beta
    cases shaped

abbrev ReachesValue {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (operand : ParameterRaw scope) : Prop :=
  ∃ value, IntroductionSteps registry operand value ∧ value.IsValue

/-- The extra witnesses required for a declared Path endpoint
overlap. At a position with no endpoint branch there is no condition. -/
def PathEndpointValues {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) : ParameterRaw scope → Prop
  | .pathApply (.pathAbstractAt _ lower upper body) position =>
    ∀ side, Geometry.AtEndpoint position side →
      ReachesValue registry body ∧ ReachesValue registry (if side then upper else lower)
  | _ => True

private theorem declared_targets_to_reading {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} {input : Typed scope}
    (values : PathEndpointValues registry (.pathApply (.pathAbstractAt written lower upper body) position))
    (selected : Geometry.AtEndpoint position side)
    (accepted : ParameterElaborates registry (.pathApply (.pathAbstractAt written lower upper body) position) input) :
    IntroductionSteps registry (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    IntroductionSteps registry (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) := by
  obtain ⟨⟨bodyValue, bodyPath, bodyReady⟩, ⟨endValue, endPath, endReady⟩⟩ := values side selected
  have joined := declared_endpoint_join_of_values selected bodyPath endPath bodyReady endReady
    ((ParameterRaw.infer_iff _ _ _).mpr accepted)
  exact ⟨joined.1, joined.2.1⟩

/-- With the eventual-value witnesses, the actual principal Path
overlaps join. This includes two enabled endpoint rules when the
context has no generalized sites. -/
theorem PathRootStep.join_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (first : PathRootStep source left) (second : PathRootStep source right)
    (accepted : ParameterElaborates registry source input) (values : PathEndpointValues registry source) :
    ReductionJoin (IntroductionStep registry) left right := by
  cases first with
  | inferredBeta body position =>
    cases second
    exact ⟨_, .refl _, .refl _⟩
  | declaredBeta written lower upper body position =>
    cases second with
    | declaredBeta =>
      exact ⟨_, .refl _, .refl _⟩
    | endpoint _ _ _ _ _ side atEnd =>
      have joined := declared_targets_to_reading values atEnd accepted
      exact ⟨suppliedReading input.inferredMember, joined.1, joined.2⟩
  | endpoint written lower upper body position side firstEnd =>
    cases second with
    | declaredBeta =>
      have joined := declared_targets_to_reading values firstEnd accepted
      exact ⟨suppliedReading input.inferredMember, joined.2, joined.1⟩
    | endpoint _ _ _ _ _ nextSide nextEnd =>
      exact ⟨suppliedReading input.inferredMember, (declared_targets_to_reading values firstEnd accepted).2,
        (declared_targets_to_reading values nextEnd accepted).2⟩

private theorem path_application_shape {context : Presheaf.{0}} {scope : Telescope context count}
    {source next : ParameterRaw scope} (move : PathRootStep source next) :
    ∃ operand position, source = .pathApply operand position := by
  cases move <;> exact ⟨_, _, rfl⟩

theorem PathRootStep.join_lambda_inside {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope}
    (principal : PathRootStep source left) (inside : OperandStep (lambdaBetaRule registry) source right) :
    ReductionJoin (LambdaStep registry) left right := by
  obtain ⟨operand, position, rfl⟩ := path_application_shape principal
  obtain ⟨index, rebuilt, step, rfl⟩ := inside
  have unique : index = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) index 0
  subst index
  have put : Operator.replace (head := .pathApply position) (fun _ => operand) 0 rebuilt 0 = rebuilt :=
    Operator.replace_same (head := .pathApply position) (fun _ => operand) 0 rebuilt
  simp only [layer, Operator.build, put]
  exact principal.join_lambda_operand step

/-- Discharge the checked root-peak obligation when the principal
branch is a Path step. Readiness is used only at a root overlap. -/
theorem PathRootStep.checked_join {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (principal : PathRootStep source left) (other : IntroductionStep registry source right)
    (accepted : ParameterElaborates registry source input) (values : PathEndpointValues registry source) :
    ReductionJoin (IntroductionStep registry) left right := by
  obtain ⟨operand, position, rfl⟩ := path_application_shape principal
  cases other with
  | root chosen => exact principal.join_root (path_application_root chosen) accepted values
  | application _ inside => exact principal.join_operand inside

theorem PathRootStep.checked_join_rechecks {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (principal : PathRootStep source left) (other : IntroductionStep registry source right)
    (accepted : source.infer registry = some input) (values : PathEndpointValues registry source) :
    ∃ common, IntroductionSteps registry left common ∧ IntroductionSteps registry right common ∧
      ∃ output, common.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨common, fromLeft, fromRight⟩ := principal.checked_join other (infer_sound accepted) values
  obtain ⟨middle, leftRead, firstSame⟩ := ContextStep.recheck (lift_path_root principal) (introduction_preserves registry) accepted
  obtain ⟨output, commonRead, nextSame⟩ := IntroductionSteps.recheck fromLeft leftRead
  exact ⟨common, fromLeft, fromRight, output, commonRead, firstSame.trans nextSame⟩

/-- Inclusion of principal rules lifts to compatible steps. The
exact operand view accounts for every scope, including whole walls. -/
theorem ContextStep.mapRoot {rule nextRule : RootRule}
    (includeRoot : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {source target : ParameterRaw scope}, rule.moves source target → nextRule.moves source target)
    {context : Presheaf.{0}} {scope : Telescope context count} {source target : ParameterRaw scope}
    (move : ContextStep rule source target) : ContextStep nextRule source target := by
  have lifts : ∀ size, ∀ {base : Presheaf.{0}} {n : Nat} {sc : Telescope base n} {first next : ParameterRaw sc},
      first.reductionSize = size → ContextStep rule first next → ContextStep nextRule first next := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size earlier =>
      intro _ _ _ first next measured moved
      rcases moved.root_or_operand with root | ⟨index, replacement, inside, rfl⟩
      · exact .root (includeRoot root)
      · have smaller : (first.layer.2 index).reductionSize < size :=
          measured ▸ operand_reductionSize_lt first index
        have child := earlier _ smaller rfl inside
        simpa only [layer_build_back] using first.layer.1.replaceStep first.layer.2 index child
  exact lifts _ rfl move

theorem ContextSteps.mapRoot {rule nextRule : RootRule}
    (includeRoot : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {source target : ParameterRaw scope}, rule.moves source target → nextRule.moves source target)
    {context : Presheaf.{0}} {scope : Telescope context count} {source target : ParameterRaw scope}
    (trace : ContextSteps rule source target) : ContextSteps nextRule source target :=
  trace.lift id (fun move => .single (ContextStep.mapRoot includeRoot move))

theorem IntroductionStep.toLambda {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (move : IntroductionStep registry first next) :
    LambdaStep registry first next :=
  ContextStep.mapRoot (nextRule := lambdaBetaRule registry) (fun old => .inl old) move

theorem IntroductionSteps.toLambda {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (trace : IntroductionSteps registry first next) :
    LambdaSteps registry first next :=
  ContextSteps.mapRoot (nextRule := lambdaBetaRule registry) (fun old => .inl old) trace

abbrev LambdaReachesValue {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (operand : ParameterRaw scope) : Prop :=
  ∃ value, LambdaSteps registry operand value ∧ value.IsValue

def LambdaPathEndpointValues {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) : ParameterRaw scope → Prop
  | .pathApply (.pathAbstractAt _ lower upper body) position =>
    ∀ side, Geometry.AtEndpoint position side →
      LambdaReachesValue registry body ∧ LambdaReachesValue registry (if side then upper else lower)
  | _ => True

private theorem lambda_substituted_value_to_reading {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : ScheduledRussellProducts.Small context} {form : FormationCompiler.Derivation context type}
    {body : ParameterRaw scope} {newScope : Telescope new newCount} {change : Map new context}
    {cut : Code new scope change} {input : Typed newScope} (value : body.IsValue)
    (accepted : (ParameterRaw.substitute newScope cut (.ascribe form body)).infer registry = some input) :
    LambdaSteps registry (.substitute newScope cut (.ascribe form body)) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | substitute _ _ read =>
    rename_i observed
    have inner := IntroductionStep.toLambda (ascribed_value_to_given value ((ParameterRaw.infer_iff _ _ _).mpr read))
    refine .more (.substitute newScope cut inner) (.single ?_)
    exact IntroductionStep.toLambda (.root (.inl (.inl (.leaf (.given newScope cut observed.inferredMember.formation
      observed.inferredMember.member)))))

private theorem lambda_declared_targets_to_reading {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} {input : Typed scope}
    (values : LambdaPathEndpointValues registry (.pathApply (.pathAbstractAt written lower upper body) position))
    (selected : Geometry.AtEndpoint position side)
    (checked : ParameterElaborates registry (.pathApply (.pathAbstractAt written lower upper body) position) input) :
    LambdaSteps registry (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    LambdaSteps registry (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) := by
  have accepted := (ParameterRaw.infer_iff _ _ _).mpr checked
  obtain ⟨betaRead, betaAccepted, betaSame⟩ :=
    (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨endRead, endAccepted, endSame⟩ :=
    (PathRootStep.endpoint written lower upper body position side selected).recheck accepted
  obtain ⟨⟨bodyValue, bodyPath, bodyReady⟩, ⟨endValue, endPath, endReady⟩⟩ := values side selected
  let cut := (Code.factor scope (Map.identityMap context)).dimension position.interpret
  have betaPrefix : LambdaSteps registry (instantiatePosition position (.ascribe written.formation body))
      (instantiatePosition position (.ascribe written.formation bodyValue)) :=
    bodyPath.lift (fun item => instantiatePosition position (.ascribe written.formation item))
      (fun inner => .single (.substitute scope cut (.ascribe written.formation inner)))
  obtain ⟨bodyRead, bodyAccepted, bodySame⟩ := ContextSteps.recheck betaPrefix (lambdaBeta_preserves registry) betaAccepted
  have betaPath := betaPrefix.trans (lambda_substituted_value_to_reading bodyReady bodyAccepted)
  have endPrefix : LambdaSteps registry (declaredEndpoint written lower upper side)
      (.ascribe (written.endpointFormation side) endValue) := by
    cases side
    · exact endPath.lift (ParameterRaw.ascribe (written.endpointFormation false))
        (fun move => .single (ContextStep.ascribe (written.endpointFormation false) move))
    · exact endPath.lift (ParameterRaw.ascribe (written.endpointFormation true))
        (fun move => .single (ContextStep.ascribe (written.endpointFormation true) move))
  obtain ⟨valueRead, valueAccepted, valueSame⟩ := ContextSteps.recheck endPrefix (lambdaBeta_preserves registry) endAccepted
  have reached := endPrefix.trans (.single (IntroductionStep.toLambda (ascribed_value_to_given endReady valueAccepted)))
  rw [← bodySame, ← betaSame] at betaPath
  rw [← valueSame, ← endSame] at reached
  exact ⟨betaPath, reached⟩

/-- With value witnesses in the enlarged lambda relation, both
principal Path targets join in that same relation. -/
theorem PathRootStep.join_lambda_root {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (first : PathRootStep source left) (second : PathRootStep source right)
    (accepted : ParameterElaborates registry source input) (values : LambdaPathEndpointValues registry source) :
    ReductionJoin (LambdaStep registry) left right := by
  cases first with
  | inferredBeta =>
    cases second
    exact ⟨_, .refl _, .refl _⟩
  | declaredBeta =>
    cases second with
    | declaredBeta => exact ⟨_, .refl _, .refl _⟩
    | endpoint _ _ _ _ _ _ atEnd =>
      have joined := lambda_declared_targets_to_reading values atEnd accepted
      exact ⟨suppliedReading input.inferredMember, joined.1, joined.2⟩
  | endpoint _ _ _ _ _ _ firstEnd =>
    cases second with
    | declaredBeta =>
      have joined := lambda_declared_targets_to_reading values firstEnd accepted
      exact ⟨suppliedReading input.inferredMember, joined.2, joined.1⟩
    | endpoint _ _ _ _ _ _ nextEnd =>
      exact ⟨suppliedReading input.inferredMember, (lambda_declared_targets_to_reading values firstEnd accepted).2,
        (lambda_declared_targets_to_reading values nextEnd accepted).2⟩

theorem PathRootStep.checked_lambda_join {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (principal : PathRootStep source left) (other : LambdaStep registry source right)
    (accepted : ParameterElaborates registry source input) (values : LambdaPathEndpointValues registry source) :
    ReductionJoin (LambdaStep registry) left right := by
  obtain ⟨operand, position, rfl⟩ := path_application_shape principal
  cases other with
  | root chosen =>
    rcases chosen with prior | beta
    · exact principal.join_lambda_root (path_application_root prior) accepted values
    · cases beta
  | application _ changed => exact principal.join_lambda_operand changed

namespace EndpointGeometry

open BoundSides (Dimension)
open NeutralSpines (DimensionCode)
open DependentPaths (Interval endpointPosition)

theorem at_both_in_empty_context {context : Presheaf.{0}} {scope : Telescope context count}
    (empty : ∀ {d}, context.At d → False) (position : WrittenPosition scope) (side : Bool) :
    Geometry.AtEndpoint position side := by
  apply (Geometry.atEndpoint_iff _ _).mpr
  apply Map.equal_of_apply_eq
  intro d site
  exact (empty site).elim

theorem not_both_at_site {context : Presheaf.{0}} {scope : Telescope context count}
    {position : WrittenPosition scope} (site : context.At d)
    (atZero : Geometry.AtEndpoint position false) (atOne : Geometry.AtEndpoint position true) : False := by
  have same := ((Geometry.atEndpoint_iff _ _).mp atZero).symm.trans ((Geometry.atEndpoint_iff _ _).mp atOne)
  have point := congrArg (fun map : Map context Interval => map.apply site) same
  have observed := congrArg (fun (value : Interval.At d) =>
    (DimensionCode.fromInterval.apply value).val.erase.eval (fun _ => false)) point
  change (DimensionCode.ofExpression (.bottom : Dimension d)).val.erase.eval (fun _ => false) =
    (DimensionCode.ofExpression (.top : Dimension d)).val.erase.eval (fun _ => false) at observed
  rw [DimensionCode.ofExpression_eval, DimensionCode.ofExpression_eval] at observed
  exact Bool.noConfusion observed

end EndpointGeometry

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
