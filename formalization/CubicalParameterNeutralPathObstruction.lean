import CubicalParameterSuppliedEliminators
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NeutralPathObstruction

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient endpointSite endpointPosition siteMap applyHead evaluationSite)
open MixedSubstitution (Code)
open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)
open ParameterRaw (LambdaStep LambdaSteps)
open PathConfluenceObstruction (registry eqIso coerce_eq convert_section_heq classicalBoundary)

private abbrev scope := Telescope.empty terminal

private def position : WrittenPosition scope := .reflect scope (endpointPosition terminal false)

private abbrev sampleLine : Ambient terminal := fibrantNat.reindex (forgetDimension terminal)

private def sample : Section sampleLine :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def sampleForm : Derivation _ sampleLine := .given sampleLine
private def formedPath := DependentPaths.formPath sampleForm (DependentPaths.computedEndpoints sample)
private def suppliedPath : ParameterRaw scope := .given formedPath (DependentPaths.abstract sample)

private def neutral : ParameterRaw scope := .pathApply suppliedPath position

private def neutralTyped : Typed scope :=
  let line := DependentPaths.line (DependentPaths.computedEndpoints sample)
  .given (.pull sampleForm (evaluationSite line position.interpret))
    (applyHead line (DependentPaths.abstract sample) position.interpret)

private theorem neutral_read : ParameterElaborates registry neutral neutralTyped :=
  .pathApply position (.given formedPath (DependentPaths.abstract sample)) rfl

private abbrev ambient : Ambient terminal := neutralTyped.type.reindex (forgetDimension terminal)
private def formed : Derivation _ ambient := .pull neutralTyped.checked.derivation.formation (forgetDimension terminal)
private def body : Section ambient := neutralTyped.checked.member.pull (forgetDimension terminal)
private def suppliedBody : ParameterRaw (.dimension scope) := .given formed body
private noncomputable def written : WrittenPathAbstraction terminal := ⟨ambient, formed, classicalBoundary ambient⟩

private theorem endpoint_type (side : Bool) : neutralTyped.type = written.endpointType side := by
  symm
  change (neutralTyped.type.reindex (forgetDimension terminal)).reindex (endpointSite terminal side) = neutralTyped.type
  rw [neutralTyped.type.reindex_compose]
  have square : (endpointSite terminal side).thenMap (forgetDimension terminal) = Map.identityMap terminal :=
    Map.equal_of_apply_eq fun _ => rfl
  rw [square, neutralTyped.type.reindex_identity]

private noncomputable def checkedEnd (side : Bool) : TypedAt scope (written.endpointType side) :=
  ⟨convert (eqIso (endpoint_type side)) neutralTyped.checked.member,
    .convert (written.endpointFormation side) _ neutralTyped.checked.derivation⟩

private def checkedBody : TypedAt (.dimension scope) ambient :=
  ⟨convert (FibrantIso.identity ambient) body, .convert formed _ (.supplied formed body)⟩

private theorem boundary_matches :
    written.boundary.test checkedBody.member (written.endpoints (checkedEnd false).member (checkedEnd true).member) =
      true := by
  apply (written.boundary.exact _ _).mpr
  intro side
  apply Map.equal_of_apply_eq
  intro d site
  cases side with
  | false =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_type false) neutralTyped.checked.member site).symm
    rfl
  | true =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_type true) neutralTyped.checked.member site).symm
    rfl

noncomputable def source : ParameterRaw scope :=
  .pathApply (.pathAbstractAt written neutral neutral suppliedBody) position

private theorem accepted : ∃ input, source.infer registry = some input := by
  let abstraction := Typed.pathAbstractAt written (checkedEnd false) (checkedEnd true) checkedBody boundary_matches
  have assembled : ParameterElaborates registry (.pathAbstractAt written neutral neutral suppliedBody) abstraction :=
    .pathAbstractAt written neutral_read neutral_read (.given formed body)
      (coerce_eq neutralTyped (written.endpointFormation false) (endpoint_type false))
      (coerce_eq neutralTyped (written.endpointFormation true) (endpoint_type true))
      (coerce_eq (.given (scope := .dimension scope) formed body) formed rfl) boundary_matches
  cases found : abstraction.pathApplyWritten position with
  | none =>
    have someResult : (abstraction.pathApplyWritten position).isSome := rfl
    rw [found] at someResult
    contradiction
  | some output =>
    exact ⟨output, (ParameterRaw.infer_iff _ _ _).mpr (.pathApply position assembled found)⟩

private def change : Map terminal (Russell.UATransport.intervalProduct terminal) := siteMap position.interpret

private def specialization : Code terminal (.dimension scope) change :=
  .dimension (Code.factor scope (Map.identityMap terminal)) position.interpret

def betaLeaf : ParameterRaw scope :=
  .given (.pull formed change) (checkedBody.member.pull change)

private def betaBranch : ParameterRaw scope := ParameterRaw.instantiatePosition position (.ascribe formed suppliedBody)

noncomputable def endpointBranch : ParameterRaw scope := .ascribe (written.endpointFormation false) neutral

private theorem beta_root : ParameterRaw.PathRootStep source betaBranch :=
  .declaredBeta written neutral neutral suppliedBody position

private theorem endpoint_root : ParameterRaw.PathRootStep source endpointBranch :=
  .endpoint written neutral neutral suppliedBody position false rfl

private theorem beta_discharge : LambdaSteps registry betaBranch betaLeaf := by
  let selection : ParameterSelectedArgument registry formed suppliedBody :=
    ⟨.given formed body, checkedBody, .given formed body, coerce_eq (.given formed body) formed rfl⟩
  exact .more
    (.substitute scope specialization (.root (.inl (.inl (.inl (.leaf (.ascribed formed body formed selection)))))))
    (.single (.root (.inl (.inl (.inl (.leaf (.given scope specialization formed checkedBody.member)))))))

private theorem given_terminal {ctx : Presheaf.{0}} {scope : Telescope ctx count} {type : Small ctx}
    (form : Derivation ctx type) (member : Section type) :
    ParameterRaw.Terminal (ParameterRaw.lambdaBetaRule registry) (.given (scope := scope) form member) := by
  intro _ step
  cases step with
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal <;> rename_i head <;> cases head
    · cases admin
    · cases introStep
    · cases beta

private theorem neutral_terminal : ParameterRaw.Terminal (ParameterRaw.lambdaBetaRule registry) neutral := by
  intro _ step
  cases step with
  | application _ inside => exact given_terminal _ _ _ inside
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal <;> rename_i head <;> cases head
    · cases admin
    · cases introStep
    · cases beta

private theorem endpoint_terminal : ParameterRaw.Terminal (ParameterRaw.lambdaBetaRule registry) endpointBranch := by
  intro _ step
  cases step with
  | ascribe _ inside => exact neutral_terminal _ inside
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal <;> rename_i head <;> cases head
    · cases admin
    · cases introStep with
      | ascribed _ _ shaped _ => cases shaped
    · cases beta

private def betaBranchShape {ctx : Presheaf.{0}} {scope : Telescope ctx count} : ParameterRaw scope → Bool
  | .substitute .. | .given .. => true
  | _ => false

private theorem beta_shape_step {ctx : Presheaf.{0}} {scope : Telescope ctx count} {first next : ParameterRaw scope}
    (step : LambdaStep registry first next) (shape : betaBranchShape first = true) :
    betaBranchShape next = true := by
  cases step with
  | root move =>
    rcases move with (((principal | admin) | introStep) | beta)
    · cases principal with
      | ordinary head => cases head <;> cases shape
      | path head => cases head <;> cases shape
      | glue head => cases head <;> cases shape
      | russell head => cases head <;> cases shape
      | kan head => cases shape
      | leaf head => cases head <;> rfl
    · cases admin <;> cases shape
    · cases introStep <;> cases shape
    · cases beta <;> cases shape
  | substitute => rfl
  | _ => cases shape

private theorem beta_shape_path {ctx : Presheaf.{0}} {scope : Telescope ctx count} {first next : ParameterRaw scope}
    (steps : LambdaSteps registry first next) (shape : betaBranchShape first = true) :
    betaBranchShape next = true := by
  induction steps with
  | refl => exact shape
  | more step _ ih => exact ih (beta_shape_step step shape)

private theorem endpoints_do_not_join : ¬ ReductionJoin (LambdaStep registry) betaBranch endpointBranch := by
  rintro ⟨common, fromLeft, fromRight⟩
  have final := ReductionPath.eq_of_normal endpoint_terminal fromRight
  subst common
  have shape := beta_shape_path fromLeft rfl
  cases shape

/-- The registry transports the identity along actual equality of types.
Its literal forward and backward maps compose to the chosen direct map. -/
theorem registry_composes : registry.Composes := by
  classical
  intro ctx first middle after source tip target left right selectedLeft selectedRight
  change (if same : first = middle then some (eqIso same) else none) = some left at selectedLeft
  split at selectedLeft
  · rename_i same
    subst middle
    cases Option.some.inj selectedLeft
    change (if same : first = after then some (eqIso same) else none) = some right at selectedRight
    split at selectedRight
    · rename_i same
      subst after
      cases Option.some.inj selectedRight
      change (if same : first = first then some (eqIso same) else none) = some _
      rw [dite_eq_left rfl]
      rfl
    · contradiction
  · contradiction

/-- At the literal outer endpoint the two Path root contractions
have no common reduct even under all compatible lambda-level rules. -/
theorem path_peaks_fail : ¬ParameterRaw.LambdaPathPeaksJoin registry := by
  intro joins
  obtain ⟨_, read⟩ := accepted
  exact endpoints_do_not_join (joins (ParameterRaw.infer_sound read) beta_root endpoint_root)

theorem checked_nonconfluent :
    ¬ParameterRaw.CheckedConfluent registry (ParameterRaw.lambdaBetaRule registry) := by
  intro confluent
  obtain ⟨_, readable⟩ := accepted
  exact endpoints_do_not_join (confluent (ParameterRaw.infer_sound readable)
    (.single (.root (.inl (.inl (.inl (.path beta_root))))))
    (.single (.root (.inl (.inl (.inl (.path endpoint_root)))))))

theorem endpoint_values_fail : ¬ ParameterRaw.AcceptedLambdaEndpointValues registry :=
  fun values => checked_nonconfluent (ParameterRaw.lambda_confluent_of_endpoint_values registry_composes values)

/-- Both resulting terminal terms still recheck at the identical
inferred type, section and formation. -/
theorem literal_terminal_obstruction :
    ∃ input left right,
      source.infer registry = some input ∧ LambdaSteps registry source left ∧ LambdaSteps registry source right ∧
      ParameterRaw.Terminal (ParameterRaw.lambdaBetaRule registry) left ∧
      ParameterRaw.Terminal (ParameterRaw.lambdaBetaRule registry) right ∧ left ≠ right ∧
      ∃ leftRead rightRead, left.infer registry = some leftRead ∧ right.infer registry = some rightRead ∧
        leftRead.inferredMember = rightRead.inferredMember := by
  obtain ⟨input, readable⟩ := accepted
  have leftPath : LambdaSteps registry source betaLeaf :=
    .more (.root (.inl (.inl (.inl (.path beta_root))))) beta_discharge
  have rightPath : LambdaSteps registry source endpointBranch :=
    .single (.root (.inl (.inl (.inl (.path endpoint_root)))))
  obtain ⟨left, leftRead, sameLeft⟩ :=
    ParameterRaw.ContextSteps.recheck leftPath (ParameterRaw.lambdaBeta_preserves registry) readable
  obtain ⟨right, rightRead, sameRight⟩ :=
    ParameterRaw.ContextSteps.recheck rightPath (ParameterRaw.lambdaBeta_preserves registry) readable
  refine ⟨input, betaLeaf, endpointBranch, readable, leftPath, rightPath, given_terminal _ _, endpoint_terminal, ?_,
    left, right, leftRead, rightRead, sameLeft.symm.trans sameRight⟩
  intro same
  cases same

/-- The supplied-Path application now contracts inside the endpoint
ascription. The repaired endpoint branch reaches the original beta
leaf exactly. The smaller relation's obstruction remains valid. -/
theorem branches_join_with_supplied_eliminators :
    ∃ input, source.infer registry = some input ∧
      ParameterRaw.SuppliedEliminatorSteps registry source betaLeaf ∧
      ParameterRaw.SuppliedEliminatorSteps registry source endpointBranch ∧
      ParameterRaw.SuppliedEliminatorSteps registry endpointBranch betaLeaf ∧
      ParameterRaw.Terminal (ParameterRaw.suppliedEliminatorRule registry) betaLeaf := by
  obtain ⟨input, readable⟩ := accepted
  have leftPath : LambdaSteps registry source betaLeaf :=
    .more (.root (.inl (.inl (.inl (.path beta_root))))) beta_discharge
  have rightPath : LambdaSteps registry source endpointBranch :=
    .single (.root (.inl (.inl (.inl (.path endpoint_root)))))
  have leftExtended := ParameterRaw.LambdaSteps.toSuppliedEliminators leftPath
  have rightExtended := ParameterRaw.LambdaSteps.toSuppliedEliminators rightPath
  have preserved : ParameterRaw.CheckPreserving (ParameterRaw.suppliedEliminatorRule registry) registry :=
    ParameterRaw.suppliedEliminator_preserves registry
  obtain ⟨left, leftRead, sameLeft⟩ := ParameterRaw.ContextSteps.recheck leftExtended preserved readable
  obtain ⟨right, rightRead, sameRight⟩ := ParameterRaw.ContextSteps.recheck rightExtended preserved readable
  let supplied := ParameterRaw.suppliedReading (scope := scope) neutralTyped.inferredMember
  have inside : ParameterRaw.SuppliedEliminatorStep registry neutral supplied :=
    .root (.inr (.computed rfl neutral_read))
  have under : ParameterRaw.SuppliedEliminatorStep registry endpointBranch
      (.ascribe (written.endpointFormation false) supplied) :=
    .ascribe (written.endpointFormation false) inside
  obtain ⟨middle, middleRead, sameMiddle⟩ := ParameterRaw.ContextStep.recheck under preserved rightRead
  have suppliedLeaf : supplied.IsLeaf := True.intro
  have discharge := ParameterRaw.LambdaStep.toSuppliedEliminators
    (ParameterRaw.IntroductionStep.toLambda
      (ParameterRaw.AdministrativeStep.introduction (ParameterRaw.ascription_reduces_to_leaf suppliedLeaf middleRead)))
  have toLeaf : betaLeaf.infer registry =
      some (Typed.given (.pull formed change) (checkedBody.member.pull change)) := rfl
  rw [Option.some.inj (leftRead.symm.trans toLeaf)] at sameLeft
  have sameTarget : betaLeaf = ParameterRaw.suppliedReading middle.inferredMember :=
    congrArg (ParameterRaw.suppliedReading (scope := scope)) (sameLeft.symm.trans (sameRight.trans sameMiddle))
  have joins : ParameterRaw.SuppliedEliminatorSteps registry endpointBranch betaLeaf := by
    rw [sameTarget]
    exact .more under (.single discharge)
  refine ⟨input, readable, leftExtended, rightExtended, joins, ?_⟩
  intro _ step
  cases step with
  | root root =>
    rcases root with old | new
    · exact given_terminal _ _ _ (.root old)
    · cases new with
      | computed shaped _ => cases shaped

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NeutralPathObstruction
