import CubicalParameterAdministrativeReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient endpointSite endpointPosition siteMap)
open MixedSubstitution (Code)

namespace PathConfluenceObstruction

private abbrev scope := Telescope.term (.empty terminal) fibrantNat
private abbrev context := fibrantNat.family.total
private abbrev varType := variableType scope 0
private abbrev ambient : Ambient context := varType.reindex (forgetDimension context)

private def formed : Derivation _ ambient := .pull (variableFormation scope 0) (forgetDimension context)

private def body : Section ambient := (variableSection scope 0).pull (forgetDimension context)

noncomputable def classicalBoundary {base : Presheaf.{0}} (line : Ambient base) :
    DependentPaths.BoundaryCheck line := by
  classical
  exact ⟨fun member ends => decide (DependentPaths.BoundaryMatches member ends),
    fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def written : WrittenPathAbstraction context := ⟨ambient, formed, classicalBoundary ambient⟩

def eqIso {ctx : Presheaf.{0}} {before after : Small ctx} (same : before = after) :
    FibrantIso before after := same ▸ FibrantIso.identity before

noncomputable def registry : Conversions where
  query {context} {before after} _ _ := by
    classical
    exact if same : before = after then some (eqIso same) else none

private theorem endpoint_eq (side : Bool) : varType = written.endpointType side := by
  symm
  change (varType.reindex (forgetDimension context)).reindex (endpointSite context side) = varType
  rw [varType.reindex_compose]
  have valid : (endpointSite context side).thenMap (forgetDimension context) = Map.identityMap context :=
    Map.equal_of_apply_eq fun _ => rfl
  rw [valid, varType.reindex_identity]

theorem coerce_eq {ctx : Presheaf.{0}} {scope : Telescope ctx n} {target : Small ctx}
    (term : Typed scope) (formed : Derivation ctx target) (same : term.type = target) :
    term.coerceTo registry formed = some
      ⟨convert (eqIso same) term.checked.member,
        .convert formed (eqIso same) term.checked.derivation⟩ := by
  classical
  unfold Typed.coerceTo registry
  dsimp only [Conversions.query]
  rw [dite_eq_left same]
  rfl

private noncomputable def checkedEnd (side : Bool) : TypedAt scope (written.endpointType side) :=
  ⟨convert (eqIso (endpoint_eq side)) (variableSection scope 0),
    .convert (written.endpointFormation side) _ (.variable scope 0)⟩

private def checkedBody : TypedAt (.dimension scope) ambient :=
  ⟨convert (FibrantIso.identity ambient) body, .convert formed _ (.supplied formed body)⟩

theorem convert_section_heq {ctx : Presheaf.{0}} {before after : Small ctx}
    (same : before = after) (term : Section before) (site : ctx.At d) :
    HEq ((convert (eqIso same) term).member.apply site) (term.member.apply site) := by
  cases same
  rfl

private theorem boundaries_match : written.boundary.test checkedBody.member
    (written.endpoints (checkedEnd false).member (checkedEnd true).member) = true := by
  apply (written.boundary.exact _ _).mpr
  intro side
  apply Map.equal_of_apply_eq
  intro d site
  cases side with
  | false =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_eq false) (variableSection scope 0) site).symm
    rfl
  | true =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_eq true) (variableSection scope 0) site).symm
    rfl

private def position : WrittenPosition scope := WrittenPosition.reflect scope (endpointPosition context false)
private def lower : ParameterRaw scope := .variable scope 0
private def givenBody : ParameterRaw (.dimension scope) := .given formed body
private noncomputable def redex : ParameterRaw scope := .pathApply (.pathAbstractAt written lower lower givenBody) position

theorem actual_acceptance :
    ∃ checked, redex.infer registry = some checked := by
  let found := Typed.pathAbstractAt written (checkedEnd false) (checkedEnd true) checkedBody boundaries_match
  have introPath : ParameterElaborates registry (.pathAbstractAt written lower lower givenBody) found :=
    .pathAbstractAt written (.variable scope 0) (.variable scope 0) (.given formed body)
      (coerce_eq (.reference scope 0) (written.endpointFormation false) (endpoint_eq false))
      (coerce_eq (.reference scope 0) (written.endpointFormation true) (endpoint_eq true))
      (coerce_eq (.given (scope := .dimension scope) formed body) formed rfl) boundaries_match
  cases read : found.pathApplyWritten position with
  | none => have yes : (found.pathApplyWritten position).isSome := rfl
            rw [read] at yes
            cases yes
  | some result => exact ⟨result, (ParameterRaw.infer_iff _ _ _).mpr (.pathApply position introPath read)⟩


private def change : Map context (Russell.UATransport.intervalProduct context) := siteMap position.interpret

private def specialization : Code context (Telescope.dimension scope) change :=
  .dimension (Code.factor scope (Map.identityMap context)) position.interpret

private def fromBeta : ParameterRaw scope :=
  .given (.pull formed change) (checkedBody.member.pull change)

private noncomputable def fromEndpoint : ParameterRaw scope := .ascribe (written.endpointFormation false) lower

private theorem beta_path : ParameterRaw.UnifiedSteps registry redex fromBeta := by
  let picked : ParameterSelectedArgument registry formed givenBody :=
    ⟨.given formed body, checkedBody, .given formed body, coerce_eq (.given formed body) formed rfl⟩
  exact .more (.root (.path (.declaredBeta written lower lower givenBody position)))
    (.more (.substitute scope specialization (.root (.leaf (.ascribed formed body formed picked))))
      (.single (.root (.leaf (.given scope specialization formed checkedBody.member)))))

private theorem endpoint_path : ParameterRaw.UnifiedSteps registry redex fromEndpoint :=
  .single (.root (.path (.endpoint written lower lower givenBody position false rfl)))

private theorem variable_terminal : ParameterRaw.UnifiedTerminal registry lower := by
  intro _ step
  cases step with
  | root head =>
    change ParameterRaw.PrincipalStep _ _ _ at head
    cases head <;> rename_i move <;> cases move

private theorem endpoint_terminal : ParameterRaw.UnifiedTerminal registry fromEndpoint := by
  intro _ step
  cases step with
  | ascribe _ moved => exact variable_terminal _ moved
  | root head =>
    change ParameterRaw.PrincipalStep _ _ _ at head
    cases head <;> rename_i move <;> cases move

private theorem distinct : fromBeta ≠ fromEndpoint := by
  intro same
  cases same

private theorem no_join :
    ¬ ∃ common, ParameterRaw.UnifiedSteps registry fromBeta common ∧ ParameterRaw.UnifiedSteps registry fromEndpoint common := by
  rintro ⟨common, fromLeft, fromRight⟩
  cases fromLeft with
  | refl =>
    cases fromRight with
    | more move _ => exact endpoint_terminal _ move
  | more move _ => exact ParameterRaw.given_terminal registry _ _ _ move

/-- An accepted zero-endpoint application has different terminal
    representatives after beta and the endpoint computation. Both
    readings agree, while literal compatible confluence fails. -/
theorem accepted_nonconfluent :
    ∃ input left right,
      redex.infer registry = some input ∧
      ParameterRaw.UnifiedSteps registry redex left ∧ ParameterRaw.UnifiedSteps registry redex right ∧
      ParameterRaw.UnifiedTerminal registry left ∧ ParameterRaw.UnifiedTerminal registry right ∧
      left ≠ right ∧
      (¬ ∃ common, ParameterRaw.UnifiedSteps registry left common ∧ ParameterRaw.UnifiedSteps registry right common) ∧
      ∃ leftRead rightRead, left.infer registry = some leftRead ∧ right.infer registry = some rightRead ∧
        leftRead.inferredMember = rightRead.inferredMember := by
  obtain ⟨input, accepted⟩ := actual_acceptance
  obtain ⟨leftRead, leftAccepted, sameLeft⟩ := beta_path.recheck accepted
  obtain ⟨rightRead, rightAccepted, sameRight⟩ := endpoint_path.recheck accepted
  exact ⟨input, fromBeta, fromEndpoint, accepted, beta_path, endpoint_path,
    ParameterRaw.given_terminal registry _ _, endpoint_terminal, distinct, no_join,
    leftRead, rightRead, leftAccepted, rightAccepted, sameLeft.symm.trans sameRight⟩

/-- The variable-ascription rule joins the two original reducts at
the same literal supplied `fromBeta` term. The original smaller
relation and its nonconfluence theorem are unchanged. -/
theorem branches_join_administratively :
    (∃ checked, redex.infer registry = some checked) ∧
      ParameterRaw.AdministrativeSteps registry redex fromBeta ∧
      ParameterRaw.AdministrativeSteps registry redex fromEndpoint ∧
      ParameterRaw.AdministrativeStep registry fromEndpoint fromBeta ∧
      ParameterRaw.Terminal (ParameterRaw.administrativeRule registry) fromBeta := by
  obtain ⟨input, accepted⟩ := actual_acceptance
  obtain ⟨leftRead, leftAccepted, sameLeft⟩ := beta_path.recheck accepted
  obtain ⟨rightRead, rightAccepted, sameRight⟩ := endpoint_path.recheck accepted
  let converted : Typed scope := ⟨_, checkedEnd false⟩
  have readEnd : fromEndpoint.infer registry = some converted :=
    (ParameterRaw.infer_iff _ _ _).mpr
      (.ascribe (written.endpointFormation false) (.variable scope 0)
        (coerce_eq (.reference scope 0) (written.endpointFormation false) (endpoint_eq false)))
  have readBeta : fromBeta.infer registry =
      some (Typed.given (.pull formed change) (checkedBody.member.pull change)) := rfl
  have leftExact := Option.some.inj (leftAccepted.symm.trans readBeta)
  have rightExact := Option.some.inj (rightAccepted.symm.trans readEnd)
  rw [leftExact] at sameLeft
  rw [rightExact] at sameRight
  have sameTarget : fromBeta = ParameterRaw.given (written.endpointFormation false) (checkedEnd false).member :=
    congrArg (fun seen : InferredMember context =>
      ParameterRaw.given (scope := scope) seen.formation seen.member) (sameLeft.symm.trans sameRight)
  let picked : ParameterSelectedArgument registry (written.endpointFormation false) lower :=
    ⟨.reference scope 0, checkedEnd false, .variable scope 0,
      coerce_eq (.reference scope 0) (written.endpointFormation false) (endpoint_eq false)⟩
  have join : ParameterRaw.AdministrativeStep registry fromEndpoint
      (.given (written.endpointFormation false) (checkedEnd false).member) :=
    .root (.inr (.ascribedVariable (written.endpointFormation false) 0 picked))
  refine ⟨⟨input, accepted⟩, ParameterRaw.UnifiedSteps.administrative beta_path,
    ParameterRaw.UnifiedSteps.administrative endpoint_path, ?_, ParameterRaw.administrative_given_terminal registry _ _⟩
  rw [sameTarget]
  exact join

end PathConfluenceObstruction
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
