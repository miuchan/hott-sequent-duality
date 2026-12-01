import CubicalParameterPathConfluenceObstruction
import CubicalParameterIntroductionReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal fibrantNat)
open DependentPaths (Ambient endpointSite endpointPosition siteMap)
open MixedSubstitution (Code)

namespace PathIntroductionObstruction

open PathConfluenceObstruction (registry eqIso classicalBoundary coerce_eq convert_section_heq)

private abbrev scope := Telescope.empty terminal
private abbrev domain := fibrantNat
private def codomain : Small domain.family.total :=
  fibrantNat.reindex domain.family.projection

private def domainForm : Derivation terminal domain := .given domain
private def codomainForm : Derivation domain.family.total codomain := .given codomain

private def lambdaBody : Section codomain :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private abbrev functionType := domain.pi codomain
private def functionValue : Section functionType := DependentPiSigma.lambda lambdaBody

private abbrev ambient : Ambient terminal := functionType.reindex (forgetDimension terminal)
private def formed : Derivation _ ambient :=
  .pull (.pi domainForm codomainForm) (forgetDimension terminal)

private def body : Section ambient := functionValue.pull (forgetDimension terminal)
private noncomputable def written : WrittenPathAbstraction terminal :=
  ⟨ambient, formed, classicalBoundary ambient⟩

private def lower : ParameterRaw scope :=
  .lambda domainForm (.given codomainForm lambdaBody)

private def reading : Typed scope :=
  .lambda domainForm (.given codomainForm lambdaBody)


private theorem endpoint_eq (side : Bool) : functionType = written.endpointType side := by
  symm
  change (functionType.reindex (forgetDimension terminal)).reindex (endpointSite terminal side) = functionType
  rw [functionType.reindex_compose]
  have valid : (endpointSite terminal side).thenMap (forgetDimension terminal) = Map.identityMap terminal :=
    Map.equal_of_apply_eq fun _ => rfl
  rw [valid, functionType.reindex_identity]

private noncomputable def checkedEnd (side : Bool) : TypedAt scope (written.endpointType side) :=
  ⟨convert (eqIso (endpoint_eq side)) functionValue,
    .convert (written.endpointFormation side) _ reading.checked.derivation⟩

private def checkedBody : TypedAt (.dimension scope) ambient :=
  ⟨convert (FibrantIso.identity ambient) body, .convert formed _ (.supplied formed body)⟩

private theorem boundaries_match : written.boundary.test checkedBody.member
    (written.endpoints (checkedEnd false).member (checkedEnd true).member) = true := by
  apply (written.boundary.exact _ _).mpr
  intro side
  apply Map.equal_of_apply_eq
  intro d site
  cases side with
  | false =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_eq false) functionValue site).symm
    rfl
  | true =>
    apply eq_of_heq
    refine HEq.trans ?_ (convert_section_heq (endpoint_eq true) functionValue site).symm
    rfl

private def position : WrittenPosition scope := WrittenPosition.reflect scope (endpointPosition terminal false)
private def givenBody : ParameterRaw (.dimension scope) := .given formed body
private noncomputable def redex : ParameterRaw scope := .pathApply (.pathAbstractAt written lower lower givenBody) position

theorem actual_acceptance :
    ∃ checked, redex.infer registry = some checked := by
  let found := Typed.pathAbstractAt written (checkedEnd false) (checkedEnd true) checkedBody boundaries_match
  have introPath : ParameterElaborates registry (.pathAbstractAt written lower lower givenBody) found :=
    .pathAbstractAt written (.lambda domainForm (.given codomainForm lambdaBody))
      (.lambda domainForm (.given codomainForm lambdaBody)) (.given formed body)
      (coerce_eq reading (written.endpointFormation false) (endpoint_eq false))
      (coerce_eq reading (written.endpointFormation true) (endpoint_eq true))
      (coerce_eq (.given (scope := .dimension scope) formed body) formed rfl) boundaries_match
  cases read : found.pathApplyWritten position with
  | none => have yes : (found.pathApplyWritten position).isSome := rfl
            rw [read] at yes
            cases yes
  | some result => exact ⟨result, (ParameterRaw.infer_iff _ _ _).mpr (.pathApply position introPath read)⟩


private def change : Map terminal (Russell.UATransport.intervalProduct terminal) := siteMap position.interpret

private def specialization : Code terminal (Telescope.dimension scope) change :=
  .dimension (Code.factor scope (Map.identityMap terminal)) position.interpret

private def fromBeta : ParameterRaw scope :=
  .given (.pull formed change) (checkedBody.member.pull change)

private noncomputable def fromEndpoint : ParameterRaw scope := .ascribe (written.endpointFormation false) lower

private theorem beta_path : ParameterRaw.AdministrativeSteps registry redex fromBeta := by
  let picked : ParameterSelectedArgument registry formed givenBody :=
    ⟨.given formed body, checkedBody, .given formed body, coerce_eq (.given formed body) formed rfl⟩
  exact .more (.root (.inl (.path (.declaredBeta written lower lower givenBody position))))
    (.more (.substitute scope specialization (.root (.inl (.leaf (.ascribed formed body formed picked)))))
      (.single (.root (.inl (.leaf (.given scope specialization formed checkedBody.member))))))

private theorem endpoint_path : ParameterRaw.AdministrativeSteps registry redex fromEndpoint :=
  .single (.root (.inl (.path (.endpoint written lower lower givenBody position false rfl))))


private theorem introduction_terminal : ParameterRaw.Terminal (ParameterRaw.administrativeRule registry) lower := by
  intro _ step
  cases step with
  | lambda _ bodyStep => exact ParameterRaw.administrative_given_terminal registry _ _ _ bodyStep
  | root head =>
    change ParameterRaw.PrincipalStep registry _ _ ∨ ParameterRaw.AdministrativeRootStep registry _ _ at head
    rcases head with principal | admin
    · cases principal <;> rename_i move <;> cases move
    · cases admin

private theorem endpoint_terminal :
    ParameterRaw.Terminal (ParameterRaw.administrativeRule registry) fromEndpoint := by
  intro _ step
  cases step with
  | ascribe _ moved => exact introduction_terminal _ moved
  | root head =>
    change ParameterRaw.PrincipalStep registry _ _ ∨ ParameterRaw.AdministrativeRootStep registry _ _ at head
    rcases head with principal | admin
    · cases principal <;> rename_i move <;> cases move
    · cases admin


private theorem distinct : fromBeta ≠ fromEndpoint := by
  intro same
  cases same

private theorem no_join :
    ¬ ∃ common, ParameterRaw.AdministrativeSteps registry fromBeta common ∧ ParameterRaw.AdministrativeSteps registry fromEndpoint common := by
  rintro ⟨common, fromLeft, fromRight⟩
  cases fromLeft with
  | refl =>
    cases fromRight with
    | more move _ => exact endpoint_terminal _ move
  | more move _ => exact ParameterRaw.administrative_given_terminal registry _ _ _ move

/-- The extended relation still has an accepted endpoint peak when
the selected endpoint is a normal lambda under its ascription. Both
terminal terms have the exact same inferred reading. -/
theorem accepted_nonconfluent :
    ∃ input left right,
      redex.infer registry = some input ∧
      ParameterRaw.AdministrativeSteps registry redex left ∧ ParameterRaw.AdministrativeSteps registry redex right ∧
      ParameterRaw.Terminal (ParameterRaw.administrativeRule registry) left ∧ ParameterRaw.Terminal (ParameterRaw.administrativeRule registry) right ∧
      left ≠ right ∧
      (¬ ∃ common, ParameterRaw.AdministrativeSteps registry left common ∧ ParameterRaw.AdministrativeSteps registry right common) ∧
      ∃ leftRead rightRead, left.infer registry = some leftRead ∧ right.infer registry = some rightRead ∧
        leftRead.inferredMember = rightRead.inferredMember := by
  obtain ⟨input, accepted⟩ := actual_acceptance
  obtain ⟨leftRead, leftAccepted, sameLeft⟩ := beta_path.recheck accepted
  obtain ⟨rightRead, rightAccepted, sameRight⟩ := endpoint_path.recheck accepted
  exact ⟨input, fromBeta, fromEndpoint, accepted, beta_path, endpoint_path,
    ParameterRaw.administrative_given_terminal registry _ _, endpoint_terminal, distinct, no_join,
    leftRead, rightRead, leftAccepted, rightAccepted, sameLeft.symm.trans sameRight⟩

/-- A checked ascription of an introduction repairs this particular
peak. Its common literal terminal term is the old beta leaf. -/
theorem branches_join_with_introductions :
    (∃ input, redex.infer registry = some input) ∧
      ParameterRaw.IntroductionSteps registry redex fromBeta ∧
      ParameterRaw.IntroductionSteps registry redex fromEndpoint ∧
      ParameterRaw.IntroductionStep registry fromEndpoint fromBeta ∧
      ParameterRaw.Terminal (ParameterRaw.introductionRule registry) fromBeta := by
  obtain ⟨input, accepted⟩ := actual_acceptance
  have betaExtended := ParameterRaw.AdministrativeSteps.introduction beta_path
  have endExtended := ParameterRaw.AdministrativeSteps.introduction endpoint_path
  obtain ⟨leftRead, leftAccepted, sameLeft⟩ := ParameterRaw.IntroductionSteps.recheck betaExtended accepted
  obtain ⟨rightRead, rightAccepted, sameRight⟩ := ParameterRaw.IntroductionSteps.recheck endExtended accepted
  have readBeta : fromBeta.infer registry =
      some (Typed.given (.pull formed change) (checkedBody.member.pull change)) := rfl
  rw [Option.some.inj (leftAccepted.symm.trans readBeta)] at sameLeft
  have sameTarget : fromBeta = ParameterRaw.suppliedReading rightRead.inferredMember :=
    congrArg (ParameterRaw.suppliedReading (scope := scope)) (sameLeft.symm.trans sameRight)
  have join : ParameterRaw.IntroductionStep registry fromEndpoint
      (ParameterRaw.suppliedReading rightRead.inferredMember) :=
    .root (.inr (ParameterRaw.ascribed_introduction_to_given rfl rightAccepted))
  exact ⟨⟨input, accepted⟩, betaExtended, endExtended, sameTarget.symm ▸ join,
    ParameterRaw.introduction_given_terminal registry _ _⟩

end PathIntroductionObstruction
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
