import CubicalRawPathMixedBeta
import CubicalParameterDecoratedPathEta
import CubicalParameterIdentityComparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PathEta

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient Endpoints line pathType formPath scopedPosition endpointSite endpointPosition
  evaluationSite applyHead openCanonical)
open MixedSubstitution (Code dimComponent)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
variable {ends : Endpoints ambient}

def fresh (scope : Telescope context count) : Dimension (Telescope.dimension scope).dimensionCount :=
  .literal ⟨0, Nat.succ_pos _⟩ true

private theorem scoped_fresh (scope : Telescope context count) :
    scopedPosition (.dimension scope) (fresh scope) = dimComponent context := by
  apply Map.equal_of_apply_eq
  intro d site
  exact ReflectedTelescope.DimensionCode.denote_reflect site.2

private abbrev weaken (context : Presheaf.{0}) := forgetDimension context
private abbrev rebuilt (form : Derivation _ ambient) := form.rebuild (Map.identityMap (intervalProduct context))

private abbrev openedLine (form : Derivation _ ambient) (ends : Endpoints ambient) :=
  (Comparison.pathShape (line ends) (weaken context)).path (rebuilt form).comparison.map (rebuilt form).comparison.lift

private abbrev bodySite (form : Derivation _ ambient) (ends : Endpoints ambient) :=
  evaluationSite (openedLine form ends) (dimComponent context)

private theorem bodySite_identity (form : Derivation _ ambient) (ends : Endpoints ambient) :
    bodySite form ends = Map.identityMap (intervalProduct context) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨parameter, position⟩
  induction position using Quot.ind with
  | mk written =>
    change (intervalProduct context).restrict (DependentPaths.genericSite context parameter)
      (FibreAxes.specialize (written 0)) = (parameter, Quot.mk _ written)
    exact (DependentPaths.generic_specialize context parameter (written 0)).trans
      (congrArg (fun coordinate => (parameter, coordinate)) (Quot.sound fun index value => by
        have unique : index = 0 := Subsingleton.elim _ _
        subst index
        rfl))

/-- The exact ambient formation synthesized by the actual widened Path application. -/
def bodyFormation (form : Derivation _ ambient) (ends : Endpoints ambient) :=
  Derivation.pull (rebuilt form).tree (bodySite form ends)

private def bodyBeforeRetag (form : Derivation _ ambient) (ends : Endpoints ambient) :
    Comparison ((rebuilt form).value.reindex (bodySite form ends)) ambient (bodySite form ends) :=
  let selected := Comparison.canonical (rebuilt form).value (bodySite form ends)
  let parent := (rebuilt form).comparison
  ⟨selected.map.thenFamily parent.map, selected.lift.thenLift parent.lift,
    FamilyMap.Preserves.thenFamily selected.preserves parent.preserves⟩

private def bodyComparison (form : Derivation _ ambient) (ends : Endpoints ambient) :
    Comparison ((rebuilt form).value.reindex (bodySite form ends)) ambient (Map.identityMap (intervalProduct context)) :=
  cast (congrArg (Comparison ((rebuilt form).value.reindex (bodySite form ends)) ambient) (bodySite_identity form ends))
    (bodyBeforeRetag form ends)

/-- The canonical ambient comparison for the written η body's ascription. -/
def bodyIso (form : Derivation _ ambient) (ends : Endpoints ambient) := (bodyComparison form ends).identityIso

private abbrev openedPath (form : Derivation _ ambient) (path : Section (pathType ends)) :=
  path.rebuilt (formPath form ends) (weaken context)

private abbrev applied (form : Derivation _ ambient) (path : Section (pathType ends)) :=
  applyHead (openedLine form ends) (openedPath form path) (dimComponent context)

private theorem comparison_retag_apply {X Y : Presheaf.{0}} {A : Small Y} {B : Small X}
    {first next : Map X Y} (equal : first = next) (comparison : Comparison B A first) (value : B.family.total.At d) :
    (cast (congrArg (Comparison B A) equal) comparison).map.value.apply value = comparison.map.value.apply value := by
  subst next
  rfl

private theorem evaluate_opened (form : Derivation _ ambient) (path : Section (pathType ends))
    (site : (intervalProduct context).At d) (position : DependentPaths.Interval.At d) :
    (rebuilt form).comparison.map.value.apply (DependentPaths.evaluate ((openedPath form path).member.apply site).2 position) =
      DependentPaths.evaluate (path.member.apply site.1).2 position := by
  let comparison := (rebuilt form).comparison
  have related := Section.recover_value (comparison.path (line ends) (weaken context)) (path.along (weaken context)) site
  induction position using Quot.ind with
  | mk written =>
    exact (comparison.path_evaluate (line ends) (weaken context) ((openedPath form path).member.apply site) (written 0)).symm.trans
      (congrArg (fun value : (line ends).displayed.total.At d => value.2.evaluate (written 0)) related)

theorem bodyIso_reads (form : Derivation _ ambient) (path : Section (pathType ends)) :
    convert (bodyIso form ends) (applied form path) = openCanonical path := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  change (bodyComparison form ends).map.value.apply ((applied form path).member.apply site) =
    DependentPaths.evaluate (path.member.apply site.1).2 site.2
  exact (comparison_retag_apply (bodySite_identity form ends) (bodyBeforeRetag form ends) _).trans
    ((congrArg (rebuilt form).comparison.map.value.apply
      (DependentPaths.applyHead_value (openedLine form ends) (openedPath form path) (dimComponent context) site)).trans
        (evaluate_opened form path site site.2))

private theorem endpoint_selects (scope : Telescope context count) (form : Derivation _ ambient)
    (path : Section (pathType ends)) (side : Bool) :
    (Typed.given (scope := scope) (formPath form ends) path).pathApply (endpointExpression side) =
      some (Typed.given (.pull form (endpointSite context side)) (ends side)) := by
  change Typed.readPathHead scope (endpointExpression side) (formPath form ends) path = _
  rw [← Typed.readPathAt_scoped, EndpointArgument.scoped scope (fun _ _ => rfl)]
  have equal := DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side)
  have reading := pulledMember_eq form equal (applyHead (line ends) path (endpointPosition context side)) (ends side)
    (fun site => DependentPaths.applyHead_endpoint (line ends) path side site)
  exact congrArg (fun observed => some (InferredMember.restore observed scope)) reading

private theorem body_selects (scope : Telescope context count) (form : Derivation _ ambient) (path : Section (pathType ends)) :
    (Typed.substitute (.dimension scope) (Code.factor scope (weaken context))
      (Typed.given (scope := scope) (formPath form ends) path)).pathApply (fresh scope) =
        some (Typed.given (bodyFormation form ends) (applied form path)) := by
  let target := Telescope.dimension scope
  let rebuiltPath := (formPath form ends).rebuild (weaken context)
  let moved : Section rebuiltPath.value :=
    (path.pull (weaken context)).rebuilt (.pull (formPath form ends) (weaken context)) (Map.identityMap _)
  change Typed.readPathHead target (fresh scope) rebuiltPath.tree moved = _
  exact (Typed.readPathAt_scoped target (fresh scope) rebuiltPath.tree moved).symm.trans
    ((congrArg (fun position => Typed.readPathAt target position rebuiltPath.tree moved) (scoped_fresh scope)).trans
      (congrArg (Typed.readPathAt target (dimComponent context) rebuiltPath.tree)
        (PathAfterSubstitution.rebuild_pulled_path form (line ends) (weaken context) path)))

private def openedBody (scope : Telescope context count) (term : Raw scope) : Raw (.dimension scope) :=
  .pathApply (.substitute (.dimension scope) (Code.factor scope (weaken context)) term) (fresh scope)

/-- An actual source η expansion. Both endpoints apply the original term and the body
applies its written weakening to the last dimension. -/
def expansion (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient) (term : Raw scope) : Raw scope :=
  .pathAbstractAt ⟨ambient, form, boundary⟩ (.pathApply term (endpointExpression false))
    (.pathApply term (endpointExpression true)) (openedBody scope term)

/-- The three exact conversion queries issued by the written expansion. -/
structure Queries (registry : Conversions) (form : Derivation _ ambient) (ends : Endpoints ambient) : Prop where
  endpoint : ∀ side, registry.query (.pull form (endpointSite context side)) (.pull form (endpointSite context side)) =
    some (FibrantIso.identity (ambient.reindex (endpointSite context side)))
  body : registry.query (bodyFormation form ends) form = some (bodyIso form ends)

private def convertAt {source : Typed scope} {type : Small context} (form : Derivation context type)
    (iso : FibrantIso source.type type) : TypedAt scope type :=
  ⟨convert iso source.checked.member, .convert form iso source.checked.derivation⟩

private theorem convertAt_selected {source : Typed scope} {type : Small context} (form : Derivation context type)
    (registry : Conversions) (iso : FibrantIso source.type type)
    (selected : registry.query source.checked.derivation.formation form = some iso) :
    source.coerceTo registry form = some (convertAt form iso) :=
  (source.coerceTo_exact registry form _).mpr ⟨iso, selected, rfl⟩

private def pullObservation {target : Presheaf.{0}} (change : Map target context) (seen : InferredMember context) :
    InferredMember target := ⟨_, seen.member.pull change, .pull seen.formation change⟩

private theorem eta_read (form : Derivation _ ambient) (path : Section (pathType ends))
    {reconstructedEnds : Endpoints ambient} {reconstructedBody : Section ambient}
    (endsEq : reconstructedEnds = ends) (bodyEq : reconstructedBody = openCanonical path)
    (fit : DependentPaths.BoundaryMatches reconstructedBody reconstructedEnds) :
    InferredMember.mk (pathType reconstructedEnds) (DependentPaths.abstractAt reconstructedBody reconstructedEnds fit)
      (formPath form reconstructedEnds) = ⟨pathType ends, path, formPath form ends⟩ := by
  subst reconstructedEnds
  subst reconstructedBody
  exact congrArg (fun value => InferredMember.mk (pathType ends) value (formPath form ends)) (DependentPaths.abstractAt_eta path)

/-- Check an actual source η expansion at a canonical visible Path. Each of its three
premises is an application of the original written term. -/
theorem recheck {registry : Conversions} (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient)
    (queries : Queries registry form ends) {term : Raw scope} {input : Typed scope}
    (accepted : Elaborates registry term input) (path : Section (pathType ends))
    (observed : input.inferredMember = ⟨pathType ends, path, formPath form ends⟩) :
    ∃ result, Elaborates registry (expansion form boundary term) result ∧ result.inferredMember = input.inferredMember := by
  let written : WrittenPathAbstraction context := ⟨ambient, form, boundary⟩
  let endpointValue (side : Bool) : Typed scope := .given (written.endpointFormation side) (ends side)
  have endRead (side : Bool) : Elaborates registry (.pathApply term (endpointExpression side)) (endpointValue side) := by
    refine .pathApply _ accepted ?_
    exact (congrArg (fun seen => (InferredMember.restore seen scope).pathApply (endpointExpression side)) observed).trans
      (endpoint_selects scope form path side)
  let extended := Telescope.dimension scope
  let weakenCode := Code.factor scope (weaken context)
  let bodyValue : Typed extended := .given (bodyFormation form ends) (applied form path)
  have bodyRead : Elaborates registry (openedBody scope term) bodyValue := by
    refine .pathApply _ (.substitute extended weakenCode accepted) ?_
    have moved := congrArg (pullObservation (weaken context)) observed
    exact (congrArg (fun seen => (InferredMember.restore seen extended).pathApply (fresh scope)) moved).trans
      (body_selects scope form path)
  let endChecked (side : Bool) : TypedAt scope (written.endpointType side) :=
    convertAt (source := endpointValue side) (written.endpointFormation side) (FibrantIso.identity _)
  have endFits (side : Bool) : (endpointValue side).coerceTo registry (written.endpointFormation side) = some (endChecked side) :=
    convertAt_selected (written.endpointFormation side) registry _ (queries.endpoint side)
  let bodyChecked : TypedAt extended ambient := convertAt (source := bodyValue) form (bodyIso form ends)
  have bodyFits : bodyValue.coerceTo registry form = some bodyChecked := convertAt_selected form registry _ queries.body
  have bodyEq : bodyChecked.member = openCanonical path := bodyIso_reads form path
  have endsEq : written.endpoints (endChecked false).member (endChecked true).member = ends := by
    funext side
    cases side <;> exact section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
  have good : DependentPaths.BoundaryMatches bodyChecked.member
      (written.endpoints (endChecked false).member (endChecked true).member) := by
    rw [bodyEq, endsEq]
    exact DependentPaths.openCanonical_boundary path
  let checked := (boundary.exact _ _).mpr good
  exact ⟨_, .pathAbstractAt written (endRead false) (endRead true) bodyRead (endFits false) (endFits true) bodyFits checked,
    (eta_read form path endsEq bodyEq ((boundary.exact _ _).mp checked)).trans observed.symm⟩

/-- The independent original and expanded source derivations agree on their complete observation. -/
theorem readings_eq {registry : Conversions} (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient)
    (queries : Queries registry form ends) {term : Raw scope} {input output : Typed scope}
    (accepted : Elaborates registry term input) (expanded : Elaborates registry (expansion form boundary term) output)
    (path : Section (pathType ends)) (observed : input.inferredMember = ⟨pathType ends, path, formPath form ends⟩) :
    output.inferredMember = input.inferredMember := by
  obtain ⟨result, built, same⟩ := recheck form boundary queries accepted path observed
  rw [expanded.unique built]
  exact same

/-- Actual mixed cuts recheck both sides and preserve their exact common observation. -/
theorem recheck_mixed {registry : Conversions} (form : Derivation _ ambient) (boundary : DependentPaths.BoundaryCheck ambient)
    (queries : Queries registry form ends) {term : Raw scope} {input : Typed scope}
    (accepted : Elaborates registry term input) (path : Section (pathType ends))
    (observed : input.inferredMember = ⟨pathType ends, path, formPath form ends⟩) {target : Presheaf.{0}}
    (targetScope : Telescope target targetCount) {change : Map target context} (written : Code target scope change) :
    ∃ left right, Elaborates registry (.substitute targetScope written (expansion form boundary term)) left ∧
      Elaborates registry (.substitute targetScope written term) right ∧ left.inferredMember = right.inferredMember := by
  obtain ⟨result, built, same⟩ := recheck form boundary queries accepted path observed
  exact ⟨_, _, .substitute targetScope written built, .substitute targetScope written accepted,
    congrArg (pullObservation change) same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PathEta
