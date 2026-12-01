import CubicalParameterDecoratedPath
import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open BoundSides (CubeSub)
open Russell.UATransport (intervalProduct)

namespace DependentPaths

open DependentPiSigma (Section section_eq_of_member)

variable {context : Presheaf.{0}} {ambient : Ambient context} {ends : Endpoints ambient}

private theorem evaluate_sameValue {a b : context.At d} {left : (line ends).Member a} {right : (line ends).Member b}
    (same : left.value = right.value) (position : Interval.At d) :
    evaluate left position = evaluate right position := by
  induction position using Quot.ind with
  | mk written =>
    exact congrArg (fun value => ambient.family.total.restrict value (FibreAxes.specialize (written 0))) same

/-- Open a section of the canonical Path type over the actual context
extended by its generic interval. Evaluation reads the stored line. -/
def openCanonical (path : Section (pathType ends)) : Section ambient where
  member :=
    { apply := fun point => evaluate (path.member.apply point.1).2 point.2
      natural := fun point sub => by
        have restrictValue := congrArg (fun member : (line ends).displayed.total.At _ => member.2.value)
          (path.member.natural point.1 sub)
        exact (evaluate_natural (path.member.apply point.1).2 point.2 sub).trans
          (evaluate_sameValue restrictValue _) }
  indexed point := (evaluate_index (path.member.apply point.1).2 point.2).trans
    (congrArg (fun value => (value, point.2)) (path.indexed point.1))

theorem openCanonical_boundary (path : Section (pathType ends)) :
    BoundaryMatches (openCanonical path) ends := by
  intro side
  apply Map.equal_of_apply_eq
  intro d site
  have compared := endpoint_beta path side
  have source : (computedEndpoints (openCanonical path) side).member.apply site =
      (application path (endpointPosition context side)).member.apply site := rfl
  exact source.trans (congrArg (fun member => member.apply site) compared)

private theorem weaken_lift_generic_specialize (d : Nat) :
    (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (FibreAxes.specialize (.literal 0 true)) =
      (CubeSub.identity : CubeSub (d+1) (d+1)) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- At the generic point, reopening reads the original stored member
of the line, even though evaluation first weakens the base parameter. -/
theorem openCanonical_generic (path : Section (pathType ends)) (site : context.At d) :
    (openCanonical path).member.apply (genericSite context site) = (path.member.apply site).2.value := by
  have stored := congrArg (fun member : (line ends).displayed.total.At _ => member.2.value)
    (path.member.natural site (CubeSub.weaken : CubeSub d (d+1)))
  change ambient.family.total.restrict (path.member.apply site).2.value (CubeSub.weaken : CubeSub d (d+1)).lift =
    (path.member.apply (context.restrict site (CubeSub.weaken : CubeSub d (d+1)))).2.value at stored
  change ambient.family.total.restrict
    (path.member.apply (context.restrict site (CubeSub.weaken : CubeSub d (d+1)))).2.value
    (FibreAxes.specialize (.literal 0 true)) = _
  rw [← stored, ambient.family.total.compose, weaken_lift_generic_specialize, ambient.family.total.identity]

theorem openCanonical_beta (body : Section ambient) (fit : BoundaryMatches body ends) :
    openCanonical (abstractAt body ends fit) = body := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  exact evaluate_abstractAt_beta body ends fit point.1 point.2

theorem abstractAt_eta (path : Section (pathType ends)) :
    abstractAt (openCanonical path) ends (openCanonical_boundary path) = path := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  exact Sigma.ext (path.indexed site).symm
    (PathLine.Member.heq_value (path.indexed site).symm (openCanonical_generic path site))

section NativeLine

variable (data : PathLine context ambient.family.projection)

/-- A native line is canonical when it lies over the generic interval
at every parameter. Its endpoint maps then determine actual endpoint
sections in the two canonical pullback fibres. -/
def endpointsOfGenericLine (generic : ∀ {d} (site : context.At d), data.line site = genericSite context site) :
    Endpoints ambient :=
  fun side => Section.recover (Comparison.canonical ambient (endpointSite context side))
    ⟨data.endpoint side, fun site =>
      (data.endpoint_at side site).trans
        ((congrArg (fun point => (intervalProduct context).restrict point (CubeSub.close side)) (generic site)).trans
          (generic_endpoint context site side))⟩

private theorem line_eq_from_parts {first next : PathLine context ambient.family.projection}
    (lines : @first.line = @next.line) (boundaries : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases lines
  cases boundaries
  rfl

theorem endpointsOfGenericLine_recovers
    (generic : ∀ {d} (site : context.At d), data.line site = genericSite context site) :
    line (endpointsOfGenericLine data generic) = data := by
  apply line_eq_from_parts
  · funext d site
    exact (generic site).symm
  · funext side
    apply Map.equal_of_apply_eq
    intro d site
    exact Section.recover_value (Comparison.canonical ambient (endpointSite context side)) _ site

/-- Equality with a standard formed line imposes the generic-line
condition, and that condition already suffices to recover its boundary. -/
theorem genericLine_iff_standard :
    (∀ {d} (site : context.At d), data.line site = genericSite context site) ↔
      ∃ endpoints : Endpoints ambient, line endpoints = data := by
  constructor
  · intro generic
    exact ⟨endpointsOfGenericLine data generic, endpointsOfGenericLine_recovers data generic⟩
  · rintro ⟨endpoints, rfl⟩ _ site
    rfl

end NativeLine

theorem abstractAt_eta_mixed {new : Presheaf.{0}} {movedType : Ambient new} (change : Map new context)
    (comparison : Comparison movedType ambient (MixedSubstitution.liftDimension change))
    (path : Section (pathType ends)) :
    let oldBody := openCanonical path
    let moved := Section.recover comparison (oldBody.along (MixedSubstitution.liftDimension change))
    let bodyAgrees : Section.Compares comparison oldBody moved := Section.recover_compares comparison oldBody
    Section.Compares (pathComparison (abstractionShapeAt change ends) comparison) path
      (abstractAtAfterSubstitution change comparison oldBody moved bodyAgrees ends (openCanonical_boundary path)) := by
  let body := openCanonical path
  let moved := Section.recover comparison (body.along (MixedSubstitution.liftDimension change))
  have agrees : Section.Compares comparison body moved := Section.recover_compares comparison body
  let fit := openCanonical_boundary path
  let rebuilt := abstractAtAfterSubstitution change comparison body moved agrees ends fit
  let pathMap := pathComparison (abstractionShapeAt change ends) comparison
  have compared : Section.Compares pathMap (abstractAt body ends fit) rebuilt :=
    substitute_abstractAt change comparison body moved agrees ends fit
  change Section.Compares pathMap path rebuilt
  intro d site
  exact (compared site).trans (congrArg (fun (original : Section (pathType ends)) =>
    original.member.apply (change.apply site)) (abstractAt_eta path))

end DependentPaths

namespace DependentPiSigma.ParameterDecorated

open DependentPaths (Ambient Endpoints pathType formPath endpointSite openCanonical openCanonical_boundary abstractAt_eta
  line genericSite endpointsOfGenericLine endpointsOfGenericLine_recovers)

variable {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context} {ends : Endpoints ambient}

/-- Reify an actual section at a canonical formed Path. Its two
endpoint terms and reopened body inhabit their actual scopes. -/
def canonicalPathEta (formed : Derivation _ ambient) (path : Section (pathType ends)) :
    ParameterDecorated scope path :=
  abstractAt_eta path ▸
    .pathAbstractAt (fun side => .given (.pull formed (endpointSite context side)) (ends side))
      (.given formed (openCanonical path)) (openCanonical_boundary path)

theorem canonicalPathEta_formation (formed : Derivation _ ambient) (path : Section (pathType ends)) :
    (canonicalPathEta (scope := scope) formed path).read.formation = formPath formed ends := by
  have cast_formation {original reconstructed : Section (pathType ends)}
      (term : ParameterDecorated scope original) (same : original = reconstructed) :
      (same ▸ term : ParameterDecorated scope reconstructed).read.formation = term.read.formation := by
    subst reconstructed
    rfl
  exact cast_formation _ (abstractAt_eta path)

theorem canonicalPathEta_tree (formed : Derivation _ ambient) (path : Section (pathType ends)) :
    (canonicalPathEta (scope := scope) formed path).ruleTree =
      .node .pathAt [.node .leaf [], .node .leaf [], .node .leaf []] := by
  have cast_tree {original reconstructed : Section (pathType ends)}
      (term : ParameterDecorated scope original) (same : original = reconstructed) :
      (same ▸ term : ParameterDecorated scope reconstructed).ruleTree = term.ruleTree := by
    subst reconstructed
    rfl
  exact cast_tree _ (abstractAt_eta path)

theorem canonicalPathEta_reading (formed : Derivation _ ambient) (path : Section (pathType ends)) :
    (canonicalPathEta (scope := scope) formed path).inferredMember =
      (ParameterDecorated.given (scope := scope) (formPath formed ends) path).inferredMember :=
  congrArg (InferredMember.mk _ path) (canonicalPathEta_formation formed path)

theorem canonicalPathEta_pull_reading {new : Presheaf.{0}} (formed : Derivation _ ambient)
    (path : Section (pathType ends)) (target : Telescope new newCount) (change : Map new context) :
    ((canonicalPathEta (scope := scope) formed path).pull target change).inferredMember =
      ((ParameterDecorated.given (scope := scope) (formPath formed ends) path).pull target change).inferredMember := by
  simp only [inferredMember, pull_formation, canonicalPathEta_formation, read, NativeJudgement.formation]

private def canonicalPathEtaAtLine (formed : Derivation _ ambient) (endpoints : Endpoints ambient)
    {data : PathLine context ambient.family.projection} (same : line endpoints = data)
    (path : Section (data.fibrant ambient.kan)) : ParameterDecorated scope path := by
  subst data
  exact canonicalPathEta formed path

private theorem canonicalPathEtaAtLine_formation (formed : Derivation _ ambient) (endpoints : Endpoints ambient)
    {data : PathLine context ambient.family.projection} (same : line endpoints = data)
    (path : Section (data.fibrant ambient.kan)) :
    (canonicalPathEtaAtLine (scope := scope) formed endpoints same path).read.formation = .path formed data := by
  subst data
  exact canonicalPathEta_formation formed path

/-- An exact eta expansion at a native Path formation equipped with
evidence that the line is the canonical product interval. -/
def nativeCanonicalPathEta (formed : Derivation _ ambient) (data : PathLine context ambient.family.projection)
    (generic : ∀ {d} (site : context.At d), data.line site = genericSite context site)
    (path : Section (data.fibrant ambient.kan)) : ParameterDecorated scope path :=
  canonicalPathEtaAtLine formed (endpointsOfGenericLine data generic) (endpointsOfGenericLine_recovers data generic) path

theorem nativeCanonicalPathEta_formation (formed : Derivation _ ambient) (data : PathLine context ambient.family.projection)
    (generic : ∀ {d} (site : context.At d), data.line site = genericSite context site)
    (path : Section (data.fibrant ambient.kan)) :
    (nativeCanonicalPathEta (scope := scope) formed data generic path).read.formation = .path formed data :=
  canonicalPathEtaAtLine_formation formed (endpointsOfGenericLine data generic)
    (endpointsOfGenericLine_recovers data generic) path

theorem nativeCanonicalPathEta_reading (formed : Derivation _ ambient) (data : PathLine context ambient.family.projection)
    (generic : ∀ {d} (site : context.At d), data.line site = genericSite context site)
    (path : Section (data.fibrant ambient.kan)) :
    (nativeCanonicalPathEta (scope := scope) formed data generic path).inferredMember =
      (ParameterDecorated.given (scope := scope) (.path formed data) path).inferredMember :=
  congrArg (InferredMember.mk _ path) (nativeCanonicalPathEta_formation formed data generic path)

end DependentPiSigma.ParameterDecorated

end NatCubical.Glue.Sections.ReflectedTelescope
