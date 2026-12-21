import CubicalLexicalReplayBeta
import CubicalSurfaceDependentBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open BoundSides (Dimension)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient BoundaryMatches endpointSite scopedPosition siteMap)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {host : LexicalHost} {declarations : VariableDeclarations scope}

-- The checked endpoint can be requested at the beta result's pulled
-- formation once the interpreted dimension denotes that endpoint.
private theorem recheckAtSameSite {family : Ambient context} (form : Derivation _ family)
    {betaSite endpoint : Map context (Russell.UATransport.intervalProduct context)}
    (same : betaSite = endpoint) {written : LexicalTerm count scope.dimensionCount}
    {value : SurfaceAt scope (.pull form endpoint)}
    (checked : Checks host scope declarations written ⟨⟨_, .pull form endpoint⟩, none⟩ value) :
    ∃ moved : SurfaceAt scope (.pull form betaSite),
      checkWithDeclarations host scope declarations written ⟨⟨_, .pull form betaSite⟩, none⟩ = some moved ∧
      moved.term.inferredMember = value.term.inferredMember := by
  subst betaSite
  exact ⟨value, (check_iff host _ _ _ _ _).mpr checked, rfl⟩

/-- The beta reduct and the written endpoint of an annotated Path
application both recheck at the actual selected formation. Their
complete readings agree, including when the written beta body uses
Glue, Path or Kan subterms. -/
theorem recheckPathBetaEndpointPeak (rules : CubicalReplayRules host host)
    {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper : LexicalTerm count scope.dimensionCount}
    {body : LexicalTerm count (scope.dimensionCount + 1)}
    {low : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
    {high : SurfaceAt scope (.pull ambient.expected.form (endpointSite context true))}
    {inside : SurfaceAt (.dimension scope) ambient.expected.form}
    {boundary : DependentPaths.BoundaryCheck ambient.expected.type}
    (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
    (lowerAt : Checks host scope declarations lower ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ low)
    (upperAt : Checks host scope declarations upper ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, none⟩ high)
    (bodyAt : Checks host (.dimension scope) declarations.dimensionExtension body ⟨ambient.expected, none⟩ inside)
    (available : host.pathBoundary ambient.expected.type = some boundary)
    (fits : BoundaryMatches inside.member (checkedEndpoints ambient.expected.form low high))
    {position : Dimension scope.dimensionCount} {side : Bool}
    (atEnd : Raw.EndpointArgument position side)
    (allowed : rules.admissible (SubstitutionContext.singleDimension declarations position))
    (aligned : let change := (LexicalSubstitution.Geometry.singleDimension scope position).map
      rules.aligned (SubstitutionContext.singleDimension declarations position) ambient.expected
        ⟨_, .pull ambient.expected.form change⟩ (Comparison.canonical ambient.expected.type change)) :
    let change := (LexicalSubstitution.Geometry.singleDimension scope position).map
    let goal : TypeReading context := ⟨⟨_, .pull ambient.expected.form change⟩, none⟩
    ∃ (redex : SurfaceReading scope) (beta endpoint : SurfaceAt scope goal.expected.form),
      synthesizeWithDeclarations host scope declarations
        (.pathApply (.annotate (.path family lower upper) (.pathAbstract body)) position) = some redex ∧
      checkWithDeclarations host scope declarations (body.subst (.singleDimension position)) goal = some beta ∧
      checkWithDeclarations host scope declarations (if side then upper else lower) goal = some endpoint ∧
      redex.inferredMember = beta.term.inferredMember ∧ beta.term.inferredMember = endpoint.term.inferredMember := by
  obtain ⟨redex, beta, synth, betaAt, betaSame⟩ := recheckPathBeta rules formed lowerAt upperAt bodyAt
    available fits position allowed aligned
  let ends := checkedEndpoints ambient.expected.form low high
  have declared : ∃ endpoint : SurfaceAt scope (.pull ambient.expected.form (endpointSite context side)),
      Checks host scope declarations (if side then upper else lower)
        ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩ endpoint ∧
      endpoint.member = ends side := by
    cases side
    · exact ⟨low, lowerAt, rfl⟩
    · exact ⟨high, upperAt, rfl⟩
  obtain ⟨declaredEndpoint, declaredAt, declaredMember⟩ := declared
  have sameSite : (LexicalSubstitution.Geometry.singleDimension scope position).map = endpointSite context side :=
    congrArg siteMap (atEnd.scoped scope)
  obtain ⟨endpoint, endAt, endRead⟩ := recheckAtSameSite ambient.expected.form sameSite declaredAt
  obtain ⟨logical, logicalAt, logicalRead⟩ := lexical_path_beta formed lowerAt upperAt bodyAt available fits position
  have sameRedex : redex = logical := Option.some.inj (synth.symm.trans logicalAt)
  refine ⟨redex, beta, endpoint, synth, betaAt, endAt, betaSame, ?_⟩
  calc
    beta.term.inferredMember = logical.inferredMember := betaSame.symm.trans
      (congrArg SurfaceReading.inferredMember sameRedex)
    _ = _ := logicalRead
    _ = _ := path_beta_endpoint_agree ambient.expected.form inside.member ends fits atEnd
    _ = declaredEndpoint.term.inferredMember :=
      (congrArg (fun term => InferredMember.mk _ term (.pull ambient.expected.form (endpointSite context side)))
        declaredMember.symm).trans declaredEndpoint.literalReading.symm
    _ = endpoint.term.inferredMember := endRead.symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
