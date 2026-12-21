import CubicalLexicalFormationSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient Endpoints BoundaryMatches abstractAt endpointComparison formPath
  boundary_substitute_declared abstractAt_compares_declared declaredPathComparison
  applyHead line scopedPosition evaluationSite declaredSelectedComparison application_compares_declared)
open LexicalSubstitution (Geometry)

/-- A canonical expected Path at the two supplied endpoint sections. -/
def declaredPathReading {context : Presheaf.{0}} {family : Ambient context}
    (form : Derivation _ family) (ends : Endpoints family) : TypeReading context :=
  ⟨⟨_, formPath form ends⟩, some (.formed form ends)⟩

/-- Recheck a direct lexical Path abstraction after mixed substitution.
Independently checked body and endpoint sections determine the actual
comparison. The source boundary law transports to the target fibres. -/
theorem recheckPathAbstraction {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {firstFamily : Ambient old} {nextFamily : Ambient new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily geometry.underDimension.map)
    {written : LexicalTerm n (source.dimensionCount + 1)}
    {firstBody : SurfaceAt (.dimension source) firstForm} {nextBody : SurfaceAt (.dimension target) nextForm}
    (firstChecked : Checks sourceHost (.dimension source) sourceDecls.dimensionExtension written
      ⟨⟨_, firstForm⟩, none⟩ firstBody)
    (nextChecked : Checks targetHost (.dimension target) targetDecls.dimensionExtension (written.subst sigma.dimensionBinder)
      ⟨⟨_, nextForm⟩, none⟩ nextBody)
    (body : Section.Compares comparison firstBody.member nextBody.member)
    (oldEnds : Endpoints firstFamily) (newEnds : Endpoints nextFamily)
    (endpoints : ∀ side, Section.Compares (endpointComparison geometry.map comparison side) (oldEnds side) (newEnds side))
    (fits : BoundaryMatches firstBody.member oldEnds)
    {sourceTest : DependentPaths.BoundaryCheck firstFamily} {targetTest : DependentPaths.BoundaryCheck nextFamily}
    (sourceOffers : sourceHost.pathBoundary firstFamily = some sourceTest)
    (targetOffers : targetHost.pathBoundary nextFamily = some targetTest) :
    ∃ (first : SurfaceAt source (formPath firstForm oldEnds)) (next : SurfaceAt target (formPath nextForm newEnds)),
      checkWithDeclarations sourceHost source sourceDecls (.pathAbstract written) (declaredPathReading firstForm oldEnds) =
        some first ∧
      checkWithDeclarations targetHost target targetDecls ((LexicalTerm.pathAbstract written).subst sigma)
        (declaredPathReading nextForm newEnds) = some next ∧
      Section.Compares (declaredPathComparison geometry.map comparison oldEnds newEnds endpoints) first.member next.member ∧
      next.term.ruleTree = .node .pathAt [.node .leaf [], .node .leaf [], nextBody.term.ruleTree] := by
  have nextFits := boundary_substitute_declared geometry.map comparison firstBody.member nextBody.member
    body oldEnds newEnds endpoints fits
  let first := ExpectedType.introducePath firstForm oldEnds firstBody fits
  let next := ExpectedType.introducePath nextForm newEnds nextBody nextFits
  have sourceRule : Checks sourceHost source sourceDecls (.pathAbstract written) (declaredPathReading firstForm oldEnds) first :=
    .pathAbstract (goal := declaredPathReading firstForm oldEnds) (ends := oldEnds)
      (site := IntroductionSite.direct) rfl firstChecked sourceOffers fits
  have targetRule : Checks targetHost target targetDecls ((LexicalTerm.pathAbstract written).subst sigma)
      (declaredPathReading nextForm newEnds) next :=
    .pathAbstract (goal := declaredPathReading nextForm newEnds) (ends := newEnds)
      (site := IntroductionSite.direct) rfl nextChecked targetOffers nextFits
  exact ⟨first, next, (check_iff sourceHost _ _ _ _ _).mpr sourceRule, (check_iff targetHost _ _ _ _ _).mpr targetRule,
    abstractAt_compares_declared geometry.map comparison firstBody.member nextBody.member
      body oldEnds newEnds endpoints fits nextFits, ExpectedType.introducePath_tree nextForm newEnds nextBody nextFits⟩

/-- Path elimination rechecks both annotated operands and compares the
actual fibres selected by the original and the substituted written
coordinates. The hypotheses compare the operands, not the application. -/
theorem recheckPathApplication {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    (sourceDecls : VariableDeclarations source) (targetDecls : VariableDeclarations target)
    {firstFamily : Ambient old} {nextFamily : Ambient new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily geometry.underDimension.map)
    (oldEnds : Endpoints firstFamily) (newEnds : Endpoints nextFamily)
    (endpoints : ∀ side, Section.Compares (endpointComparison geometry.map comparison side) (oldEnds side) (newEnds side))
    {writtenType : LexicalType n source.dimensionCount} {operand : LexicalTerm n source.dimensionCount}
    (firstType : Forms sourceHost source sourceDecls writtenType (declaredPathReading firstForm oldEnds))
    (nextType : Forms targetHost target targetDecls (writtenType.subst sigma) (declaredPathReading nextForm newEnds))
    {firstPath : SurfaceAt source (formPath firstForm oldEnds)} {nextPath : SurfaceAt target (formPath nextForm newEnds)}
    (firstChecked : Checks sourceHost source sourceDecls operand (declaredPathReading firstForm oldEnds) firstPath)
    (nextChecked : Checks targetHost target targetDecls (operand.subst sigma)
      (declaredPathReading nextForm newEnds) nextPath)
    (body : Section.Compares (declaredPathComparison geometry.map comparison oldEnds newEnds endpoints)
      firstPath.member nextPath.member)
    (position : BoundSides.Dimension source.dimensionCount) :
    let original := scopedPosition source position
    let replaced := scopedPosition target (position.subst sigma.dimension)
    let sourceSite := evaluationSite (line oldEnds) original
    let targetSite := evaluationSite (line newEnds) replaced
    let selected : Comparison (nextFamily.reindex targetSite) (firstFamily.reindex sourceSite) geometry.map :=
      Eq.mp (congrArg (fun coordinate => Comparison (nextFamily.reindex (evaluationSite (line newEnds) coordinate))
        (firstFamily.reindex sourceSite) geometry.map) (geometry.position position))
        (declaredSelectedComparison geometry.map comparison oldEnds newEnds endpoints original)
    ∃ (first : SurfaceReading source) (next : SurfaceReading target),
      synthesizeWithDeclarations sourceHost source sourceDecls (.pathApply (.annotate writtenType operand) position) =
        some first ∧
      synthesizeWithDeclarations targetHost target targetDecls
        ((LexicalTerm.pathApply (.annotate writtenType operand) position).subst sigma) = some next ∧
      first.inferredMember = ⟨_, applyHead (line oldEnds) firstPath.member original, .pull firstForm sourceSite⟩ ∧
      next.inferredMember = ⟨_, applyHead (line newEnds) nextPath.member replaced, .pull nextForm targetSite⟩ ∧
      Section.Compares selected (applyHead (line oldEnds) firstPath.member original)
        (applyHead (line newEnds) nextPath.member replaced) := by
  obtain ⟨first, firstApplies, firstRead⟩ := formedPath_application firstForm oldEnds firstPath position
  obtain ⟨next, nextApplies, nextRead⟩ := formedPath_application nextForm newEnds nextPath (position.subst sigma.dimension)
  have sourceRule : Synthesizes sourceHost source sourceDecls (.pathApply (.annotate writtenType operand) position) first :=
    .pathApply (.annotate firstType firstChecked) firstApplies
  have targetRule : Synthesizes targetHost target targetDecls
      ((LexicalTerm.pathApply (.annotate writtenType operand) position).subst sigma) next :=
    .pathApply (.annotate nextType nextChecked) nextApplies
  refine ⟨first, next, (synthesize_iff sourceHost _ _ _ _).mpr sourceRule, (synthesize_iff targetHost _ _ _ _).mpr targetRule,
    firstRead, nextRead, ?_⟩
  let original := scopedPosition source position
  have across (actual : Map new DependentPaths.Interval) (same : geometry.map.thenMap original = actual) :
      Section.Compares
        (Eq.mp (congrArg (fun coordinate => Comparison (nextFamily.reindex (evaluationSite (line newEnds) coordinate))
          (firstFamily.reindex (evaluationSite (line oldEnds) original)) geometry.map) same)
          (declaredSelectedComparison geometry.map comparison oldEnds newEnds endpoints original))
        (applyHead (line oldEnds) firstPath.member original) (applyHead (line newEnds) nextPath.member actual) := by
    subst actual
    exact application_compares_declared geometry.map comparison oldEnds newEnds endpoints firstPath.member nextPath.member body original
  intro d site
  exact across _ (geometry.position position) site

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
