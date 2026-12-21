import CubicalLexicalDirectScriptComputations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (KanOperands KanPremises PathPremises PrincipalComputation FullWall fullWallTarget upperWallCut upperWallFrame)
open DependentPaths (endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext TypeReading)
open ScheduledRussellProducts (Small)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A checked local square consists of the original and replayed
principal roots, together with the source annotation and any
residual annotation contractions. Both sides are checked at their
complete original type, member and formation. -/
structure PrincipalFamilyPeak (host : Host)
    (source annotated principal common : CutSource scope decls) where
  sourceAnnotation : ContextStep annotationRules source annotated
  original : PrincipalRoot host source principal
  replayed : PrincipalRoot host annotated common
  residual : ContextSteps annotationRules principal common
  sourceChecked : PrincipalComputation host source annotated
  residualChecked : PrincipalComputation host principal common

theorem PrincipalFamilyPeak.join {source annotated principal common : CutSource scope decls} {rule : RootRelation}
    (peak : PrincipalFamilyPeak host source annotated principal common)
    (includesPrincipal : IncludesPrincipal rule host)
    (includesAnnotation : ∀ {localContext : Presheaf.{0}} {localCount : Nat}
      {localScope : Telescope localContext localCount} {localDecls : VariableDeclarations localScope}
      {before after : CutSource localScope localDecls}, AnnotationRoot before after → rule.moves before after) :
    ReductionJoin (ContextStep rule) principal annotated :=
  ⟨common, peak.residual.lift id (fun step => .single (step.weakenRoots includesAnnotation)),
    .single (.root (includesPrincipal peak.replayed))⟩

theorem PrincipalFamilyPeak.scriptJoin {source annotated principal common : CutSource scope decls}
    (peak : PrincipalFamilyPeak host source annotated principal common) :
    ScriptJoin (scriptComputationRules host) principal annotated :=
  .ofJoin (peak.join
    (fun step => .inl (.inl (.inl (.inl (.inl (.inl step))))))
    (fun step => .inr step))

section Path

variable {family nextFamily : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : ExpectedType (intervalProduct context)}
variable {firstMetadata nextMetadata : Option (ExpectedType.StandardPathHead ambient)}
variable {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}
variable (firstAt : Forms host scope.dimension decls.dimensionExtension family ⟨ambient, firstMetadata⟩)
variable (nextAt : Forms host scope.dimension decls.dimensionExtension nextFamily ⟨ambient, nextMetadata⟩)
variable (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body lineRead)
variable (boundary : PathPremises host.lexical ambient.form low high lineRead)
variable (position : Dimension scope.dimensionCount)

/-- The family annotation of a declared Path is carried into the
literal beta reduct. Contract it there under the original signed
cut, or contract it first and replay the same checked beta rule. -/
def declaredBeta_familyAnnotationPeak (change : UniverseReduction.Step family nextFamily) :
    PrincipalFamilyPeak host
      (.pathApply (.pathAt family lower upper body) position)
      (.pathApply (.pathAt nextFamily lower upper body) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt nextFamily body)) := by
  let first := principalDeclaredPath boundary firstAt lowAt highAt bodyAt position
  let next := principalDeclaredPath boundary nextAt lowAt highAt bodyAt position
  exact ⟨.pathApply position (.root (.pathAt lower upper body change)),
    .declaredPath firstAt lowAt highAt bodyAt boundary position,
    .declaredPath nextAt lowAt highAt bodyAt boundary position,
    .single (.cut (SubstitutionContext.singleDimension decls position) (.root (.ascribeBuilt body change))),
    ⟨_, _, first.sourceAt, next.sourceAt, rfl⟩, ⟨_, _, first.targetAt, next.targetAt, rfl⟩⟩

/-- The endpoint retains its own independently formed annotation.
Changing the family spelling gives precisely the same endpoint term. -/
def declaredEndpoint_familyAnnotationPeak (change : UniverseReduction.Step family nextFamily) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode ⟨⟨_, .pull ambient.form (endpointSite context side)⟩, none⟩) :
    PrincipalFamilyPeak host
      (.pathApply (.pathAt family lower upper body) position)
      (.pathApply (.pathAt nextFamily lower upper body) position)
      (.ascribeBuilt endpointCode (if side then upper else lower))
      (.ascribeBuilt endpointCode (if side then upper else lower)) := by
  let first := principalDeclaredEndpoint boundary firstAt lowAt highAt bodyAt position side atEnd endpointAt
  let next := principalDeclaredEndpoint boundary nextAt lowAt highAt bodyAt position side atEnd endpointAt
  exact ⟨.pathApply position (.root (.pathAt lower upper body change)),
    .endpoint firstAt lowAt highAt bodyAt boundary position side atEnd endpointAt,
    .endpoint nextAt lowAt highAt bodyAt boundary position side atEnd endpointAt,
    .refl _, ⟨_, _, first.sourceAt, next.sourceAt, rfl⟩, ⟨_, _, first.targetAt, next.targetAt, rfl⟩⟩

end Path

private def pathFamilyForm : {context : Presheaf.{0}} → {type : Small context} →
    Derivation context type → Option (Σ old : Presheaf.{0}, ExpectedType old)
  | _, _, .path family _ => some ⟨_, ⟨_, family⟩⟩
  | _, _, _ => none

private def pathFamilyRead (read : InferredMember context) : Option (Σ old : Presheaf.{0}, ExpectedType old) :=
  pathFamilyForm read.formation

private theorem checkedPathAt_family {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    {reading : SurfaceReading scope} (checked : Derives host (.pathAt family lower upper body) reading) :
    ∃ formed, Forms host scope.dimension decls.dimensionExtension family formed ∧
      pathFamilyRead reading.inferredMember = some ⟨intervalProduct context, formed.expected⟩ := by
  cases checked with
  | pathAt formed _ _ _ boundary =>
    exact ⟨_, formed, by rw [PathPremises.result, CutBoundary.pathResult_reading]; rfl⟩

/-- Exact checking of the visible declared Path shell determines its
literal ambient formation, even when its spelling changes. -/
theorem checkedPathAt_family_recheck
    {first next : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    {ambient : TypeReading (intervalProduct context)} {low high : SurfaceReading scope}
    {lineRead : SurfaceReading scope.dimension}
    (familyAt : Forms host scope.dimension decls.dimensionExtension first ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body lineRead)
    (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
    (checked : ContextualEquality host (.pathAt first lower upper body) (.pathAt next lower upper body)) :
    ∃ path, Forms host scope.dimension decls.dimensionExtension next ⟨ambient.expected, path⟩ := by
  obtain ⟨newRead, newCheck, reads⟩ := checked.transport (.pathAt familyAt lowerAt upperAt bodyAt boundary)
  obtain ⟨formed, formedAt, ambientRead⟩ := checkedPathAt_family newCheck
  have before : pathFamilyRead boundary.result.inferredMember = some ⟨intervalProduct context, ambient.expected⟩ := by
    rw [PathPremises.result, CutBoundary.pathResult_reading]
    rfl
  have literal := Option.some.inj (before.symm.trans ((congrArg pathFamilyRead reads).trans ambientRead))
  have expectedEq : ambient.expected = formed.expected := eq_of_heq (Sigma.mk.inj literal).2
  obtain ⟨nextExpected, path⟩ := formed
  change ambient.expected = nextExpected at expectedEq
  subst nextExpected
  exact ⟨path, formedAt⟩

/-- Given an actual checked family annotation step at the visible
Path shell, every available declared beta or endpoint choice
replays with one literal common reduct. -/
theorem PrincipalRoot.declaredFamilyAnnotationPeak
    {first next : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    (position : Dimension scope.dimensionCount) {target : CutSource scope decls}
    (principal : PrincipalRoot host (.pathApply (.pathAt first lower upper body) position) target)
    (change : UniverseReduction.Step first next)
    (checked : ContextualEquality host (.pathAt first lower upper body) (.pathAt next lower upper body)) :
    ∃ common, Nonempty (PrincipalFamilyPeak host
      (.pathApply (.pathAt first lower upper body) position)
      (.pathApply (.pathAt next lower upper body) position) target common) := by
  cases principal with
  | declaredPath formed lowerAt upperAt bodyAt boundary _ =>
    obtain ⟨_, nextAt⟩ := checkedPathAt_family_recheck formed lowerAt upperAt bodyAt boundary checked
    exact ⟨_, ⟨declaredBeta_familyAnnotationPeak formed nextAt lowerAt upperAt bodyAt boundary position change⟩⟩
  | endpoint formed lowerAt upperAt bodyAt boundary _ side atEnd endpointAt =>
    obtain ⟨_, nextAt⟩ := checkedPathAt_family_recheck formed lowerAt upperAt bodyAt boundary checked
    exact ⟨_, ⟨declaredEndpoint_familyAnnotationPeak formed nextAt lowerAt upperAt bodyAt boundary position
      change side atEnd endpointAt⟩⟩

section Kan

variable {arity : Nat} {guards : Fin arity → WrittenFace scope}
variable {walls : (i : Fin arity) → WallSource (decls := decls) guards i}
variable {family nextFamily : Expr .formation count (scope.dimensionCount + 1)} {cap : CutSource scope decls}
variable {ambient : TypeReading (intervalProduct context)}
variable {nextMetadata : Option (ExpectedType.StandardPathHead ambient.expected)}
variable {lower : SurfaceReading scope}
variable {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
variable (firstAt : Forms host scope.dimension decls.dimensionExtension family ambient)
variable (nextAt : Forms host scope.dimension decls.dimensionExtension nextFamily ⟨ambient.expected, nextMetadata⟩)
variable (capAt : Derives host cap lower) (wallsAt : ∀ i, Derives host (walls i) (sides i))
variable (boundary : KanPremises host.lexical ambient lower ⟨arity, guards, sides⟩)

/-- The actual full-wall computation keeps its independent wall
and upper annotations. Replaying a family contraction at the Kan
head therefore retains the literal reduct. -/
def kanFull_familyAnnotationPeak (change : UniverseReduction.Step family nextFamily)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation count (scope.dimensionCount + 1)} {upperType : Expr .formation count scope.dimensionCount}
    {wallPath : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩)}
    {upperPath : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form (endpointSite context true)⟩)}
    (wallAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallPath⟩)
    (upperAt : Forms host scope decls upperType ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperPath⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
    PrincipalFamilyPeak host (.compose family cap guards walls) (.compose nextFamily cap guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType)
      (fullWallTarget (guards index) full (walls index) wallType upperType) := by
  let replayedBoundary : KanPremises host.lexical ⟨ambient.expected, nextMetadata⟩ lower ⟨arity, guards, sides⟩ :=
    ⟨boundary.lower, boundary.walls, boundary.capChecked, boundary.wallsChecked, boundary.boundary,
      boundary.offered, boundary.fits⟩
  let first := CutBoundary.kanFullFace firstAt capAt wallsAt boundary index full wallAt upperAt offered
  let next := CutBoundary.kanFullFace nextAt capAt wallsAt replayedBoundary index full wallAt upperAt offered
  exact ⟨.root (.compose cap guards walls change),
    .kanFull firstAt capAt wallsAt boundary index full wallAt upperAt offered,
    .kanFull nextAt capAt wallsAt replayedBoundary index full wallAt upperAt offered,
    .refl _, ⟨_, _, first.sourceAt, next.sourceAt, rfl⟩, ⟨_, _, first.targetAt, next.targetAt, rfl⟩⟩

private def pullFamilyForm : {context : Presheaf.{0}} → {type : Small context} →
    Derivation context type → Option (Σ old : Presheaf.{0}, ExpectedType old)
  | _, _, .pull family _ => some ⟨_, ⟨_, family⟩⟩
  | _, _, _ => none

private def pullFamilyRead (read : InferredMember context) : Option (Σ old : Presheaf.{0}, ExpectedType old) :=
  pullFamilyForm read.formation

private theorem checkedCompose_family {reading : SurfaceReading scope}
    (checked : Derives host (.compose family cap guards walls) reading) :
    ∃ formed, Forms host scope.dimension decls.dimensionExtension family formed ∧
      pullFamilyRead reading.inferredMember = some ⟨intervalProduct context, formed.expected⟩ := by
  cases checked with
  | compose formed _ _ boundary =>
    exact ⟨_, formed, by rw [KanPremises.result_reading]; rfl⟩

include firstAt capAt wallsAt boundary in
/-- The Kan result contains the literal upper pull of the ambient
family. Its unchanged complete reading recovers that family after
the competing written annotation step. -/
theorem checkedCompose_family_recheck
    (checked : ContextualEquality host (.compose family cap guards walls) (.compose nextFamily cap guards walls)) :
    ∃ path, Forms host scope.dimension decls.dimensionExtension nextFamily ⟨ambient.expected, path⟩ := by
  obtain ⟨newRead, newCheck, reads⟩ := checked.transport (.compose firstAt capAt wallsAt boundary)
  obtain ⟨formed, formedAt, ambientRead⟩ := checkedCompose_family newCheck
  have before : pullFamilyRead boundary.result.inferredMember = some ⟨intervalProduct context, ambient.expected⟩ := by
    rw [KanPremises.result_reading]
    rfl
  have literal := Option.some.inj (before.symm.trans ((congrArg pullFamilyRead reads).trans ambientRead))
  have expectedEq : ambient.expected = formed.expected := eq_of_heq (Sigma.mk.inj literal).2
  obtain ⟨nextExpected, path⟩ := formed
  change ambient.expected = nextExpected at expectedEq
  subst nextExpected
  exact ⟨path, formedAt⟩

/-- A checked contraction of the visible composition family joins
every actual full-wall principal choice at its original written
reduct. -/
theorem PrincipalRoot.kanFamilyAnnotationPeak {target : CutSource scope decls}
    (principal : PrincipalRoot host (.compose family cap guards walls) target)
    (change : UniverseReduction.Step family nextFamily)
    (checked : ContextualEquality host (.compose family cap guards walls) (.compose nextFamily cap guards walls)) :
    Nonempty (PrincipalFamilyPeak host
      (.compose family cap guards walls) (.compose nextFamily cap guards walls) target target) := by
  cases principal with
  | kanFull formed capAt wallsAt boundary index full wallAt upperAt offered =>
    obtain ⟨_, nextAt⟩ := checkedCompose_family_recheck formed capAt wallsAt boundary checked
    exact ⟨kanFull_familyAnnotationPeak formed nextAt capAt wallsAt boundary change index full wallAt upperAt offered⟩

end Kan

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
