import CubicalLexicalDirectPrincipalInner

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises coerce_section_observation)
open DependentPaths (BoundaryMatches Endpoints endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext checkedEndpoints)
open ScheduledRussellProducts (Small)

private theorem coerce_replay {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {form : Derivation context type} {registry : Conversions}
    {before after : SurfaceReading scope} {selected : SurfaceAt scope form}
    (same : before.inferredMember = after.inferredMember)
    (checked : before.coerce registry form = some selected) :
    ∃ result, after.coerce registry form = some result ∧ result.member = selected.member := by
  have reads := coerce_section_observation registry form after
  rw [← same, ← coerce_section_observation registry form before, checked, Option.map_some] at reads
  exact Option.map_eq_some_iff.mp reads

/-- Replay each actual operand conversion and the same boundary test
after an exact change of the three checked operands. -/
theorem pathPremises_replay {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : DependentPaths.Ambient context} {form : Derivation _ ambient} {host : LexicalHost}
    {low high nextLow nextHigh : SurfaceReading scope} {line nextLine : SurfaceReading scope.dimension}
    (checked : PathPremises host form low high line)
    (lowerEq : low.inferredMember = nextLow.inferredMember)
    (upperEq : high.inferredMember = nextHigh.inferredMember)
    (bodyEq : line.inferredMember = nextLine.inferredMember) :
    Nonempty (PathPremises host form nextLow nextHigh nextLine) := by
  obtain ⟨lower, lowerAt, sameLower⟩ := coerce_replay lowerEq checked.lowChecked
  obtain ⟨upper, upperAt, sameUpper⟩ := coerce_replay upperEq checked.highChecked
  obtain ⟨body, bodyAt, sameBody⟩ := coerce_replay bodyEq checked.lineChecked
  have sameEndpoints : checkedEndpoints form lower upper = checkedEndpoints form checked.low checked.high := by
    funext side
    cases side
    · exact sameLower
    · exact sameUpper
  have fits : BoundaryMatches body.member (checkedEndpoints form lower upper) := by
    rw [sameBody, sameEndpoints]
    exact checked.fits
  exact ⟨⟨lower, upper, body, lowerAt, upperAt, bodyAt, checked.boundary, checked.offered, fits⟩⟩

section Declared

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper nextLower nextUpper : CutSource scope decls}
variable {body nextBody : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}
variable {rule : RootRelation}

private theorem replayPathOperands (sound : RootSound rule host)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (checked : PathPremises host.lexical ambient.expected.form low high line)
    (lowerSteps : ContextSteps rule lower nextLower) (upperSteps : ContextSteps rule upper nextUpper)
    (bodySteps : ContextSteps rule body nextBody) :
    ∃ newLow newHigh newLine, Derives host nextLower newLow ∧ Derives host nextUpper newHigh ∧
      Derives host nextBody newLine ∧ Nonempty (PathPremises host.lexical ambient.expected.form newLow newHigh newLine) := by
  obtain ⟨newLow, newLowAt, sameLow⟩ := (lowerSteps.toEquality sound).transport lowerAt
  obtain ⟨newHigh, newHighAt, sameHigh⟩ := (upperSteps.toEquality sound).transport upperAt
  obtain ⟨newLine, newLineAt, sameLine⟩ := (bodySteps.toEquality sound).transport bodyAt
  exact ⟨newLow, newHigh, newLine, newLowAt, newHighAt, newLineAt,
    pathPremises_replay checked sameLow sameHigh sameLine⟩

/-- An arbitrary finite sequence in each operand commutes with the
declared Path β rule. The reduct keeps the written annotation and
dimension cut, and replays the line sequence under both. -/
theorem declaredPath_beta_operands (sound : RootSound rule host)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (checked : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount)
    (lowerSteps : ContextSteps rule lower nextLower) (upperSteps : ContextSteps rule upper nextUpper)
    (bodySteps : ContextSteps rule body nextBody) :
    PrincipalRoot host (.pathApply (.pathAt family nextLower nextUpper nextBody) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family nextBody)) ∧
    ContextSteps rule (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family nextBody)) := by
  obtain ⟨_, _, _, newLowAt, newHighAt, newLineAt, ⟨boundary⟩⟩ :=
    replayPathOperands sound lowerAt upperAt bodyAt checked lowerSteps upperSteps bodySteps
  refine ⟨.declaredPath familyAt newLowAt newHighAt newLineAt boundary position, ?_⟩
  exact bodySteps.lift (fun child => CutSource.cut (SubstitutionContext.singleDimension decls position)
    (.ascribeBuilt family child)) (fun step => .single (ContextStep.cut _ (ContextStep.ascribeBuilt family step)))

/-- The declared endpoint rule replays with the same written
endpoint code. Its reduct follows the selected endpoint sequence. -/
theorem declaredPath_endpoint_operands (sound : RootSound rule host)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (checked : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩)
    (lowerSteps : ContextSteps rule lower nextLower) (upperSteps : ContextSteps rule upper nextUpper)
    (bodySteps : ContextSteps rule body nextBody) :
    PrincipalRoot host (.pathApply (.pathAt family nextLower nextUpper nextBody) position)
      (.ascribeBuilt endpointCode (if side then nextUpper else nextLower)) ∧
    ContextSteps rule (.ascribeBuilt endpointCode (if side then upper else lower))
      (.ascribeBuilt endpointCode (if side then nextUpper else nextLower)) := by
  obtain ⟨_, _, _, newLowAt, newHighAt, newLineAt, ⟨boundary⟩⟩ :=
    replayPathOperands sound lowerAt upperAt bodyAt checked lowerSteps upperSteps bodySteps
  refine ⟨.endpoint familyAt newLowAt newHighAt newLineAt boundary position side atEnd endpointAt, ?_⟩
  have selected : ContextSteps rule (if side then upper else lower) (if side then nextUpper else nextLower) := by
    cases side
    · exact lowerSteps
    · exact upperSteps
  exact selected.lift (CutSource.ascribeBuilt endpointCode) (fun step => .single (ContextStep.ascribeBuilt endpointCode step))

/-- Plain Path abstraction has only the line operand. The checked
rule and its literal dimension cut commute with reducing that line. -/
theorem computedPath_beta_operand (sound : RootSound rule host)
    (checked : Derives host body line) (position : Dimension scope.dimensionCount)
    (bodySteps : ContextSteps rule body nextBody) :
    PrincipalRoot host (.pathApply (.pathAbstract nextBody) position)
      (.cut (SubstitutionContext.singleDimension decls position) nextBody) ∧
    ContextSteps rule (.cut (SubstitutionContext.singleDimension decls position) body)
      (.cut (SubstitutionContext.singleDimension decls position) nextBody) := by
  obtain ⟨_, rechecked, _⟩ := (bodySteps.toEquality sound).transport checked
  exact ⟨.path rechecked position, bodySteps.lift (CutSource.cut (SubstitutionContext.singleDimension decls position))
    (fun step => .single (ContextStep.cut _ step))⟩

private theorem pathAt_step_view {target : CutSource scope decls}
    (excludes : ExcludesPrincipalIntro rule)
    (step : ContextStep rule (.pathAt family lower upper body) target) :
    ∃ newLower newUpper newBody, target = .pathAt family newLower newUpper newBody ∧
      ContextSteps rule lower newLower ∧ ContextSteps rule upper newUpper ∧ ContextSteps rule body newBody := by
  cases step with
  | root atRoot => exact (excludes atRoot True.intro).elim
  | pathLower _ _ _ inner => exact ⟨_, _, _, rfl, .single inner, .refl _, .refl _⟩
  | pathUpper _ _ _ inner => exact ⟨_, _, _, rfl, .refl _, .single inner, .refl _⟩
  | pathBody _ _ _ inner => exact ⟨_, _, _, rfl, .refl _, .refl _, .single inner⟩

/-- Every proper contextual step inside a computed Path application
joins its principal β contraction in the extended relation. -/
theorem computedPath_beta_inner_peak (sound : RootSound rule host)
    (includes : IncludesPrincipal rule host) (excludes : ExcludesPrincipalIntro rule) (bodyAt : Derives host body line)
    (position : Dimension scope.dimensionCount) {after : CutSource scope decls}
    (inner : ContextStep rule (.pathAbstract body) after) :
    ∃ common, ContextSteps rule (.cut (SubstitutionContext.singleDimension decls position) body) common ∧
      ContextSteps rule (.pathApply after position) common := by
  cases inner with
  | root atRoot => exact (excludes atRoot True.intro).elim
  | pathAbstract inner =>
    obtain ⟨root, below⟩ := computedPath_beta_operand sound bodyAt position (.single inner)
    exact ⟨_, below, .single (.root (includes root))⟩

/-- Every proper contextual step inside a declared Path application
joins the principal β contraction at the actual changed line. -/
theorem declaredPath_beta_inner_peak
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host) (excludes : ExcludesPrincipalIntro rule)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (checked : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) {after : CutSource scope decls}
    (inner : ContextStep rule (.pathAt family lower upper body) after) :
    ∃ common, ContextSteps rule
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) common ∧
      ContextSteps rule (.pathApply after position) common := by
  obtain ⟨_, _, _, rfl, lowerSteps, upperSteps, bodySteps⟩ := pathAt_step_view excludes inner
  obtain ⟨root, below⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt bodyAt
    checked position lowerSteps upperSteps bodySteps
  exact ⟨_, below, .single (.root (includes root))⟩

/-- Every proper contextual step inside a declared Path application
joins an accepted endpoint contraction at the actual selected child. -/
theorem declaredPath_endpoint_inner_peak
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host) (excludes : ExcludesPrincipalIntro rule)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (checked : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩)
    {after : CutSource scope decls}
    (inner : ContextStep rule (.pathAt family lower upper body) after) :
    ∃ common, ContextSteps rule
      (.ascribeBuilt endpointCode (if side then upper else lower)) common ∧
      ContextSteps rule (.pathApply after position) common := by
  obtain ⟨_, _, _, rfl, lowerSteps, upperSteps, bodySteps⟩ := pathAt_step_view excludes inner
  obtain ⟨root, below⟩ := declaredPath_endpoint_operands sound familyAt lowerAt upperAt bodyAt
    checked position side atEnd endpointAt lowerSteps upperSteps bodySteps
  exact ⟨_, below, .single (.root (includes root))⟩

end Declared

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
