import CubicalLexicalDirectSelectedBetaKan
import CubicalLexicalDirectEndpointOperandRepair
import CubicalLexicalDirectEmptyShortWitness

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}

def CheckedEndpointFork.redex {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) : CutSource scope decls :=
  .pathApply (.pathAt fork.family fork.lower fork.upper fork.line) fork.position

/-- The existing β selector returns the actual β arm of the
declared endpoint fork, with its exact signed dimension cut. -/
theorem CheckedEndpointFork.selected_beta {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) : selectedBetaMoves host fork.redex beta := by
  rcases fork with ⟨family, lower, upper, line, position, betaStep, _, shape, _⟩
  cases shape
  cases betaStep with
  | declaredPath familyAt lowerAt upperAt lineAt boundary _ =>
    let checked : CheckedDeclaredPath host family lower upper line :=
      ⟨_, _, _, _, familyAt, lowerAt, upperAt, lineAt, boundary⟩
    unfold selectedBetaMoves CheckedEndpointFork.redex
    rw [selectBetaHeadRoot, selectDeclaredPathRoot, checkDeclaredPath_complete checked]
    rfl

/-- The declared endpoint rule records both actual contractions
of its common checked source. -/
def declaredEndpointRules (host : Host) : RootRelation :=
  ⟨fun source endpoint => ∃ beta, ∃ fork : CheckedEndpointFork host beta endpoint, source = fork.redex⟩

theorem declaredEndpointRules_principal {source target : CutSource scope decls}
    (move : (declaredEndpointRules host).moves source target) : PrincipalRoot host source target := by
  obtain ⟨_, fork, rfl⟩ := move
  exact fork.endpointStep

theorem declaredEndpointRules_of_principal
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    {position : Dimension scope.dimensionCount}
    {written : Expr .formation count scope.dimensionCount} {selected : CutSource scope decls}
    (move : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) (.ascribeBuilt written selected)) :
    (declaredEndpointRules host).moves (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt written selected) := by
  cases move with
  | endpoint formed lowAt highAt bodyAt boundary _ side atEnd endAt =>
    exact ⟨_, checkedDeclaredPathFork formed lowAt highAt bodyAt boundary position side atEnd endAt, rfl⟩

theorem declaredEndpointRules_sound (host : Host) : RootSound (declaredEndpointRules host) host :=
  fun move => (declaredEndpointRules_principal move).toEquality

theorem declaredEndpointRules_decreases (host : Host) : RootDecreasing (declaredEndpointRules host) :=
  fun move => principalRules_decrease host (declaredEndpointRules_principal move)

def withDeclaredEndpoints (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ (declaredEndpointRules host).moves first next⟩

theorem withDeclaredEndpoints_sound (sound : RootSound base host) : RootSound (withDeclaredEndpoints host base) host :=
  fun move => move.elim sound (declaredEndpointRules_sound host)

theorem withDeclaredEndpoints_decreases (smaller : RootDecreasing base) : RootDecreasing (withDeclaredEndpoints host base) :=
  fun move => move.elim smaller (declaredEndpointRules_decreases host)

def IncludesSelectedBeta (base : RootRelation) (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, selectedBetaMoves host first next → base.moves first next

def IncludesDeclaredEndpoints (base : RootRelation) (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, (declaredEndpointRules host).moves first next → base.moves first next

def IncludesWrittenAscriptionAliases (base : RootRelation) (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, AscriptionAliasRoot host writtenFormationRank first next → base.moves first next

/-- Compare the two actual residuals of each checked declared
endpoint. This can be supplied by an explicit repair policy. -/
def DeclaredEndpointSynchronization (base : RootRelation) (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    {beta endpoint : CutSource s ds}, CheckedEndpointFork host beta endpoint → ScriptJoin base beta endpoint

theorem DeclaredEndpointSynchronization.of_repair
    (includes : IncludesEndpointRepair base host) : DeclaredEndpointSynchronization base host :=
  fun fork => ScriptJoin.ofJoin (fork.joinFor includes)

private theorem endpoint_checked_join_conversion {first next : CutSource scope decls}
    (joined : ScriptJoin base first next) : SourceConversion (withScriptChanges base) first next := by
  obtain ⟨left, right, fromFirst, fromNext, scripts⟩ := joined
  have firstPath : SourceConversion (withScriptChanges base) first left :=
    fromFirst.lift id (fun move => .single (.inl
      (move.weakenRoots (nextRule := withScriptChanges base) Or.inl)))
  have nextPath : SourceConversion (withScriptChanges base) next right :=
    fromNext.lift id (fun move => .single (.inl
      (move.weakenRoots (nextRule := withScriptChanges base) Or.inl)))
  exact firstPath.trans ((.single (.inl (.root (.inr scripts))) :
    SourceConversion (withScriptChanges base) left right).trans nextPath.reverse)

/-- Recover a removed endpoint using the actual selected β and the
supplied join, with no equality-of-readings shortcut. -/
theorem expand_declaredEndpoint (included : IncludesSelectedBeta base host)
    (synchronization : DeclaredEndpointSynchronization base host)
    {source target : CutSource scope decls} (move : (declaredEndpointRules host).moves source target) :
    SourceConversion (withScriptChanges base) source target := by
  obtain ⟨beta, fork, rfl⟩ := move
  have start : SourceConversion (withScriptChanges base) fork.redex beta :=
    .single (.inl (.root (.inl (included fork.selected_beta))))
  exact start.trans (endpoint_checked_join_conversion (synchronization fork))

theorem declaredEndpoint_conversion_conservative (included : IncludesSelectedBeta base host)
    (synchronization : DeclaredEndpointSynchronization base host) (first next : ScriptClass scope decls) :
    ScriptClassConversion (withDeclaredEndpoints host base) first next ↔ ScriptClassConversion base first next := by
  apply scriptClassConversion_iff_of_root_expansions
    (old := base) (extended := withDeclaredEndpoints host base)
  · intro _ _ _ _ _ _ move
    exact .inl move
  · intro _ _ _ _ _ _ move
    rcases move with original | endpoint
    · exact .single (.inl (.root (.inl original)))
    · exact expand_declaredEndpoint included synchronization endpoint

section Scheduled

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper nextLower nextUpper : CutSource scope decls}
variable {body nextBody : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (intervalProduct context)}
variable {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}

/-- Independently reducing both endpoints and the line replays
the actual endpoint and selected β on the same new checked source. -/
theorem declaredEndpoint_replays_after_schedule (sound : RootSound base host)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (boundary : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {written : Expr .formation count scope.dimensionCount}
    (endAt : Forms host scope decls written ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩)
    (lowerSteps : ContextSteps base lower nextLower) (upperSteps : ContextSteps base upper nextUpper)
    (bodySteps : ContextSteps base body nextBody) :
    let beta := CutSource.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family nextBody)
    let endpoint := CutSource.ascribeBuilt written (if side then nextUpper else nextLower)
    let newSource := CutSource.pathApply (.pathAt family nextLower nextUpper nextBody) position
    selectedBetaMoves host newSource beta ∧ (declaredEndpointRules host).moves newSource endpoint ∧
      ContextSteps base (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) beta ∧
      ContextSteps base (.ascribeBuilt written (if side then upper else lower)) endpoint := by
  obtain ⟨beta, fromBeta⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt bodyAt
    boundary position lowerSteps upperSteps bodySteps
  obtain ⟨endpoint, fromEndpoint⟩ := declaredPath_endpoint_operands sound familyAt lowerAt upperAt bodyAt
    boundary position side atEnd endAt lowerSteps upperSteps bodySteps
  let fork : CheckedEndpointFork host _ _ :=
    ⟨family, nextLower, nextUpper, nextBody, position, beta, endpoint, rfl, ⟨_, _, rfl⟩⟩
  exact ⟨fork.selected_beta, ⟨_, fork, rfl⟩, fromBeta, fromEndpoint⟩

/-- A proper step inside the visible Path introduction commutes with
an admitted endpoint rule even when the rest of the principal
relation has been restricted to selected roots. -/
theorem declaredEndpoint_join_inside (sound : RootSound base host) (includes : IncludesDeclaredEndpoints base host)
    (excludes : ExcludesPrincipalIntro base)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (boundary : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {written : Expr .formation count scope.dimensionCount}
    (endAt : Forms host scope decls written ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩)
    {after : CutSource scope decls} (inner : ContextStep base (.pathAt family lower upper body) after) :
    ReductionJoin (ContextStep base) (.ascribeBuilt written (if side then upper else lower)) (.pathApply after position) := by
  have parts : ∃ newLower newUpper newBody, after = .pathAt family newLower newUpper newBody ∧
      ContextSteps base lower newLower ∧ ContextSteps base upper newUpper ∧ ContextSteps base body newBody := by
    cases inner with
    | root atRoot => exact (excludes atRoot True.intro).elim
    | pathLower _ _ _ step => exact ⟨_, _, _, rfl, .single step, .refl _, .refl _⟩
    | pathUpper _ _ _ step => exact ⟨_, _, _, rfl, .refl _, .single step, .refl _⟩
    | pathBody _ _ _ step => exact ⟨_, _, _, rfl, .refl _, .refl _, .single step⟩
  obtain ⟨_, _, _, rfl, lowers, uppers, bodies⟩ := parts
  obtain ⟨_, selected, _, oldPath⟩ := declaredEndpoint_replays_after_schedule sound familyAt lowerAt upperAt bodyAt
    boundary position side atEnd endAt lowers uppers bodies
  exact ⟨_, oldPath, .single (.root (includes selected))⟩

end Scheduled

section Positive

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
variable {position : Dimension scope.dimensionCount}

/-- An inhabited cube singles out the endpoint. The remaining
principal pairs require exactly the checked β/endpoint repair or
a checked alias of their endpoint type annotations. -/
theorem declaredPath_roots_join_at_site (point : context.At d)
    (repairs : IncludesEndpointRepair base host)
    (aliases : IncludesWrittenAscriptionAliases base host)
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep base) left right := by
  cases first with
  | declaredPath _ _ _ _ _ _ =>
    cases next with
    | declaredPath => exact ReductionJoin.refl _ _
    | endpoint familyAt lowAt highAt bodyAt atEnds _ side endpoint endAt =>
      exact (checkedDeclaredPathFork familyAt lowAt highAt bodyAt atEnds position side endpoint endAt).joinFor repairs
  | endpoint firstFamily firstLow firstHigh firstLine firstBoundary _ firstSide firstEnd firstType =>
    cases next with
    | declaredPath =>
      exact ((checkedDeclaredPathFork firstFamily firstLow firstHigh firstLine firstBoundary
        position firstSide firstEnd firstType).joinFor repairs).symm
    | endpoint nextFamily _ _ _ _ _ nextSide nextEnd nextType =>
      have side := endpointSide_unique point firstEnd nextEnd
      subst nextSide
      have formed := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
      cases formed
      have join := declaredPath_sameEndpoint_join (rank := writtenFormationRank) base writtenFormationRank_inj
        firstLow firstHigh firstBoundary firstSide firstType nextType
      exact join.map id (fun step =>
        step.weakenRoots (firstRule := withAscriptionAliases base host writtenFormationRank)
          (nextRule := base) (fun move => move.elim id (fun alias => aliases alias)))

/-- In particular adding endpoints to a selected β/Kan relation
does not introduce a new unsynchronized positive root pair, given
the actual repair and annotation alias steps in the joining base. -/
theorem selectedBetaKan_endpoint_root_peak (profile : FiniteKanProfile host)
    (point : context.At d) (repairs : IncludesEndpointRepair base host)
    (aliases : IncludesWrittenAscriptionAliases base host)
    {source left right : CutSource scope decls}
    (endpoint : (declaredEndpointRules host).moves source left)
    (competing : (withDeclaredEndpoints host profile.betaKanRules).moves source right) :
    ReductionJoin (ContextStep base) left right := by
  obtain ⟨_, fork, rfl⟩ := endpoint
  exact declaredPath_roots_join_at_site point repairs aliases fork.endpointStep
    (competing.elim profile.betaKan_principal declaredEndpointRules_principal)

end Positive

section EmptyGoal

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
variable {position : Dimension scope.dimensionCount}
variable {left right : CutSource scope decls}

private theorem declaredPath_reduct_weight {target : CutSource scope decls}
    (root : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) target) :
    2 ≤ target.reductionWeight := by
  cases root with
  | declaredPath _ _ _ _ _ _ => exact Nat.le_add_left _ _
  | endpoint _ _ _ _ _ _ side _ _ => exact Nat.succ_le_succ (reductionWeight_pos _)

private theorem principal_into_empty_conversion {source target : CutSource scope decls}
    (root : PrincipalRoot host source target) :
    canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass target) :=
  (ContextStep.root (rule := checkedWithNameAliasRules host)
    (.inl (checkedScriptWithCutRepair_includesPrincipal host root))).checkedNames_into_canonicalMultipleEmpty
      root.visibleNames_le

/-- A checked fixed empty goal with a convertible one-node witness
resolves any pair of declared Path choices, including opposite
endpoints. Both branches use the same actual shorter representative. -/
theorem CanonicalEmptyQuote.declaredPath_roots_join_short
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {reading : SurfaceReading scope}
    (sourceAt : Derives host (.pathApply (.pathAt family lower upper body) position) reading)
    (literal : inferredExpected reading.inferredMember = goal)
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right)
    {short : CutSource scope decls}
    (convert : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass short))
    (nameFree : short.visibleNames = 0) (one : short.reductionWeight = 1) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass left) (scriptClass right) := by
  have large : 3 < (CutSource.pathApply (.pathAt family lower upper body) position).reductionWeight := by
    simp only [reductionWeight]
    have p := reductionWeight_pos lower
    have q := reductionWeight_pos upper
    have r := reductionWeight_pos body
    omega
  have entered := CanonicalEmptyQuoteRoot.quote quote (quote.presentation.emptyFaceRoot sourceAt literal) (.inr large)
  have toQuote : canonicalMultipleCheckedEmpty host (scriptClass (.pathApply (.pathAt family lower upper body) position))
      (scriptClass quote.quote) :=
    .inr ⟨_, _, .root entered, rfl, rfl⟩
  have compact {target : CutSource scope decls}
      (root : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) target) :
      shapeCompactCanonicalCheckedEmpty host (scriptClass target) (scriptClass short) := by
    have path : CanonicalWrittenEmptyConversion host (scriptClass target) (scriptClass short) :=
      .more (.inr (principal_into_empty_conversion root)) (.more (.inl toQuote) convert)
    obtain ⟨checked⟩ := root.exact
    have bound : short.visibleNames ≤ target.visibleNames := nameFree.symm ▸ Nat.zero_le _
    have smaller : short.reductionWeight < target.reductionWeight := one.symm ▸ declaredPath_reduct_weight root
    exact lexCompactStep_into_shape (witnessedCompactStep_into_lex
      (path.compact_checked empty checked.targetAt bound smaller))
  exact ⟨_, .single (compact first), .single (compact next)⟩

theorem CanonicalEmptyQuote.declaredPath_roots_join_lexical
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {reading : SurfaceReading scope}
    (sourceAt : Derives host (.pathApply (.pathAt family lower upper body) position) reading)
    (literal : inferredExpected reading.inferredMember = goal)
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right)
    {term : LexicalTerm count scope.dimensionCount} {read : SurfaceAt scope goal.form}
    (termAt : Lexical.Checks host.lexical scope decls term ⟨goal, quote.presentation.metadata⟩ read)
    (query : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type)) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass left) (scriptClass right) := by
  have convert := quote.converts_to_checked_witness (.ascribe quote.presentation.formed termAt)
    (congrArg inferredExpected (SurfaceAt.literalReading read)) query
  exact quote.declaredPath_roots_join_short sourceAt literal first next convert rfl rfl

/-- A checked named endpoint already supplies the required short
lexical witness under the equality-of-carriers registry. This reuses
the actual written endpoint formation and conversion. -/
theorem declaredPath_named_empty_join (empty : EmptyCubeContext context)
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    {written : Expr .formation count scope.dimensionCount} {name : Nat}
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) (.ascribeBuilt written (.name name)))
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass (.ascribeBuilt written (.name name)))
      (scriptClass right) := by
  obtain ⟨⟨_, _, sourceAt, targetAt, reads⟩⟩ := first.exact
  cases targetAt with
  | ascribeBuilt offered operandAt chosen =>
    rename_i formed operand selected
    cases formed with
    | mk goal metadata =>
      let presentation := EmptyQuotePresentation.ofEqualityRegistry usesRegistry goal empty offered
      let quote := CanonicalEmptyQuote.ofPresentation presentation
      have literal : inferredExpected _ = goal :=
        (congrArg inferredExpected reads).trans (congrArg inferredExpected (SurfaceAt.literalReading selected))
      have identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type) := by
        rw [usesRegistry]
        classical
        change (if same : goal.type = goal.type then some (PathConfluenceObstruction.eqIso same) else none) = _
        exact dite_eq_left rfl
      obtain ⟨iso, isoAt, _⟩ := (operand.coerce_exact host.lexical.conversions goal.form selected).mp chosen
      cases operandAt with
      | name selectedName =>
        have lexical : ∃ result, Lexical.Checks host.lexical scope decls (.name name)
            ⟨goal, quote.presentation.metadata⟩ result :=
          ⟨_, .convert (.name selectedName) isoAt⟩
        obtain ⟨_, checked⟩ := lexical
        exact quote.declaredPath_roots_join_lexical sourceAt literal first next checked identity

end EmptyGoal

/-- The prior checked named opposite-endpoint obstruction now has
an actual whole-source join in the conservative shape calculus. -/
theorem actual_named_opposite_endpoints_join :
    ∃ (host : Host) (c : Presheaf.{0}) (n : Nat) (s : Telescope c n)
      (ds : VariableDeclarations s) (source first next : CutSource s ds),
      PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      OppositeDeclaredEndpointPair source first next ∧
      ¬ ReductionJoin (ContextStep (canonicalSourceRules host)) first next ∧
      ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass first) (scriptClass next) := by
  obtain ⟨first, next, _, oldObstruction⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (first.canonicalSource_sameRoot_cases next).resolve_left oldObstruction
  have joined := declaredPath_named_empty_join (by intro _ point; exact point.property) rfl first next
  exact ⟨_, _, _, _, _, _, _, _, first, next, opposite, oldObstruction, joined⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
