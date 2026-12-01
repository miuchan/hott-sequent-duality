import CubicalLexicalDirectQuoteShapeCompaction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A witnessed principal computation already supplies the two
arms needed to put its short target in the quotation's old
conversion class. The query at the resulting goal is unused. -/
theorem CanonicalEmptyQuote.converts_to_principal_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {source target : CutSource scope decls} {reading : SurfaceReading scope}
    (principal : PrincipalRoot host source target)
    (accepted : Derives host target reading) (literal : inferredExpected reading.inferredMember = goal)
    (eligible : 0 < source.visibleNames ∨ 3 < source.reductionWeight) :
    CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass target) := by
  obtain ⟨computation⟩ := principal.exact
  have actualTarget := sameReading computation.targetAt accepted
  have exactSource : inferredExpected computation.before.inferredMember = goal :=
    (congrArg inferredExpected (computation.reads.trans (congrArg SurfaceReading.inferredMember actualTarget))).trans literal
  have quotation := CanonicalEmptyQuoteRoot.quote quote
    (quote.presentation.emptyFaceRoot computation.sourceAt exactSource) eligible
  have oldQuote : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote.quote) :=
    .inr ⟨_, _, .root quotation, rfl, rfl⟩
  have move : ContextStep (checkedWithNameAliasRules host) source target :=
    .root (.inl (checkedScriptWithCutRepair_includesPrincipal host principal))
  have oldTarget := move.checkedNames_into_canonicalMultipleEmpty principal.visibleNames_le
  exact .more (.inr oldQuote) (.single (.inl oldTarget))

/-- Two longer representatives each compact directly to the chosen
principal target at the exact empty-face goal. -/
theorem CanonicalEmptyQuote.steps_to_principal_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {changed source small : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    (principal : PrincipalRoot host source small)
    (accepted : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (eligible : 0 < source.visibleNames ∨ 3 < source.reductionWeight)
    (names : small.visibleNames = 0) (short : small.reductionWeight < 3)
    (shorter : small.reductionWeight < changed.reductionWeight) :
    shapeCompactCanonicalCheckedEmpty host (scriptClass quote.quote) (scriptClass small) ∧
      shapeCompactCanonicalCheckedEmpty host (scriptClass changed) (scriptClass small) := by
  have towardWitness := quote.converts_to_principal_witness principal accepted literal eligible
  have otherPath : CanonicalWrittenEmptyConversion host (scriptClass changed) (scriptClass small) :=
    (CanonicalWrittenEmptyConversion.symm conversion).trans towardWitness
  have bound (term : CutSource scope decls) : small.visibleNames ≤ term.visibleNames :=
    names.symm ▸ Nat.zero_le term.visibleNames
  have left := towardWitness.compact_checked empty quote.presentation.checks (bound _)
    (quote.reductionWeight_eq_three.symm ▸ short)
  cases conversion.checked_goal_on_empty empty quote.presentation.checks with
  | equation _ _ checked _ =>
    have right := otherPath.compact_checked empty checked (bound _) shorter
    exact ⟨lexCompactStep_into_shape (witnessedCompactStep_into_lex left),
      lexCompactStep_into_shape (witnessedCompactStep_into_lex right)⟩

/-- A principal short witness resolves every old converted
representative at this goal, including those with the same weight
and order of cuts. -/
theorem CanonicalEmptyQuote.join_converted_at_principal_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {changed source small : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    (principal : PrincipalRoot host source small)
    (accepted : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (eligible : 0 < source.visibleNames ∨ 3 < source.reductionWeight)
    (names : small.visibleNames = 0) (short : small.reductionWeight < 3) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  rcases quote.shapeJoin_or_variableCut_of_conversion conversion with joined | pending
  · exact joined
  obtain ⟨left, right⟩ := quote.steps_to_principal_witness conversion principal accepted literal eligible names short
    (pending.weight_eq_three.symm ▸ short)
  exact ⟨_, .single left, .single right⟩

/-- A checked ordinary application whose body is any enacted variable
gives a weight-two witness at the exact formed pullback. The only
conversion used is the argument's original selected conversion at
the binder. The index can select the fresh or a captured variable. -/
theorem CanonicalEmptyQuote.join_converted_at_lambda_variable
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {changed operand : CutSource scope decls}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    {domain : Small context} (head : Derivation context domain) (index : Fin (count + 1))
    {argument : SurfaceReading scope} {selected : SurfaceAt scope head}
    (argumentAt : Derives host operand argument)
    (chosen : argument.coerce host.lexical.conversions head = some selected)
    (script : LexicalTerm count scope.dimensionCount)
    (formed : inferredExpected (((decls.termExtension head).readVariable index).pull scope
      (SubstitutionContext.singleTerm decls head script selected.member).geometry.map).inferredMember = goal) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  have bodyAt : Derives host (.variable index) ((decls.termExtension head).readVariable index) :=
    .variable _ index
  have principal := PrincipalRoot.lambda bodyAt argumentAt chosen script
  have shortAt := Derives.cut (ctx := SubstitutionContext.singleTerm decls head script selected.member) bodyAt
  have large : 3 < (CutSource.apply (.lambda head (.variable index)) operand).reductionWeight := by
    change 3 < 2 + operand.reductionWeight + 1
    have positive := reductionWeight_pos operand
    omega
  exact quote.join_converted_at_principal_witness conversion principal shortAt formed (.inr large) rfl
    (by decide : 2 < 3)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyPrincipalWitnessExample

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private def falseFace : Face terminal where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev ambient := falseFace.context
private abbrev site := Telescope.face (Telescope.empty terminal) falseFace
private abbrev decls := VariableDeclarations.default site
private theorem empty : EmptyCubeContext ambient := fun point => point.property

private def naturals : Small ambient := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def binder : ExpectedType ambient := ⟨naturals, .given naturals⟩
private def alternative : ExpectedType ambient := ⟨_, .pull (.given naturals) (Map.identityMap ambient)⟩
private abbrev bare : CutSource site decls := emptyVariableCut decls alternative empty
private def bareRead : SurfaceReading site := emptyVariableReading decls alternative empty
private def bareGoal : ExpectedType ambient := inferredExpected bareRead.inferredMember
private def goal : ExpectedType ambient := inferredExpected (emptyVariableReading decls binder empty).inferredMember
private abbrev bareCode : Expr .formation 0 site.dimensionCount := .name 0
private abbrev goalCode : Expr .formation 0 site.dimensionCount := .name 1
private abbrev target : CutSource site decls := .ascribeBuilt goalCode bare
private abbrev source : CutSource site decls := .ascribeBuilt goalCode (.ascribeBuilt bareCode bare)

private def pullDepth : {c : Presheaf.{0}} → {type : Small c} → Derivation c type → Nat
  | _, _, .pull inner _ => pullDepth inner + 1
  | _, _, _ => 0

private theorem cutDepth (needed : ExpectedType ambient) :
    pullDepth (emptyVariableReading decls needed empty).formation = pullDepth needed.form + 2 := by
  let bound := (decls.termExtension needed.form).readVariable 0
  let projection := (emptyVariableContext decls needed empty).geometry.map
  exact congrArg (fun member : InferredMember ambient => pullDepth member.formation) (bound.pull_reading site projection)

private theorem goalDepth : pullDepth goal.form = 2 := cutDepth binder
private theorem bareDepth : pullDepth bareGoal.form = 3 := cutDepth alternative

private noncomputable def policy : Conversions where
  query first next := by
    classical
    exact if pullDepth first = 2 ∧ pullDepth next = 2 then none else registry.query first next

private theorem lookup {first next : Small ambient} (initial : Derivation ambient first)
    (expected : Derivation ambient next) (openQuery : ¬ (pullDepth initial = 2 ∧ pullDepth expected = 2))
    (same : first = next) : policy.query initial expected = some (eqIso same) := by
  classical
  change (if pullDepth initial = 2 ∧ pullDepth expected = 2 then none else registry.query initial expected) = _
  rw [ite_eq_right openQuery]
  change (if equal : first = next then some (eqIso equal) else none) = _
  exact dite_eq_left same

private def argumentReading {n} (scope : Telescope ambient n) : SurfaceReading scope :=
  .ofDecorated (.given binder.form (emptySystem empty))

private noncomputable def fixture : Host where
  lexical := {
    conversions := policy
    typeName {c} {_} _ label := by
      classical
      exact if equal : c = ambient then some (equal.symm ▸ (if label = 0 then bareGoal else goal)) else none
    termName {c} {_} scope _ := by
      classical
      by_cases equal : c = ambient
      · subst c
        exact some (argumentReading scope)
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem bareOffered : Forms fixture site decls bareCode ⟨bareGoal, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem goalOffered : Forms fixture site decls goalCode ⟨goal, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem goalRefused : fixture.lexical.conversions.query goal.form goal.form = none := by
  classical
  change (if pullDepth goal.form = 2 ∧ pullDepth goal.form = 2 then none else registry.query goal.form goal.form) = none
  exact ite_eq_left ⟨goalDepth, goalDepth⟩

private noncomputable def canonical : CanonicalEmptyQuote fixture decls goal empty := by
  let equal := emptyVariableReading_type decls goal empty
  have allowed : ¬ (pullDepth (emptyVariableReading decls goal empty).formation = 2 ∧ pullDepth goal.form = 2) := by
    rw [cutDepth, goalDepth]
    decide
  exact .ofPresentation ⟨goalCode, none, goalOffered, eqIso equal, lookup _ _ allowed equal⟩

private theorem bareAt : Derives fixture bare bareRead :=
  emptyVariableCut_checked fixture decls alternative empty

private theorem innerErase : IdentityAscriptionRoot fixture (.ascribeBuilt bareCode bare) bare := by
  let atGoal : SurfaceAt site bareGoal.form := ⟨bareRead.member, bareRead.term, rfl⟩
  have allowed : ¬ (pullDepth bareGoal.form = 2 ∧ pullDepth bareGoal.form = 2) := by rw [bareDepth]; decide
  exact @IdentityAscriptionRoot.erase fixture ambient 0 site decls bareGoal bareCode none bare atGoal
    bareOffered bareAt (lookup _ _ allowed rfl)

private theorem competing : ContextStep (checkedWithNameAliasRules fixture) source target :=
  .ascribeBuilt goalCode (.root (.inl (.inl (.inl (.inl (.inl (.inr innerErase)))))))

private theorem bareCarrier : bareRead.type = goal.type :=
  (emptyVariableReading_type decls alternative empty).trans
    ((naturals.reindex_identity).trans (emptyVariableReading_type decls binder empty).symm)

private theorem quotation : CanonicalEmptyQuoteRoot fixture source canonical.quote := by
  let selected : SurfaceAt site goal.form := ⟨_, .convert goal.form (eqIso bareCarrier) bareRead.term, rfl⟩
  have allowed : ¬ (pullDepth bareRead.formation = 2 ∧ pullDepth goal.form = 2) := by
    change ¬ (pullDepth bareGoal.form = 2 ∧ pullDepth goal.form = 2)
    rw [bareDepth, goalDepth]
    decide
  have chosen : bareRead.coerce policy goal.form = some selected :=
    (bareRead.coerce_exact _ _ selected).mpr ⟨_, lookup _ _ allowed bareCarrier, rfl⟩
  have typedTarget : Derives fixture target (.ofDecorated selected.term) := .ascribeBuilt goalOffered bareAt chosen
  obtain ⟨_, accepted, same⟩ := (competing.toEquality (checkedWithNameAliasRules_sound fixture)).symm.transport typedTarget
  exact .quote canonical (canonical.presentation.emptyFaceRoot accepted
    ((congrArg inferredExpected same.symm).trans (congrArg inferredExpected (SurfaceAt.literalReading selected))))
    (.inr (by decide : 3 < 4))

private abbrev input : CutSource site decls := .name 7
private def selected : SurfaceAt site binder.form :=
  ⟨_, .convert binder.form (FibrantIso.identity binder.type) (argumentReading site).term, rfl⟩

private theorem inputAt : Derives fixture input (argumentReading site) :=
  .name (by classical simp [fixture])

private theorem chosenArgument : (argumentReading site).coerce policy binder.form = some selected := by
  have chosen := lookup (argumentReading site).formation binder.form (by
    change ¬ (0 = 2 ∧ 0 = 2)
    decide) rfl
  exact ((argumentReading site).coerce_exact _ _ selected).mpr ⟨_, chosen, rfl⟩

private theorem betaGoal :
    inferredExpected (((decls.termExtension binder.form).readVariable 0).pull site
      (SubstitutionContext.singleTerm decls binder.form (.name 0) selected.member).geometry.map).inferredMember = goal := by
  have member : selected.member = emptySystem empty := empty_sections_equal empty _ _
  exact congrArg (fun argument : Section binder.type =>
    inferredExpected (((decls.termExtension binder.form).readVariable 0).pull site
      (SubstitutionContext.singleTerm decls binder.form (.name 0) argument).geometry.map).inferredMember) member

private theorem differentScripts : ¬ ScriptEquivalent canonical.quote target := by
  intro same
  change ScriptEquivalent
    (.ascribeBuilt canonical.presentation.written (emptyVariableCut decls goal empty)) target at same
  obtain ⟨child, shape, scripts⟩ := same.ascriptionShape
  have children := (CutSource.ascribeBuilt.inj shape).2
  subst child
  have readings := Option.some.inj ((emptyVariableCut_checked fixture decls goal empty).accepts.symm.trans
    ((scripts.eliminate_eq fixture).trans bareAt.accepts))
  have equal := congrArg (fun read : SurfaceReading site => pullDepth read.formation) readings
  change pullDepth (emptyVariableReading decls goal empty).formation = pullDepth bareGoal.form at equal
  rw [cutDepth, goalDepth, bareDepth] at equal
  omega

private abbrev beta : CutSource site decls :=
  .cut (SubstitutionContext.singleTerm decls binder.form (.name 0) selected.member) (.variable (0 : Fin 1))

private abbrev lambdaApplication : CutSource site decls :=
  .apply (.lambda binder.form (.variable (0 : Fin 1))) input

/-- Both actual mixed branches have the same three-node structural
rank. The registry deliberately declines the common goal's reflexive
query, but a separate checked beta contraction yields the common
short witness at that exact goal. -/
theorem actual_missing_goal_query_joins :
    fixture.lexical.conversions.query goal.form goal.form = none ∧
      CanonicalEmptyQuoteRoot fixture source canonical.quote ∧
      ContextStep (checkedWithNameAliasRules fixture) source target ∧
      canonical.quote.lexRank = target.lexRank ∧
      ¬ ScriptEquivalent canonical.quote target ∧
      PrincipalRoot fixture lambdaApplication beta ∧
      shapeCompactCanonicalCheckedEmpty fixture (scriptClass canonical.quote) (scriptClass beta) ∧
      shapeCompactCanonicalCheckedEmpty fixture (scriptClass target) (scriptClass beta) := by
  have installed : canonicalMultipleCheckedEmpty fixture (scriptClass source) (scriptClass canonical.quote) :=
    .inr ⟨_, _, .root quotation, rfl, rfl⟩
  have moved := competing.checkedNames_into_canonicalMultipleEmpty (Nat.le_refl _)
  have before : CanonicalWrittenEmptyConversion fixture (scriptClass canonical.quote) (scriptClass target) :=
    .more (.inr installed) (.single (.inl moved))
  have betaStep : PrincipalRoot fixture lambdaApplication beta :=
    .lambda (.variable _ (0 : Fin 1)) inputAt chosenArgument (.name 0)
  have below := canonical.steps_to_principal_witness before betaStep (.cut (.variable _ (0 : Fin 1)))
    betaGoal (.inr (by decide : 3 < 4)) rfl (by decide : 2 < 3) (by decide : 2 < 3)
  exact ⟨goalRefused, quotation, competing, rfl, differentScripts, betaStep, below⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyPrincipalWitnessExample
