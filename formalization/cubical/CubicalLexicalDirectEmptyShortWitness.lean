import CubicalLexicalDirectQuoteShapeCompaction
import CubicalLexicalDirectEmptyQuoteCutGeometry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem build_identity_ascription {goal : ExpectedType context}
    {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formation : Forms host scope decls written ⟨goal, metadata⟩)
    {body : CutSource scope decls} {reading : SurfaceReading scope} (checked : Derives host body reading)
    (literal : inferredExpected reading.inferredMember = goal)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type)) :
    ∃ after, Derives host (.ascribeBuilt written body) after ∧ inferredExpected after.inferredMember = goal ∧
      IdentityAscriptionRoot host (.ascribeBuilt written body) body := by
  cases literal
  let given : SurfaceAt scope reading.formation := ⟨reading.member, reading.term, rfl⟩
  have erased : IdentityAscriptionRoot host (.ascribeBuilt written body) body :=
    @IdentityAscriptionRoot.erase host context count scope decls (inferredExpected reading.inferredMember) written
      metadata body given formation checked identity
  obtain ⟨computation⟩ := erased.exact
  have exactBody := sameReading computation.targetAt checked
  exact ⟨_, computation.sourceAt, congrArg inferredExpected
    (computation.reads.trans (congrArg SurfaceReading.inferredMember exactBody)), erased⟩

/-- Three checked identity ascriptions give a source large enough
to quote. The other arm of this actual written peak erases them,
so the shorter representative belongs to the original conversion. -/
theorem CanonicalEmptyQuote.converts_to_checked_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {small : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type)) :
    CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass small) := by
  obtain ⟨_, oneAt, oneGoal, one⟩ := build_identity_ascription quote.presentation.formed checked literal identity
  obtain ⟨_, twoAt, twoGoal, two⟩ := build_identity_ascription quote.presentation.formed oneAt oneGoal identity
  obtain ⟨_, threeAt, threeGoal, three⟩ := build_identity_ascription quote.presentation.formed twoAt twoGoal identity
  have larger : 3 < (CutSource.ascribeBuilt quote.presentation.written
      (.ascribeBuilt quote.presentation.written (.ascribeBuilt quote.presentation.written small))).reductionWeight := by
    change 3 < small.reductionWeight + 1 + 1 + 1
    have positive := reductionWeight_pos small
    omega
  have quotation : CanonicalEmptyQuoteRoot host _ quote.quote :=
    .quote quote (quote.presentation.emptyFaceRoot threeAt threeGoal) (.inr larger)
  have old : canonicalMultipleCheckedEmpty host _ (scriptClass quote.quote) :=
    .inr ⟨_, _, .root quotation, rfl, rfl⟩
  exact .more (.inr old) (.more (.inl three.retainedCanonical)
    (.more (.inl two.retainedCanonical) (.single (.inl one.retainedCanonical))))

/-- A shorter representative at the same formation joins any two
longer terms certified by the given old conversion. -/
theorem CanonicalEmptyQuote.join_of_conversion_at_short_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {changed small : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    (checked : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type))
    (names : small.visibleNames = 0) (shortQuote : small.reductionWeight < 3)
    (shortChanged : small.reductionWeight < changed.reductionWeight) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  have left := quote.converts_to_checked_witness checked literal identity
  have right : CanonicalWrittenEmptyConversion host (scriptClass changed) (scriptClass small) :=
    (CanonicalWrittenEmptyConversion.symm conversion).trans left
  have namesBound (term : CutSource scope decls) : small.visibleNames ≤ term.visibleNames :=
    names.symm ▸ Nat.zero_le term.visibleNames
  have quoteCompacts := left.compact_checked empty quote.presentation.checks (namesBound _)
    (quote.reductionWeight_eq_three.symm ▸ shortQuote)
  cases conversion.checked_goal_on_empty empty quote.presentation.checks with
  | equation _ _ targetAt _ =>
    have targetCompacts := right.compact_checked empty targetAt (namesBound _) shortChanged
    exact ⟨_, .single (lexCompactStep_into_shape (witnessedCompactStep_into_lex quoteCompacts)),
      .single (lexCompactStep_into_shape (witnessedCompactStep_into_lex targetCompacts))⟩

/-- A single shorter checked witness resolves every converted
representative of the canonical quotation at this goal. -/
theorem CanonicalEmptyQuote.join_converted_at_supported_goal
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {changed small : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    (checked : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type))
    (names : small.visibleNames = 0) (short : small.reductionWeight < 3) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  rcases quote.shapeJoin_or_variableCut_of_conversion conversion with joined | residual
  · exact joined
  · exact quote.join_of_conversion_at_short_witness conversion checked literal identity names short
      (residual.weight_eq_three.symm ▸ short)

/-- An actual mixed fork supplies the old conversion between its branches. -/
theorem CanonicalEmptyQuote.join_at_short_witness
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {source changed small : CutSource scope decls} {reading : SurfaceReading scope}
    (quotation : CanonicalEmptyQuoteRoot host source quote.quote)
    (competing : ContextStep (checkedWithNameAliasRules host) source changed)
    (competingNames : changed.visibleNames ≤ source.visibleNames)
    (checked : Derives host small reading) (literal : inferredExpected reading.inferredMember = goal)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type))
    (names : small.visibleNames = 0) (shortQuote : small.reductionWeight < 3)
    (shortChanged : small.reductionWeight < changed.reductionWeight) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  have quoteEdge : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote.quote) :=
    .inr ⟨_, _, .root quotation, rfl, rfl⟩
  have otherEdge := competing.checkedNames_into_canonicalMultipleEmpty competingNames
  exact quote.join_of_conversion_at_short_witness (.more (.inr quoteEdge) (.single (.inl otherEdge)))
    checked literal identity names shortQuote shortChanged

/-- A checked lexical operand at the exact goal supplies a weight-one
representative. The competing variable cut can have any source
telescope, variable index, and actual interpreting geometry. -/
theorem CanonicalEmptyQuote.variableCut_join_at_lexical_witness
    (ctx : SubstitutionContext) (index : Fin ctx.n) {goal : ExpectedType ctx.new}
    {empty : EmptyCubeContext ctx.new} (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {source : CutSource ctx.target ctx.targetDecls} {written : Expr .formation ctx.m ctx.target.dimensionCount}
    (quotation : CanonicalEmptyQuoteRoot host source quote.quote)
    (competing : ContextStep (checkedWithNameAliasRules host) source (.ascribeBuilt written (.cut ctx (.variable index))))
    (competingNames : (CutSource.ascribeBuilt written (.cut ctx (.variable index))).visibleNames ≤ source.visibleNames)
    {term : LexicalTerm ctx.m ctx.target.dimensionCount} {read : SurfaceAt ctx.target goal.form}
    (checked : Lexical.Checks host.lexical ctx.target ctx.targetDecls term ⟨goal, quote.presentation.metadata⟩ read)
    (identity : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type)) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote)
      (scriptClass (.ascribeBuilt written (.cut ctx (.variable index)))) :=
  quote.join_at_short_witness quotation competing competingNames (.ascribe quote.presentation.formed checked)
    (congrArg inferredExpected (SurfaceAt.literalReading read)) identity rfl (by decide : 1 < 3) (by decide : 1 < 3)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyShortWitnessExample

open FormationCompiler (Derivation)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private def noFace : Face terminal where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev base := noFace.context
private abbrev site := Telescope.face (Telescope.empty terminal) noFace
private abbrev decls := VariableDeclarations.default site
private theorem empty : EmptyCubeContext base := fun point => point.property

private def natAt : Small base := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private def seed : ExpectedType base := ⟨_, .pull (.given natAt) (Map.identityMap base)⟩
private abbrev bare : CutSource site decls := emptyVariableCut decls seed empty
private def reading : SurfaceReading site := emptyVariableReading decls seed empty
private def bareGoal : ExpectedType base := inferredExpected reading.inferredMember
private def goal : ExpectedType base := ⟨reading.type, .given reading.type⟩
private abbrev oldCode : Expr .formation 0 site.dimensionCount := .name 0
private abbrev newCode : Expr .formation 0 site.dimensionCount := .name 1
private abbrev target : CutSource site decls := .ascribeBuilt newCode bare
private abbrev source : CutSource site decls := .ascribeBuilt newCode (.ascribeBuilt oldCode bare)

private def named {n : Nat} (scope : Telescope base n) : SurfaceReading scope :=
  .ofDecorated (.given goal.form (emptySystem empty))

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ label := by
      classical
      exact if equal : c = base then some (equal.symm ▸ (if label = 0 then bareGoal else goal)) else none
    termName {c} {_} scope _ := by
      classical
      by_cases equal : c = base
      · subst c
        exact some (named scope)
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem bareAt : Derives fixture bare reading := emptyVariableCut_checked fixture decls seed empty

private theorem bareOffered : Forms fixture site decls oldCode ⟨bareGoal, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem goalOffered : Forms fixture site decls newCode ⟨goal, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem identityAt (first next : Derivation base reading.type) :
    fixture.lexical.conversions.query first next = some (FibrantIso.identity reading.type) := by
  classical
  change (if equal : reading.type = reading.type then some (eqIso equal) else none) = some (FibrantIso.identity _)
  exact dite_eq_left rfl

private noncomputable def canonical : CanonicalEmptyQuote fixture decls goal empty :=
  .ofPresentation (EmptyQuotePresentation.ofEqualityRegistry rfl goal empty goalOffered)

private theorem innerIdentity : IdentityAscriptionRoot fixture (.ascribeBuilt oldCode bare) bare := by
  obtain ⟨_, _, _, erase⟩ := build_identity_ascription bareOffered bareAt rfl (identityAt _ _)
  exact erase

private theorem competing : ContextStep (checkedWithNameAliasRules fixture) source target :=
  .ascribeBuilt newCode (.root (.inl (.inl (.inl (.inl (.inl (.inr innerIdentity)))))))

private theorem quotation : CanonicalEmptyQuoteRoot fixture source canonical.quote := by
  let converted : SurfaceAt site goal.form :=
    ⟨_, .convert goal.form (FibrantIso.identity goal.type) reading.term, rfl⟩
  have chooses : reading.coerce fixture.lexical.conversions goal.form = some converted :=
    (reading.coerce_exact _ _ converted).mpr ⟨_, identityAt _ _, rfl⟩
  have checked : Derives fixture target (.ofDecorated converted.term) :=
    .ascribeBuilt goalOffered bareAt chooses
  obtain ⟨_, accepted, same⟩ := (competing.toEquality (checkedWithNameAliasRules_sound fixture)).symm.transport checked
  exact .quote canonical (canonical.presentation.emptyFaceRoot accepted
    ((congrArg inferredExpected same.symm).trans (congrArg inferredExpected (SurfaceAt.literalReading converted))))
    (.inr (by decide : 3 < 4))

private def pullDepth : {c : Presheaf.{0}} → {type : Small c} → Derivation c type → Nat
  | _, _, .pull inner _ => pullDepth inner + 1
  | _, _, _ => 0

private theorem cutDepth (needed : ExpectedType base) :
    pullDepth (emptyVariableReading decls needed empty).formation = pullDepth needed.form + 2 := by
  let bound := (decls.termExtension needed.form).readVariable 0
  let projection := (emptyVariableContext decls needed empty).geometry.map
  exact congrArg (fun member : InferredMember base => pullDepth member.formation) (bound.pull_reading site projection)

private theorem noTargetIdentity : ¬ IdentityAscriptionRoot fixture target bare := by
  intro identity
  cases identity with
  | erase presented accepted query =>
    rename_i selected
    have same := Option.some.inj (presented.accepts.symm.trans goalOffered.accepts)
    cases same
    have actual := sameReading accepted bareAt
    have formed := (congrArg inferredExpected (congrArg SurfaceReading.inferredMember actual.symm)).trans
      (congrArg inferredExpected (SurfaceAt.literalReading selected))
    have depths := congrArg (fun expected : ExpectedType base => pullDepth expected.form) formed
    change pullDepth (emptyVariableReading decls seed empty).formation = 0 at depths
    rw [cutDepth] at depths
    omega

private theorem differentScripts : ¬ ScriptEquivalent canonical.quote target := by
  intro same
  change ScriptEquivalent
    (.ascribeBuilt canonical.presentation.written (emptyVariableCut decls goal empty)) target at same
  obtain ⟨child, shape, scripts⟩ := same.ascriptionShape
  have children := (CutSource.ascribeBuilt.inj shape).2
  subst child
  have depths := Option.some.inj ((emptyVariableCut_checked fixture decls goal empty).accepts.symm.trans
    ((scripts.eliminate_eq fixture).trans bareAt.accepts))
  have equal := congrArg (fun read : SurfaceReading site => pullDepth read.formation) depths
  change pullDepth (emptyVariableReading decls goal empty).formation =
    pullDepth (emptyVariableReading decls seed empty).formation at equal
  rw [cutDepth, cutDepth] at equal
  change 0 + 2 = 1 + 2 at equal
  omega

/-- The two tied branches really check, but the competing variable
cut cannot erase its final ascription and differs from the canonical
cut modulo scripts. A separate checked lexical name gives a common
weight-one representative by the conservative compaction. -/
theorem actual_nonerasable_variableCut_joins :
    CanonicalEmptyQuoteRoot fixture source canonical.quote ∧
      ContextStep (checkedWithNameAliasRules fixture) source target ∧
      canonical.quote.lexRank = target.lexRank ∧ ¬ ScriptEquivalent canonical.quote target ∧
      ¬ IdentityAscriptionRoot fixture target bare ∧
      ReductionJoin (shapeCompactCanonicalCheckedEmpty fixture) (scriptClass canonical.quote) (scriptClass target) := by
  have lexical : ∃ atGoal, Lexical.Checks fixture.lexical site decls (.name 7)
      ⟨goal, canonical.presentation.metadata⟩ atGoal := by
    exact ⟨_, .convert (.name (reading := named site) (by classical simp [fixture])) (identityAt _ _)⟩
  obtain ⟨_, checked⟩ := lexical
  exact ⟨quotation, competing, rfl, differentScripts, noTargetIdentity,
    canonical.variableCut_join_at_lexical_witness (emptyVariableContext decls seed empty) (0 : Fin 1)
      quotation competing (Nat.le_refl _) checked (identityAt _ _)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyShortWitnessExample
