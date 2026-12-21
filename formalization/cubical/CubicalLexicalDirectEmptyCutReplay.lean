import CubicalLexicalDirectQuoteShapeCompaction
import CubicalLexicalDirectEmptyQuoteCutGeometry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {ctx : SubstitutionContext}

/-- Fill a fixed interpreted mixed cut at the script quotient. -/
def cutScriptClass (ctx : SubstitutionContext) :
    ScriptClass ctx.source ctx.sourceDecls → ScriptClass ctx.target ctx.targetDecls :=
  Quotient.lift (fun body => scriptClass (.cut ctx body))
    (fun _ _ same => Quotient.sound (same.fixedCut ctx))

@[simp] theorem cutScriptClass_weight (value : ScriptClass ctx.source ctx.sourceDecls) :
    scriptClassWeight (cutScriptClass ctx value) = scriptClassWeight value + 1 := by
  induction value using Quotient.inductionOn
  rfl

@[simp] theorem cutScriptClass_names (value : ScriptClass ctx.source ctx.sourceDecls) :
    visibleNamesOnClass (cutScriptClass ctx value) = visibleNamesOnClass value := by
  induction value using Quotient.inductionOn
  rfl

theorem QuotientScriptStep.underCut {rules : RootRelation} {first next : ScriptClass ctx.source ctx.sourceDecls}
    (step : QuotientScriptStep rules first next) :
    QuotientScriptStep rules (cutScriptClass ctx first) (cutScriptClass ctx next) := by
  obtain ⟨_, _, written, rfl, rfl⟩ := step
  exact ⟨_, _, .cut ctx written, rfl, rfl⟩

/-- The same mixed cut retains each oriented step of the combined
calculus. Neither weight filtering nor the name count loses steps. -/
theorem CanonicalMultipleEmptyStepFor.underCut {base : RootRelation}
    {first next : ScriptClass ctx.source ctx.sourceDecls}
    (step : CanonicalMultipleEmptyStepFor base host first next) :
    CanonicalMultipleEmptyStepFor base host (cutScriptClass ctx first) (cutScriptClass ctx next) := by
  rcases step with ⟨prior, names, mass⟩ | quote
  · exact .inl ⟨prior.underCut, by simpa using names, by simpa using Nat.add_le_add_right mass 1⟩
  · exact .inr quote.underCut

theorem CanonicalWrittenEmptyConversion.underCut {first next : ScriptClass ctx.source ctx.sourceDecls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    CanonicalWrittenEmptyConversion host (cutScriptClass ctx first) (cutScriptClass ctx next) :=
  path.lift (cutScriptClass ctx) (fun edge =>
    .single (edge.imp CanonicalMultipleEmptyStepFor.underCut CanonicalMultipleEmptyStepFor.underCut))

/-- An arbitrary existing reduction inside a written mixed cut
gives a target-side quotation witness. The check is replayed from
the actual reduced operand through the interpreted map. -/
theorem CanonicalEmptyQuote.cut_reduct_conversion
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {source next : CutSource ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (path : CanonicalWrittenEmptyConversion host (scriptClass source) (scriptClass next))
    (read : Derives host next reading)
    (formation : inferredExpected (reading.pull ctx.target ctx.geometry.map).inferredMember = goal)
    (eligible : 0 < source.visibleNames ∨ 2 < source.reductionWeight) :
    CanonicalEmptyQuoteRoot host (.cut ctx source) quote.quote ∧
      CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass (.cut ctx next)) := by
  have underCut := CanonicalWrittenEmptyConversion.underCut (ctx := ctx) path
  have reversed := CanonicalWrittenEmptyConversion.symm underCut
  have nextAt := Derives.cut (ctx := ctx) read
  cases reversed.checked_goal_on_empty empty nextAt with
  | equation _ actualNext firstAt same =>
    have exactGoal := same.symm.trans
      ((congrArg (fun observed : SurfaceReading ctx.target => inferredExpected observed.inferredMember)
        (sameReading actualNext nextAt)).trans formation)
    have rank : 0 < (CutSource.cut ctx source).visibleNames ∨ 3 < (CutSource.cut ctx source).reductionWeight :=
      eligible.imp id (fun mass => Nat.succ_lt_succ mass)
    have root := CanonicalEmptyQuoteRoot.quote quote (quote.presentation.emptyFaceRoot firstAt exactGoal) rank
    have edge : canonicalMultipleCheckedEmpty host (scriptClass (.cut ctx source)) (scriptClass quote.quote) :=
      .inr ⟨_, _, .root root, rfl, rfl⟩
    exact ⟨root, (.single (.inr edge) : CanonicalWrittenEmptyConversion host
      (scriptClass quote.quote) (scriptClass (.cut ctx source))).trans underCut⟩

private theorem CanonicalEmptyQuote.pulled_goal {oldGoal : ExpectedType ctx.old} {oldEmpty : EmptyCubeContext ctx.old}
    (sourceQuote : CanonicalEmptyQuote host ctx.sourceDecls oldGoal oldEmpty) :
    inferredExpected (sourceQuote.presentation.reading.pull ctx.target ctx.geometry.map).inferredMember =
      ⟨oldGoal.type.reindex ctx.geometry.map, .pull oldGoal.form ctx.geometry.map⟩ := by
  rw [sourceQuote.presentation.reading.pull_reading ctx.target ctx.geometry.map]
  have nativeFormation : inferredExpected sourceQuote.presentation.reading.inferredMember = oldGoal :=
    congrArg inferredExpected sourceQuote.presentation.reading_exact
  exact congrArg (fun (formed : ExpectedType ctx.old) =>
    (⟨formed.type.reindex ctx.geometry.map, .pull formed.form ctx.geometry.map⟩ : ExpectedType ctx.new)) nativeFormation

/-- Independent quotation restoration after the actual map
reconciles a pulled source quotation with the target quotation. -/
theorem CanonicalEmptyQuote.pulled_quote_step {oldGoal : ExpectedType ctx.old}
    {oldEmpty : EmptyCubeContext ctx.old} (sourceQuote : CanonicalEmptyQuote host ctx.sourceDecls oldGoal oldEmpty)
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (targetQuote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    (formation : (⟨oldGoal.type.reindex ctx.geometry.map, .pull oldGoal.form ctx.geometry.map⟩ : ExpectedType ctx.new) = goal) :
    CanonicalEmptyQuoteRoot host (.cut ctx sourceQuote.quote) targetQuote.quote :=
  .quote targetQuote (targetQuote.presentation.emptyFaceRoot (.cut sourceQuote.presentation.checks)
    (sourceQuote.pulled_goal.trans formation))
    (.inr (by decide : 3 < 4))

/-- A local quotient replacement and independent target
restoration compose through the actual interpreted mixed cut. -/
theorem CanonicalEmptyQuote.pulled_conversion {oldGoal : ExpectedType ctx.old}
    {oldEmpty : EmptyCubeContext ctx.old} (sourceQuote : CanonicalEmptyQuote host ctx.sourceDecls oldGoal oldEmpty)
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (targetQuote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {source : CutSource ctx.source ctx.sourceDecls}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass source) (scriptClass sourceQuote.quote))
    (formation : (⟨oldGoal.type.reindex ctx.geometry.map, .pull oldGoal.form ctx.geometry.map⟩ : ExpectedType ctx.new) = goal) :
    CanonicalWrittenEmptyConversion host (scriptClass (.cut ctx source)) (scriptClass targetQuote.quote) := by
  have quote := sourceQuote.pulled_quote_step (ctx := ctx) targetQuote formation
  exact (CanonicalWrittenEmptyConversion.underCut (ctx := ctx) conversion).trans
    (.single (.inl (.inr ⟨_, _, .root quote, rfl, rfl⟩)))

private theorem canonicalInnerEligible {source target : CutSource ctx.source ctx.sourceDecls}
    (inner : CanonicalEmptyQuoteRoot host source target) : 0 < source.visibleNames ∨ 2 < source.reductionWeight := by
  cases inner with
  | quote _ _ eligible => exact eligible.imp id (fun mass => Nat.lt_trans (by decide : 2 < 3) mass)

/-- At an actual cut the inner and outer quotations form a literal
diamond. The target type can be restored independently at the
literal pulled formation. -/
theorem CanonicalEmptyQuote.pulled_quote_diamond {oldGoal : ExpectedType ctx.old}
    {oldEmpty : EmptyCubeContext ctx.old} (sourceQuote : CanonicalEmptyQuote host ctx.sourceDecls oldGoal oldEmpty)
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (targetQuote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {source : CutSource ctx.source ctx.sourceDecls}
    (inner : CanonicalEmptyQuoteRoot host source sourceQuote.quote)
    (formation : (⟨oldGoal.type.reindex ctx.geometry.map, .pull oldGoal.form ctx.geometry.map⟩ : ExpectedType ctx.new) = goal) :
    ContextStep (canonicalEmptyQuoteRules host) (.cut ctx source) (.cut ctx sourceQuote.quote) ∧
      CanonicalEmptyQuoteRoot host (.cut ctx source) targetQuote.quote ∧
      CanonicalEmptyQuoteRoot host (.cut ctx sourceQuote.quote) targetQuote.quote := by
  let inside : CanonicalWrittenEmptyConversion host (scriptClass source) (scriptClass sourceQuote.quote) :=
    .single (.inl (.inr ⟨_, _, .root inner, rfl, rfl⟩))
  have afterward := sourceQuote.pulled_quote_step (ctx := ctx) targetQuote formation
  have root := targetQuote.cut_reduct_conversion (ctx := ctx) inside sourceQuote.presentation.checks
    (sourceQuote.pulled_goal.trans formation) (canonicalInnerEligible inner)
  exact ⟨.cut ctx (.root inner), root.1, afterward⟩

/-- An old path to a checked name-free leaf under the actual cut
resolves all converted representatives at its literal target
formation. Its source scope is allowed to be inhabited. -/
theorem CanonicalEmptyQuote.cut_reduct_joins_converted
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {changed : CutSource ctx.target ctx.targetDecls}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    {source next : CutSource ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (path : CanonicalWrittenEmptyConversion host (scriptClass source) (scriptClass next))
    (read : Derives host next reading)
    (formation : inferredExpected (reading.pull ctx.target ctx.geometry.map).inferredMember = goal)
    (eligible : 0 < source.visibleNames ∨ 2 < source.reductionWeight)
    (names : next.visibleNames = 0) (leaf : next.reductionWeight = 1) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  rcases quote.shapeJoin_or_variableCut_of_conversion conversion with joined | pending
  · exact joined
  have towardCut := (quote.cut_reduct_conversion (ctx := ctx) path read formation eligible).2
  have otherPath : CanonicalWrittenEmptyConversion host (scriptClass changed) (scriptClass (.cut ctx next)) :=
    conversion.symm.trans towardCut
  have namesBound (term : CutSource ctx.target ctx.targetDecls) : (CutSource.cut ctx next).visibleNames ≤ term.visibleNames :=
    names.symm ▸ Nat.zero_le term.visibleNames
  have weight : (CutSource.cut ctx next).reductionWeight = 2 := congrArg (· + 1) leaf
  have left := towardCut.compact_checked empty quote.presentation.checks (namesBound _)
    (weight.symm ▸ quote.reductionWeight_eq_three.symm ▸ (by decide : 2 < 3))
  cases conversion.checked_goal_on_empty empty quote.presentation.checks with
  | equation _ _ rightAt _ =>
    have right := otherPath.compact_checked empty rightAt (namesBound _)
      (weight.symm ▸ pending.weight_eq_three.symm ▸ (by decide : 2 < 3))
    exact ⟨_, .single (lexCompactStep_into_shape (witnessedCompactStep_into_lex left)),
      .single (lexCompactStep_into_shape (witnessedCompactStep_into_lex right))⟩

private theorem sourceIdentityPad
    {goal : ExpectedType ctx.old}
    {written : Expr .formation ctx.n ctx.source.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host ctx.source ctx.sourceDecls written ⟨goal, metadata⟩)
    {body : CutSource ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (bodyAt : Derives host body reading) (literal : inferredExpected reading.inferredMember = goal)
    (query : host.lexical.conversions.query goal.form goal.form = some (FibrantIso.identity goal.type)) :
    ∃ checked, Derives host (.ascribeBuilt written body) checked ∧ inferredExpected checked.inferredMember = goal ∧
      IdentityAscriptionRoot host (.ascribeBuilt written body) body := by
  cases literal
  let selected : SurfaceAt ctx.source reading.formation := ⟨reading.member, reading.term, rfl⟩
  have erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body :=
    @IdentityAscriptionRoot.erase host ctx.old ctx.n ctx.source ctx.sourceDecls (inferredExpected reading.inferredMember)
      written metadata body selected formed bodyAt query
  obtain ⟨computation⟩ := erase.exact
  have actual := sameReading computation.targetAt bodyAt
  exact ⟨_, computation.sourceAt,
    congrArg inferredExpected (computation.reads.trans (congrArg SurfaceReading.inferredMember actual)), erase⟩

private theorem sourceVariablePath (index : Fin ctx.n)
    {written : Expr .formation ctx.n ctx.source.dimensionCount}
    {oldGoal : ExpectedType ctx.old} {metadata : Option (ExpectedType.StandardPathHead oldGoal)}
    (formed : Forms host ctx.source ctx.sourceDecls written ⟨oldGoal, metadata⟩)
    (literal : inferredExpected (ctx.sourceDecls.readVariable index).inferredMember = oldGoal)
    (query : host.lexical.conversions.query oldGoal.form oldGoal.form = some (FibrantIso.identity oldGoal.type)) :
    CanonicalWrittenEmptyConversion host
      (scriptClass (.ascribeBuilt written (.ascribeBuilt written (.variable (decls := ctx.sourceDecls) index))))
      (scriptClass (.variable index)) := by
  have variableAt : Derives host (.variable index) (ctx.sourceDecls.readVariable index) := .variable _ index
  obtain ⟨_, checked, checkedGoal, first⟩ := sourceIdentityPad formed variableAt literal query
  obtain ⟨_, _, _, second⟩ := sourceIdentityPad formed checked checkedGoal query
  exact .more (.inl second.retainedCanonical) (.single (.inl first.retainedCanonical))

/-- Construct the actual target quotation step and conservative
conversion from a checked variable at the source of any cut. -/
theorem CanonicalEmptyQuote.cut_variable_conversion_from_source_formation
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    (index : Fin ctx.n)
    {written : Expr .formation ctx.n ctx.source.dimensionCount}
    {oldGoal : ExpectedType ctx.old} {metadata : Option (ExpectedType.StandardPathHead oldGoal)}
    (formed : Forms host ctx.source ctx.sourceDecls written ⟨oldGoal, metadata⟩)
    (literal : inferredExpected (ctx.sourceDecls.readVariable index).inferredMember = oldGoal)
    (query : host.lexical.conversions.query oldGoal.form oldGoal.form = some (FibrantIso.identity oldGoal.type))
    (formation : inferredExpected ((ctx.sourceDecls.readVariable index).pull ctx.target ctx.geometry.map).inferredMember =
      goal) :
    CanonicalEmptyQuoteRoot host (.cut ctx (.ascribeBuilt written (.ascribeBuilt written (.variable index)))) quote.quote ∧
      CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass (.cut ctx (.variable index))) :=
  quote.cut_reduct_conversion (ctx := ctx) (sourceVariablePath index formed literal query)
    (.variable ctx.sourceDecls index) formation (.inr (by decide : 2 < 3))

/-- A written presentation at the source variable suffices under an
arbitrary mixed cut. Any required reflexive query is at that source
formation, independently of the pulled target goal. -/
theorem CanonicalEmptyQuote.cut_variable_joins_with_source_formation
    {goal : ExpectedType ctx.new} {empty : EmptyCubeContext ctx.new}
    (quote : CanonicalEmptyQuote host ctx.targetDecls goal empty)
    {changed : CutSource ctx.target ctx.targetDecls}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed))
    (index : Fin ctx.n)
    {written : Expr .formation ctx.n ctx.source.dimensionCount}
    {oldGoal : ExpectedType ctx.old} {metadata : Option (ExpectedType.StandardPathHead oldGoal)}
    (formed : Forms host ctx.source ctx.sourceDecls written ⟨oldGoal, metadata⟩)
    (literal : inferredExpected (ctx.sourceDecls.readVariable index).inferredMember = oldGoal)
    (query : host.lexical.conversions.query oldGoal.form oldGoal.form = some (FibrantIso.identity oldGoal.type))
    (formation : inferredExpected ((ctx.sourceDecls.readVariable index).pull ctx.target ctx.geometry.map).inferredMember =
      goal) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
  exact quote.cut_reduct_joins_converted (ctx := ctx) conversion (sourceVariablePath index formed literal query)
    (.variable ctx.sourceDecls index) formation (.inr (by decide : 2 < 3)) rfl rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyCutReplayExample

open BoundSides (Dimension)
open DependentPaths (coordinate)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)

private abbrev line := Telescope.dimension (Telescope.empty terminal)
private def noFace : Face (intervalProduct terminal) where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev target := Telescope.face line noFace
private abbrev targetDecls := VariableDeclarations.default target
private theorem empty : EmptyCubeContext noFace.context := fun point => point.property

private def binder : Small (intervalProduct terminal) := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
private abbrev source := Telescope.term line binder
private abbrev sourceDecls := (VariableDeclarations.default line).termExtension (.given binder)
private def signedScript : LexicalSubstitution 1 source.dimensionCount 0 target.dimensionCount :=
  ⟨fun _ => .name 0, fun _ => .literal (0 : Fin 1) false⟩

private def changeMap : Map noFace.context binder.family.total :=
  ⟨fun cube => (empty cube).elim, fun cube _ => (empty cube).elim⟩

private def cut : SubstitutionContext :=
  ⟨source, target, signedScript,
    Geometry.ofMap changeMap (fun _ => Map.equal_of_apply_eq (fun cube => (empty cube).elim)), sourceDecls, targetDecls⟩

private def original : ExpectedType binder.family.total := inferredExpected (sourceDecls.readVariable 0).inferredMember
private def goal : ExpectedType noFace.context :=
  inferredExpected ((sourceDecls.readVariable 0).pull target changeMap).inferredMember
private abbrev sourceCode : Expr .formation 1 source.dimensionCount := .name 0
private abbrev targetCode : Expr .formation 0 target.dimensionCount := .name 1
private abbrev leaf : CutSource source sourceDecls := .variable 0
private abbrev padded : CutSource target targetDecls :=
  .cut cut (.ascribeBuilt sourceCode (.ascribeBuilt sourceCode leaf))
private abbrev bare : CutSource target targetDecls := .cut cut leaf

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ label := by
      classical
      exact if label = 0 then
        if same : c = binder.family.total then some (same.symm ▸ original) else none
      else
        if same : c = noFace.context then some (same.symm ▸ goal) else none
    termName _ _ := none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem originalAt : Forms fixture source sourceDecls sourceCode ⟨original, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem goalAt : Forms fixture target targetDecls targetCode ⟨goal, none⟩ :=
  .typeName (by classical simp [fixture])

private theorem sourceIdentity : fixture.lexical.conversions.query original.form original.form =
    some (FibrantIso.identity original.type) := by
  classical
  change (if same : original.type = original.type then some (eqIso same) else none) = _
  exact dite_eq_left rfl

private noncomputable def canonical : CanonicalEmptyQuote fixture targetDecls goal empty :=
  .ofPresentation (EmptyQuotePresentation.ofEqualityRegistry rfl goal empty goalAt)

private theorem sourceInhabited : ¬ EmptyCubeContext binder.family.total := by
  intro noPoints
  exact noPoints (d := 0) ⟨((), coordinate (.bottom : Dimension 0)), (0 : Nat)⟩

/-- A signed written cut from an inhabited source. The two source
ascriptions erase in the original context, while its false-face
target admits quotation and conservative compaction to the bare cut. -/
theorem signed_cut_from_inhabited_source :
    ¬ EmptyCubeContext cut.old ∧ cut.written.dimension (0 : Fin 1) = .literal (0 : Fin 1) false ∧
      CanonicalEmptyQuoteRoot fixture padded canonical.quote ∧
      CanonicalWrittenEmptyConversion fixture (scriptClass canonical.quote) (scriptClass bare) ∧
      shapeCompactCanonicalCheckedEmpty fixture (scriptClass canonical.quote) (scriptClass bare) := by
  obtain ⟨root, conversion⟩ := canonical.cut_variable_conversion_from_source_formation (ctx := cut)
    (0 : Fin 1) originalAt rfl sourceIdentity rfl
  have shorter := conversion.compact_checked empty canonical.presentation.checks (Nat.zero_le _) (by decide : 2 < 3)
  exact ⟨sourceInhabited, rfl, root, conversion, lexCompactStep_into_shape (witnessedCompactStep_into_lex shorter)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EmptyCutReplayExample
