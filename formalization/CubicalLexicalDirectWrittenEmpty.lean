import CubicalLexicalDirectCheckedOppositeEndpoints
import CubicalLexicalVariableSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- The newest variable names the actual formed empty system. Its
closing cut is interpreted by the empty section itself. The fixed
ordinary script is just the spelling of this checked map. -/
def emptyVariableContext (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) : SubstitutionContext :=
  .singleTerm decls goal.form (.name 0) (emptySystem empty)

def emptyVariableCut (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) : CutSource scope decls :=
  .cut (emptyVariableContext decls goal empty) (.variable (0 : Fin (count + 1)))

def emptyVariableReading (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) : SurfaceReading scope :=
  ((decls.termExtension goal.form).readVariable 0).pull scope (emptyVariableContext decls goal empty).geometry.map

theorem emptyVariableCut_checked (host : Host) (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) :
    Derives host (emptyVariableCut decls goal empty) (emptyVariableReading decls goal empty) :=
  .cut (.variable _ (0 : Fin (count + 1)))

/-- The variable is pulled out of its own binder by its actual
section. Its carrier is the original carrier, while the explicit
cut and binder leave two pulls in the literal formation. -/
theorem emptyVariableReading_type (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) :
    (emptyVariableReading decls goal empty).type = goal.type := by
  change ((goal.type.reindex goal.type.family.projection).reindex (emptySystem (type := goal.type) empty).member) = goal.type
  rw [goal.type.reindex_compose]
  have projection : (emptySystem (type := goal.type) empty).member.thenMap goal.type.family.projection =
      Map.identityMap context :=
    Map.equal_of_apply_eq (fun site => (emptySystem (type := goal.type) empty).indexed site)
  rw [projection, goal.type.reindex_identity]

/-- A host may select the inverse Cartesian comparison for the
closing variable. Any offered map at this exact query will read the
same section over an empty context. -/
def emptyVariableRestoration (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) :
    FibrantIso (emptyVariableReading decls goal empty).type goal.type :=
  CutFreeJudgement.reverseIso (Lexical.newestVariableComparison scope (emptySystem (type := goal.type) empty)).iso

def writtenEmptyQuote (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) (written : Expr .formation count scope.dimensionCount) : CutSource scope decls :=
  .ascribeBuilt written (emptyVariableCut decls goal empty)

def emptyNativeReading (goal : ExpectedType context) (empty : EmptyCubeContext context) : InferredMember context :=
  ⟨goal.type, emptySystem empty, goal.form⟩

/-- The quotation carries the original written presentation of the
type and the checker's exact restoration query. No named primitive
for the empty term is assumed. -/
structure EmptyQuotePresentation (host : Host) (decls : VariableDeclarations scope) (goal : ExpectedType context)
    (empty : EmptyCubeContext context) where
  written : Expr .formation count scope.dimensionCount
  metadata : Option (ExpectedType.StandardPathHead goal)
  formed : Forms host scope decls written ⟨goal, metadata⟩
  restoration : FibrantIso (emptyVariableReading decls goal empty).type goal.type
  selected : host.lexical.conversions.query (emptyVariableReading decls goal empty).formation goal.form = some restoration

namespace EmptyQuotePresentation

variable {goal : ExpectedType context} {empty : EmptyCubeContext context}

def quote (presentation : EmptyQuotePresentation host decls goal empty) : CutSource scope decls :=
  writtenEmptyQuote decls goal empty presentation.written

def chosen (presentation : EmptyQuotePresentation host decls goal empty) : SurfaceAt scope goal.form :=
  ⟨_, .convert goal.form presentation.restoration (emptyVariableReading decls goal empty).term, rfl⟩

def reading (presentation : EmptyQuotePresentation host decls goal empty) : SurfaceReading scope :=
  .ofDecorated presentation.chosen.term

theorem checks (presentation : EmptyQuotePresentation host decls goal empty) :
    Derives host presentation.quote presentation.reading := by
  refine .ascribeBuilt presentation.formed (emptyVariableCut_checked host decls goal empty) ?_
  exact ((emptyVariableReading decls goal empty).coerce_exact host.lexical.conversions goal.form _).mpr
    ⟨presentation.restoration, presentation.selected, rfl⟩

theorem reading_exact (presentation : EmptyQuotePresentation host decls goal empty) :
    presentation.reading.inferredMember = emptyNativeReading goal empty :=
  (SurfaceAt.literalReading presentation.chosen).trans
    (congrArg (fun member => InferredMember.mk goal.type member goal.form)
      (empty_sections_equal empty presentation.chosen.member (emptySystem empty)))

theorem compile_exact (presentation : EmptyQuotePresentation host decls goal empty) :
    ∃ compiled, compile host presentation.quote = some compiled ∧ compiled.CutFreeSyntax ∧
      ∀ receiver, compiled.infer receiver = some (emptyNativeReading goal empty) := by
  obtain ⟨compiled, accepted, free, reads, _⟩ := CutSource.compile_exact presentation.checks
  exact ⟨compiled, accepted, free, fun receiver => (reads receiver).trans (congrArg some presentation.reading_exact)⟩

end EmptyQuotePresentation

/-- Select a restoration by the ordinary checker's lookup. The
supplied type presentation is independently checked already. -/
def checkEmptyQuotePresentation (host : Host) (decls : VariableDeclarations scope)
    (goal : ExpectedType context) (empty : EmptyCubeContext context)
    {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩) :
    Option (EmptyQuotePresentation host decls goal empty) :=
  (host.lexical.conversions.query (emptyVariableReading decls goal empty).formation goal.form).attach.map
    fun chosen => ⟨written, metadata, formed, chosen.val, chosen.property⟩

theorem checkEmptyQuotePresentation_exact (host : Host) (decls : VariableDeclarations scope)
    (goal : ExpectedType context) (empty : EmptyCubeContext context)
    {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩) :
    (checkEmptyQuotePresentation host decls goal empty formed).isSome = true ↔
      ∃ iso, host.lexical.conversions.query (emptyVariableReading decls goal empty).formation goal.form = some iso := by
  constructor
  · intro success
    obtain ⟨chosen, _⟩ := Option.isSome_iff_exists.mp success
    exact ⟨chosen.restoration, chosen.selected⟩
  · rintro ⟨iso, chosen⟩
    unfold checkEmptyQuotePresentation
    rw [Option.attach_eq_some _ ⟨iso, chosen⟩]
    rfl

/-- The variable-based written quotation has one more constructor
than an already ascribed primitive name. Its empty-face equation
cannot be oriented that way by the existing lexicographic rank. -/
theorem EmptyQuotePresentation.notOldRank {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (presentation : EmptyQuotePresentation host decls goal empty)
    (type : Expr .formation count scope.dimensionCount) (label : Nat) :
    ¬ LexRankLt presentation.quote (.ascribeBuilt type (.name label)) := by
  intro edge
  rcases edge with smaller | ⟨equal, _⟩
  · change 3 < 2 at smaller
    omega
  · change 3 = 2 at equal
    omega

/-- The equality-of-carriers registry supplies this actual query
because the variable/section projection composite is the identity.
This is a sufficient policy for the checked false-face example. -/
def EmptyQuotePresentation.ofEqualityRegistry
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (goal : ExpectedType context) (empty : EmptyCubeContext context)
    {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩) :
    EmptyQuotePresentation host decls goal empty := by
  let carrier := emptyVariableReading_type decls goal empty
  refine ⟨written, metadata, formed, PathConfluenceObstruction.eqIso carrier, ?_⟩
  rw [usesRegistry]
  classical
  change (if equal : (emptyVariableReading decls goal empty).type = goal.type then
    some (PathConfluenceObstruction.eqIso equal) else none) = some (PathConfluenceObstruction.eqIso carrier)
  exact dite_eq_left carrier

namespace EmptyQuotePresentation

variable {goal : ExpectedType context} {empty : EmptyCubeContext context}
variable (presentation : EmptyQuotePresentation host decls goal empty)

/-- The exact typed source equation uses the ordinary empty-face
rule. In particular its target is an actual written term. -/
theorem emptyFaceRoot {written : CutSource scope decls} {before : SurfaceReading scope}
    (accepted : Derives host written before) (formed : inferredExpected before.inferredMember = goal) :
    EmptyFaceRoot host written presentation.quote := by
  have quoteGoal : inferredExpected presentation.reading.inferredMember = goal :=
    congrArg inferredExpected presentation.reading_exact
  exact .equation empty accepted presentation.checks (formed.trans quoteGoal.symm)

theorem quotedConversion {written : CutSource scope decls} {before : SurfaceReading scope}
    (accepted : Derives host written before) (formed : inferredExpected before.inferredMember = goal) :
    EmptyFaceConversion host written presentation.quote :=
  .single (.inl (.root (.inr (presentation.emptyFaceRoot accepted formed))))

/-- Reification at an actual empty occurrence is compatible with
every old typed context that supplies its ContextStep lifting. -/
theorem quotedContextConversion {newContext : Presheaf.{0}} {newCount : Nat}
    {newScope : Telescope newContext newCount} {newDecls : VariableDeclarations newScope}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (lifts : ∀ {first next}, ContextStep (canonicalWithEmptyEquations host) first next →
      ContextStep (canonicalWithEmptyEquations host) (fill first) (fill next))
    {written : CutSource scope decls} {before : SurfaceReading scope}
    (accepted : Derives host written before) (formed : inferredExpected before.inferredMember = goal) :
    EmptyFaceConversion host (fill written) (fill presentation.quote) :=
  (presentation.quotedConversion accepted formed).lift fill lifts

end EmptyQuotePresentation

/-- Any actual map into a pointwise empty context has empty source.
The exact expected formation is pulled along that very map. -/
theorem empty_of_map {new : Presheaf.{0}} (change : Map new context) (empty : EmptyCubeContext context) :
    EmptyCubeContext new :=
  fun site => empty (change.apply site)

def pulledEmptyGoal {new : Presheaf.{0}} (goal : ExpectedType context) (change : Map new context) :
    ExpectedType new :=
  ⟨_, .pull goal.form change⟩

/-- An actual compatible cut of the quotation retains the literal
pulled formation and the canonical empty section at the new
telescope. The target need not supply another type spelling. -/
theorem EmptyQuotePresentation.cut_checked (ctx : SubstitutionContext)
    {goal : ExpectedType ctx.old} {empty : EmptyCubeContext ctx.old}
    (presentation : EmptyQuotePresentation host ctx.sourceDecls goal empty) :
    ∃ after, Derives host (.cut ctx presentation.quote) after ∧
      after.inferredMember = emptyNativeReading (pulledEmptyGoal goal ctx.geometry.map)
        (empty_of_map ctx.geometry.map empty) := by
  let reading := presentation.reading.pull ctx.target ctx.geometry.map
  refine ⟨reading, .cut presentation.checks, ?_⟩
  change (presentation.reading.pull ctx.target ctx.geometry.map).inferredMember = _
  rw [SurfaceReading.pull_reading]
  have exactPull := congrArg (fun original : InferredMember ctx.old =>
    InferredMember.mk (original.type.reindex ctx.geometry.map) (original.member.pull ctx.geometry.map)
      (.pull original.formation ctx.geometry.map)) presentation.reading_exact
  exact exactPull.trans (congrArg
    (fun member => InferredMember.mk _ member (.pull goal.form ctx.geometry.map))
    (empty_sections_equal (empty_of_map ctx.geometry.map empty)
      ((emptySystem empty : Section goal.type).pull ctx.geometry.map) (emptySystem (empty_of_map ctx.geometry.map empty))))

/-- If there is a literal presentation at the new telescope, the
pulled quotation and the independently re-quoted empty term agree
through an actual typed source equation. -/
theorem EmptyQuotePresentation.cut_requote (ctx : SubstitutionContext)
    {goal : ExpectedType ctx.old} {empty : EmptyCubeContext ctx.old}
    (original : EmptyQuotePresentation host ctx.sourceDecls goal empty)
    (target : EmptyQuotePresentation host ctx.targetDecls (pulledEmptyGoal goal ctx.geometry.map)
      (empty_of_map ctx.geometry.map empty)) :
    EmptyFaceRoot host (.cut ctx original.quote) target.quote := by
  obtain ⟨_, accepted, reading⟩ := original.cut_checked ctx
  exact target.emptyFaceRoot accepted (congrArg inferredExpected reading)

/-- The checked script calculus can be compared after admitting its
existing typed empty-face equations at written occurrences. This is
an equational extension of the directed calculus. -/
def checkedScriptWithWrittenEmpty (host : Host) : RootRelation :=
  ⟨fun first next => (checkedScriptWithCutRepair host).moves first next ∨ EmptyFaceRoot host first next⟩

theorem checkedScriptWithWrittenEmpty_replay (host : Host) : RootScriptReplay (checkedScriptWithWrittenEmpty host) :=
  RootScriptReplay.withEmptyFaceEquations (checkedScriptWithCutRepair_replay host) host

theorem checkedScriptWithWrittenEmpty_sound (host : Host) : RootSound (checkedScriptWithWrittenEmpty host) host := by
  intro _ _ _ _ _ _ move
  rcases move with ordinary | empty
  · exact checkedScriptWithCutRepair_sound host ordinary
  · cases empty with
    | equation empty left right same => exact ContextualEquality.empty_face empty left right same

private theorem writtenGoal_of_ascription {written : Expr .formation count scope.dimensionCount}
    {body : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host (.ascribeBuilt written body) reading) :
    ∃ formed, Forms host scope decls written formed ∧ inferredExpected reading.inferredMember = formed.expected := by
  cases accepted with
  | ascribeBuilt exactType operand chosen =>
    rename_i intent reading actual
    exact ⟨intent, exactType, congrArg inferredExpected (SurfaceAt.literalReading actual)⟩

/-- Opposite endpoints on a pointwise empty context have an actual
written common successor under the typed empty-face equation. The
type presentation comes from the original checked endpoint and the
empty quotation needs no new named term. -/
theorem opposite_endpoints_written_quote {source first next : CutSource scope decls}
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next)
    (opposite : OppositeDeclaredEndpointPair source first next) :
    ∃ (goal : ExpectedType context) (common : EmptyQuotePresentation host decls goal opposite.pointwiseEmpty),
      EmptyFaceRoot host first common.quote ∧ EmptyFaceRoot host next common.quote := by
  have empty : EmptyCubeContext context := opposite.pointwiseEmpty
  have ascribed : ∃ (written : Expr .formation count scope.dimensionCount) (body : CutSource scope decls), first = .ascribeBuilt written body := by
    cases source with
    | pathApply term position =>
      cases term with
      | pathAt family lower upper line =>
        obtain ⟨side, _, code, _, _, _, _, branch, _⟩ := opposite
        exact ⟨code, if side then upper else lower, branch⟩
      | _ => exact (show False from opposite).elim
    | _ => exact (show False from opposite).elim
  obtain ⟨code, body, rfl⟩ := ascribed
  obtain ⟨leftCheck⟩ := left.exact
  obtain ⟨rightCheck⟩ := right.exact
  obtain ⟨formed, checked, goalEq⟩ := writtenGoal_of_ascription leftCheck.targetAt
  rcases formed with ⟨goal, metadata⟩
  let chosen := EmptyQuotePresentation.ofEqualityRegistry usesRegistry goal empty checked
  have rightGoal : inferredExpected rightCheck.after.inferredMember = goal :=
    (congrArg inferredExpected (leftCheck.joinReadings rightCheck).reads).symm.trans goalEq
  exact ⟨goal, chosen, chosen.emptyFaceRoot leftCheck.targetAt goalEq, chosen.emptyFaceRoot rightCheck.targetAt rightGoal⟩

theorem opposite_endpoints_written_scriptJoin {source first next : CutSource scope decls}
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next)
    (opposite : OppositeDeclaredEndpointPair source first next) :
    ScriptJoin (checkedScriptWithWrittenEmpty host) first next := by
  obtain ⟨_, common, fromFirst, fromNext⟩ := opposite_endpoints_written_quote usesRegistry left right opposite
  exact ⟨common.quote, common.quote, .single (.root (.inr fromFirst)), .single (.root (.inr fromNext)), .refl _⟩

/-- The actual old false-face peak now reaches a written term in
its own checked scope, even though the two branch names differ. -/
theorem actual_false_face_written_join :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (source first next : CutSource scope decls),
      PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      OppositeDeclaredEndpointPair source first next ∧
      ScriptJoin (checkedScriptWithWrittenEmpty host) first next := by
  obtain ⟨lower, upper, _, oldNonjoin⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (lower.canonicalSource_sameRoot_cases upper).resolve_left oldNonjoin
  exact ⟨_, _, _, _, _, _, _, _, lower, upper, opposite,
    opposite_endpoints_written_scriptJoin rfl lower upper opposite⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
