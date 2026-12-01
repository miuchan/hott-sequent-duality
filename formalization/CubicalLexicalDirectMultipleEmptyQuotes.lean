import CubicalLexicalDirectSealOccurrences

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open CutBoundary (FullWall fullWallTarget)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}

/-- Count the primitive term leaves reached by compatible source
steps. Names inside annotation and substitution scripts are not
source positions of this relation. -/
def visibleNames : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .name _ => 1
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .first child | _, _, _, _, .second child | _, _, _, _, .pathApply child _
  | _, _, _, _, .unglue child | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child
  | _, _, _, _, .pathAbstract child => visibleNames child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    visibleNames left + visibleNames right
  | _, _, _, _, .pathAt _ lower upper body => visibleNames lower + visibleNames upper + visibleNames body
  | _, _, _, _, .compose _ cap _ walls => visibleNames cap + wallWeight (fun i => visibleNames (walls i))

theorem ScriptEquivalent.visibleNames_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.visibleNames = next.visibleNames := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | compose _ _ _ _ cap walls => simp only [visibleNames, cap, funext walls]
  | _ => simp_all only [visibleNames] <;> rfl

def visibleNamesOnClass : ScriptClass scope decls → Nat :=
  Quotient.lift visibleNames (fun _ _ scripts => scripts.visibleNames_eq)

/-- A seal is oriented only when it consumes a visible primitive
name in its actual source. The quote itself ends in a variable. -/
def multipleQuoteRules (host : Host) : RootRelation :=
  ⟨fun first next => WrittenEmptySealRoot host first next ∧ 0 < first.visibleNames⟩

theorem multipleQuoteRules_replay (host : Host) : RootScriptReplay (multipleQuoteRules host) := by
  intro _ _ _ _ first next representative given scripts
  obtain ⟨r, replayed, same⟩ := writtenEmptySeal_replay host given.1 scripts
  exact ⟨r, ⟨replayed, scripts.visibleNames_eq ▸ given.2⟩, same⟩

theorem multipleQuoteRules_sound (host : Host) : RootSound (multipleQuoteRules host) host := by
  intro _ _ _ _ _ _ edge
  cases (WrittenEmptySealRoot.equation edge.1) with
  | equation empty before after exactGoal => exact ContextualEquality.empty_face empty before after exactGoal

private theorem contextualQuote_decreases_visibleNames {first next : CutSource scope decls}
    (step : ContextStep (multipleQuoteRules host) first next) : next.visibleNames < first.visibleNames := by
  induction step with
  | root actual =>
    obtain ⟨quote, positive⟩ := actual
    cases quote
    exact positive
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    have decreases := wallWeight_lt_at index ih (fun i different => congrArg visibleNames (others i different))
    simp only [visibleNames]
    omega
  | _ => simp only [visibleNames] <;> omega

/-- No global seal flag is needed. Run base steps that preserve or
lower the number of visible names, and seal independently at any
occurrence where the actual checked quote consumes a name. -/
def MultipleWrittenEmptyStepFor (base : RootRelation) (host : Host) (first next : ScriptClass scope decls) : Prop :=
  (QuotientScriptStep base first next ∧ visibleNamesOnClass next ≤ visibleNamesOnClass first) ∨
    QuotientScriptStep (multipleQuoteRules host) first next

abbrev multipleCheckedWrittenEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  MultipleWrittenEmptyStepFor (checkedWithNameAliasRules host) host

theorem multipleWrittenEmptyFor_stronglyNormalizing (host : Host) (base : RootRelation)
    (terminates : WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep base first next)) :
    WellFounded (fun next first : ScriptClass scope decls => MultipleWrittenEmptyStepFor base host first next) := by
  let order : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep base first next, terminates⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (visibleNamesOnClass q, q)) (Prod.lex Nat.lt_wfRel order).wf)
  intro next first step
  change Prod.Lex Nat.lt order.rel (visibleNamesOnClass next, next) (visibleNamesOnClass first, first)
  rcases step with ⟨old, keeps⟩ | ⟨before, after, actual, rfl, rfl⟩
  · rcases Nat.lt_or_eq_of_le keeps with less | equal
    · exact .left _ _ less
    · rw [equal]
      exact .right _ old
  · exact .left _ _ (contextualQuote_decreases_visibleNames actual)

theorem multipleCheckedWrittenEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => multipleCheckedWrittenEmpty host first next) :=
  multipleWrittenEmptyFor_stronglyNormalizing host (checkedWithNameAliasRules host)
    (checkedWithNameAliasRules_stronglyNormalizing host)

theorem MultipleWrittenEmptyStepFor.reading_eq (sound : RootSound base host)
    {first next : ScriptClass scope decls} (step : MultipleWrittenEmptyStepFor base host first next) (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  rcases step with ⟨old, _⟩ | quote
  · exact old.reading_eq sound receiver
  · exact quote.reading_eq (multipleQuoteRules_sound host) receiver

theorem multipleWrittenEmptyFor_atRepresentative (replay : RootScriptReplay base)
    (first : CutSource scope decls) (next : ScriptClass scope decls)
    (step : MultipleWrittenEmptyStepFor base host (scriptClass first) next) :
    ∃ written, scriptClass written = next ∧
      ((ContextStep base first written ∧ written.visibleNames ≤ first.visibleNames) ∨
        ContextStep (multipleQuoteRules host) first written) := by
  rcases step with ⟨old, countLe⟩ | quote
  · obtain ⟨written, actual, classEq⟩ := (QuotientScriptStep.atRepresentative replay first next).mp old
    have kept : visibleNamesOnClass (scriptClass written) ≤ visibleNamesOnClass (scriptClass first) := classEq.symm ▸ countLe
    exact ⟨written, classEq, .inl ⟨actual, kept⟩⟩
  · obtain ⟨written, actual, classEq⟩ :=
      (QuotientScriptStep.atRepresentative (multipleQuoteRules_replay host) first next).mp quote
    exact ⟨written, classEq, .inr actual⟩

theorem ContextStep.multipleQuote_into_quotient {first next : CutSource scope decls}
    (step : ContextStep (multipleQuoteRules host) first next) :
    MultipleWrittenEmptyStepFor base host (scriptClass first) (scriptClass next) :=
  .inr ⟨first, next, step, rfl, rfl⟩

/-- Expansion yields only old checked steps and typed empty-face
equations. The orientation itself contributes no new equality. -/
theorem MultipleWrittenEmptyStepFor.into_equations {first next : ScriptClass scope decls}
    (step : MultipleWrittenEmptyStepFor base host first next) :
    QuotientScriptStep (⟨fun old new => base.moves old new ∨ EmptyFaceRoot host old new⟩ : RootRelation) first next := by
  rcases step with ⟨old, _⟩ | quote
  · exact QuotientScriptStep.weakenRoots Or.inl old
  · exact QuotientScriptStep.weakenRoots (old := multipleQuoteRules host)
      (fun selected => Or.inr (WrittenEmptySealRoot.equation selected.1)) quote

theorem multipleWrittenEmpty_conversion_into_equations {first next : ScriptClass scope decls}
    (conversion : ReductionPath (fun a b => MultipleWrittenEmptyStepFor base host a b ∨
      MultipleWrittenEmptyStepFor base host b a) first next) :
    ScriptClassConversion (⟨fun old new => base.moves old new ∨ EmptyFaceRoot host old new⟩ : RootRelation) first next :=
  conversion.lift id (fun edge => .single
    (edge.imp MultipleWrittenEmptyStepFor.into_equations MultipleWrittenEmptyStepFor.into_equations))

private theorem wallWeight_le_at {arity : Nat} {before after : Fin arity → Nat} (index : Fin arity)
    (localLe : after index ≤ before index) (others : ∀ i, i ≠ index → before i = after i) :
    wallWeight after ≤ wallWeight before := by
  rcases Nat.lt_or_eq_of_le localLe with smaller | same
  · exact Nat.le_of_lt (wallWeight_lt_at index smaller others)
  · have table : after = before := by
      funext i
      by_cases active : i = index
      · subst i
        exact same
      · exact (others i active).symm
    rw [table]
    exact Nat.le_refl _

/-- Name nonincrease is closed by every compatible position, including
one changed dependent wall in a fixed written table. -/
theorem ContextStep.visibleNames_le {rule : RootRelation}
    (roots : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls},
      rule.moves first next → next.visibleNames ≤ first.visibleNames)
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    next.visibleNames ≤ first.visibleNames := by
  induction step with
  | root found => exact roots found
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    have keeps := wallWeight_le_at index ih (fun i different => congrArg visibleNames (others i different))
    simp only [visibleNames]
    omega
  | _ => simp only [visibleNames] <;> omega

/-- Native principal contractions do not duplicate written primitive
term leaves. Full-wall Kan selects exactly one original whole wall. -/
theorem PrincipalRoot.visibleNames_le {first next : CutSource scope decls}
    (step : PrincipalRoot host first next) : next.visibleNames ≤ first.visibleNames := by
  cases step with
  | lambda _ _ _ _ =>
    rename_i body arg _ _
    change body.visibleNames ≤ body.visibleNames + arg.visibleNames
    exact Nat.le_add_right _ _
  | path _ _ => exact Nat.le_refl _
  | declaredPath _ _ _ _ _ _ =>
    rename_i lower upper body _ _ _ _
    change body.visibleNames ≤ lower.visibleNames + upper.visibleNames + body.visibleNames
    exact Nat.le_add_left _ _
  | endpoint _ _ _ _ _ _ side _ _ =>
    cases side <;> simp only [visibleNames, Bool.false_eq_true, ite_false, ite_true] <;> omega
  | kanFull familyAt capAt wallAt boundary index full wallTypeAt upperTypeAt offered =>
    rename_i rows
    simp only [fullWallTarget, visibleNames]
    exact Nat.le_trans (wallWeight_ge (fun i => (rows i).visibleNames) index) (Nat.le_add_left _ _)
  | _ => simp only [visibleNames] <;> omega

theorem ContextStep.checkedNameAlias_into_multipleQuote {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next) :
    multipleCheckedWrittenEmpty host (scriptClass first) (scriptClass next) := by
  refine .inl ⟨⟨first, next, alias.weakenRoots (fun root => Or.inr root), rfl, rfl⟩, ?_⟩
  exact alias.visibleNames_le (fun root => by cases root; exact Nat.le_refl 1)

theorem ContextStep.principal_into_multipleQuote {first next : CutSource scope decls}
    (step : ContextStep (principalRules host) first next) :
    multipleCheckedWrittenEmpty host (scriptClass first) (scriptClass next) := by
  refine .inl ⟨⟨first, next, step.weakenRoots
    (fun root => Or.inl (checkedScriptWithCutRepair_includesPrincipal host root)), rfl, rfl⟩, ?_⟩
  exact step.visibleNames_le PrincipalRoot.visibleNames_le

/-- Old typed empty-face equations with a common written quote
still join when both changed terms contain visible names. This
comparison lifts through the given compatible context regardless of
any quotations already present in its other operands. -/
theorem EmptyQuotePresentation.multipleQuote_context_join
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (presentation : EmptyQuotePresentation host decls goal empty) {left right : CutSource scope decls}
    (leftEq : EmptyFaceRoot host left presentation.quote) (rightEq : EmptyFaceRoot host right presentation.quote)
    (leftNames : 0 < left.visibleNames) (rightNames : 0 < right.visibleNames)
    {newContext : Presheaf.{0}} {n : Nat} {newScope : Telescope newContext n} {newDecls : VariableDeclarations newScope}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (compatible : ∀ {first next}, ContextStep (multipleQuoteRules host) first next →
      ContextStep (multipleQuoteRules host) (fill first) (fill next)) :
    ReductionJoin (MultipleWrittenEmptyStepFor base host) (scriptClass (fill left)) (scriptClass (fill right)) :=
  ⟨scriptClass (fill presentation.quote),
    .single ((compatible (.root ⟨.quote presentation leftEq, leftNames⟩)).multipleQuote_into_quotient),
    .single ((compatible (.root ⟨.quote presentation rightEq, rightNames⟩)).multipleQuote_into_quotient)⟩

/-- Two disjoint quotation steps and their literal source square.
Both ends have actual successful checking derivations with the same
complete inferred member. -/
structure IndependentQuotePair (host : Host) (source afterLeft afterRight common : CutSource scope decls) where
  initial : SurfaceReading scope
  final : SurfaceReading scope
  sourceAt : Derives host source initial
  commonAt : Derives host common final
  reads : initial.inferredMember = final.inferredMember
  leftFirst : ContextStep (multipleQuoteRules host) source afterLeft
  rightAfter : ContextStep (multipleQuoteRules host) afterLeft common
  rightFirst : ContextStep (multipleQuoteRules host) source afterRight
  leftAfter : ContextStep (multipleQuoteRules host) afterRight common

theorem IndependentQuotePair.quotientSquare {source afterLeft afterRight common : CutSource scope decls}
    (square : IndependentQuotePair host source afterLeft afterRight common) :
    multipleCheckedWrittenEmpty host (scriptClass source) (scriptClass afterLeft) ∧
      multipleCheckedWrittenEmpty host (scriptClass afterLeft) (scriptClass common) ∧
      multipleCheckedWrittenEmpty host (scriptClass source) (scriptClass afterRight) ∧
      multipleCheckedWrittenEmpty host (scriptClass afterRight) (scriptClass common) :=
  ⟨square.leftFirst.multipleQuote_into_quotient, square.rightAfter.multipleQuote_into_quotient,
    square.rightFirst.multipleQuote_into_quotient, square.leftAfter.multipleQuote_into_quotient⟩

private def constantPairTail (goal : ExpectedType context) :
    Derivation goal.type.family.total (goal.type.reindex goal.type.family.projection) :=
  .pull goal.form goal.type.family.projection

private theorem quote_operand_type {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (presentation : EmptyQuotePresentation host decls goal empty) {term : CutSource scope decls}
    (edge : EmptyFaceRoot host term presentation.quote) :
    ∃ reading, Derives host term reading ∧ reading.type = goal.type := by
  cases edge with
  | equation _ termAt quoteAt compared =>
    have literal := sameReading quoteAt presentation.checks
    have goalRead : inferredExpected presentation.reading.inferredMember = goal :=
      congrArg inferredExpected presentation.reading_exact
    have typeEq := congrArg ExpectedType.type
      (compared.trans ((congrArg (fun read : SurfaceReading scope => inferredExpected read.inferredMember) literal).trans goalRead))
    exact ⟨_, termAt, typeEq⟩

private theorem choose_expected_from_type (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (read : SurfaceReading scope) {target : Small context} (form : Derivation context target)
    (same : read.type = target) :
    ∃ selected : SurfaceAt scope form, read.coerce host.lexical.conversions form = some selected := by
  let iso := PathConfluenceObstruction.eqIso same
  refine ⟨⟨_, .convert form iso read.term, rfl⟩, ?_⟩
  apply (read.coerce_exact host.lexical.conversions form _).mpr
  refine ⟨iso, ?_, rfl⟩
  rw [usesRegistry]
  classical
  change (if equal : read.type = target then some (PathConfluenceObstruction.eqIso equal) else none) = some iso
  exact dite_eq_left same

private theorem checked_constant_pair (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    {left right : CutSource scope decls} {leftRead rightRead : SurfaceReading scope}
    (leftAt : Derives host left leftRead) (rightAt : Derives host right rightRead)
    (goal : ExpectedType context) (leftType : leftRead.type = goal.type) (rightType : rightRead.type = goal.type) :
    ∃ reading, Derives host (.pair goal.form (constantPairTail goal) left right) reading := by
  obtain ⟨arg, selected⟩ := choose_expected_from_type usesRegistry leftRead goal.form leftType
  have projection : arg.member.member.thenMap goal.type.family.projection = Map.identityMap context :=
    Map.equal_of_apply_eq arg.member.indexed
  have selectedFibre :
      (goal.type.reindex goal.type.family.projection).reindex arg.member.member = goal.type := by
    rw [goal.type.reindex_compose, projection, goal.type.reindex_identity]
  obtain ⟨_, body⟩ := choose_expected_from_type usesRegistry rightRead
    (.pull (constantPairTail goal) arg.member.member) (rightType.trans selectedFibre.symm)
  exact ⟨_, .pair leftAt selected rightAt body⟩

/-- Two independently checked empty equations can both run in one
accepted dependent pair. The second operand is checked at the
actual fibre selected by the converted first section. -/
theorem typed_independent_quote_pair {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (presentation : EmptyQuotePresentation host decls goal empty) {left right : CutSource scope decls}
    (leftEq : EmptyFaceRoot host left presentation.quote) (rightEq : EmptyFaceRoot host right presentation.quote)
    (leftNames : 0 < left.visibleNames) (rightNames : 0 < right.visibleNames) :
    let pair : CutSource scope decls → CutSource scope decls → CutSource scope decls :=
      CutSource.pair goal.form (constantPairTail goal)
    Nonempty (IndependentQuotePair host (pair left right) (pair presentation.quote right)
      (pair left presentation.quote) (pair presentation.quote presentation.quote)) := by
  obtain ⟨_, leftAt, leftType⟩ := quote_operand_type presentation leftEq
  obtain ⟨_, rightAt, rightType⟩ := quote_operand_type presentation rightEq
  obtain ⟨initial, checked⟩ := checked_constant_pair usesRegistry leftAt rightAt goal leftType rightType
  let pair : CutSource scope decls → CutSource scope decls → CutSource scope decls :=
      CutSource.pair goal.form (constantPairTail goal)
  have leftMove : ContextStep (multipleQuoteRules host) left presentation.quote :=
    .root ⟨.quote presentation leftEq, leftNames⟩
  have rightMove : ContextStep (multipleQuoteRules host) right presentation.quote :=
    .root ⟨.quote presentation rightEq, rightNames⟩
  have leftFirst : ContextStep (multipleQuoteRules host) (pair left right) (pair presentation.quote right) :=
    .pairLeft _ _ _ leftMove
  have rightAfter : ContextStep (multipleQuoteRules host) (pair presentation.quote right)
      (pair presentation.quote presentation.quote) :=
    .pairRight _ _ _ rightMove
  have same := (leftFirst.toEquality (multipleQuoteRules_sound host)).trans
    (rightAfter.toEquality (multipleQuoteRules_sound host))
  obtain ⟨final, finalAt, reads⟩ := same.transport checked
  exact ⟨⟨initial, final, checked, finalAt, reads, leftFirst, rightAfter,
    .pairRight _ _ _ rightMove, .pairLeft _ _ _ leftMove⟩⟩

/-- The actual opaque endpoints on the literal false face can be
quoted independently in an accepted pair. Either order reaches the
identical source containing both actual written empty quotations. -/
theorem actual_false_face_two_independent_quotes :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (source afterLeft afterRight common : CutSource scope decls),
      Nonempty (IndependentQuotePair host source afterLeft afterRight common) := by
  obtain ⟨left, right, _, residual⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (left.canonicalSource_sameRoot_cases right).resolve_left residual
  obtain ⟨_, presentation, leftEq, rightEq⟩ := opposite_endpoints_written_quote rfl left right opposite
  exact ⟨_, _, _, _, _, _, _, _, _,
    typed_independent_quote_pair rfl presentation leftEq rightEq (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
