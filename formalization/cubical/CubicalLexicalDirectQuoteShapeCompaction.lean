import CubicalLexicalDirectLexEmptyCompaction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Count constructors other than the ascription, cut and variable
that constitute the canonical empty quotation. -/
def quoteShapeCost : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {ds : VariableDeclarations s} → CutSource s ds → Nat
  | _, _, _, _, .variable _ => 0
  | _, _, _, _, .name _ | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _ => 1
  | _, _, _, _, .ascribeBuilt _ body | _, _, _, _, .cut _ body => quoteShapeCost body
  | _, _, _, _, .ascribeBuiltCode _ body | _, _, _, _, .first body | _, _, _, _, .second body
  | _, _, _, _, .pathApply body _ | _, _, _, _, .unglue body | _, _, _, _, .lambda _ body
  | _, _, _, _, .pathAbstract body => quoteShapeCost body + 1
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    quoteShapeCost left + quoteShapeCost right + 1
  | _, _, _, _, .pathAt _ lower upper body =>
    quoteShapeCost lower + quoteShapeCost upper + quoteShapeCost body + 1
  | _, _, _, _, .compose _ cap _ walls =>
    quoteShapeCost cap + wallWeight (fun i => quoteShapeCost (walls i)) + 1

theorem ScriptEquivalent.quoteShapeCost_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.quoteShapeCost = next.quoteShapeCost := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | compose _ _ _ _ cap walls => simp only [quoteShapeCost, cap, funext walls]
  | _ => simp_all only [quoteShapeCost] <;> rfl

private theorem wallWeight_add_le_at {arity : Nat} {before after : Fin arity → Nat}
    (row : Fin arity) {minimum : Nat} (atRow : after row + minimum ≤ before row)
    (others : ∀ i, i ≠ row → before i = after i) :
    wallWeight after + minimum ≤ wallWeight before := by
  induction arity with
  | zero => exact row.elim0
  | succ arity previous =>
    cases row using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => before i.succ) = fun i => after i.succ :=
        funext (fun i => others i.succ (Fin.succ_ne_zero i))
      simp only [wallWeight, tail]
      omega
    | succ row =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have rest := previous (before := fun i => before i.succ) (after := fun i => after i.succ) row atRow
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWeight, head]
      omega

private theorem ContextStep.tracksQuoteShape {rule : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep rule first next) (minimum : Nat)
    (roots : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {before after : CutSource s ds}, rule.moves before after →
      after.preorderWord = before.preorderWord ∧ after.quoteShapeCost + minimum ≤ before.quoteShapeCost) :
    next.preorderWord = first.preorderWord ∧ next.quoteShapeCost + minimum ≤ first.quoteShapeCost := by
  induction step with
  | root move => exact roots move
  | @composeWall _ _ _ _ _ family cap guards before after row _ others ih =>
    have words : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases active : i = row
      · subst i
        exact ih.1
      · exact congrArg preorderWord (others i active).symm
    have cost := wallWeight_add_le_at row ih.2 (fun i different => congrArg quoteShapeCost (others i different))
    exact ⟨by simp only [preorderWord, words], by simp only [quoteShapeCost]; omega⟩
  | _ =>
    first
    | exact ih
    | simp_all only [preorderWord, quoteShapeCost, true_and] <;> omega

private theorem lexRank_eq_of_word {first next : CutSource scope decls} (same : next.preorderWord = first.preorderWord) :
    next.lexRank = first.lexRank := by
  have size := congrArg List.length same
  rw [preorderWord_length, preorderWord_length] at size
  exact Prod.ext size (congrArg preorderValue same)

private def quoteShapeRank (state : ScriptClass scope decls) : (Nat × Nat) × Nat :=
  Quotient.lift (s := scriptSetoid scope decls) (fun term => (term.lexRank, term.quoteShapeCost))
    (fun _ _ same => Prod.ext (lexRank_eq_of_word same.preorderWord_eq.symm).symm same.quoteShapeCost_eq)
    state

private abbrev ShapeOrder := Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt

private def structuralShapeRules : RootRelation :=
  ⟨fun before after => LexRankLt after before⟩

private def sameWordShapeRules (minimum : Nat) : RootRelation :=
  ⟨fun before after => after.preorderWord = before.preorderWord ∧
    after.quoteShapeCost + minimum ≤ before.quoteShapeCost⟩

private theorem oldRoot_shapeCases {first next : CutSource scope decls}
    (move : (checkedWithNameAliasRules host).moves first next) :
    LexRankLt next first ∨ (next.preorderWord = first.preorderWord ∧ next.quoteShapeCost ≤ first.quoteShapeCost) := by
  rcases move with ((((((((principal | fusion) | endpoint) | frame) | erase) | bridge) | alias) | annotation) | shortcut) | name
  · exact .inl (.inl (principalRules_decrease host principal))
  · exact .inl (.inl fusion.decreases)
  · exact .inl (endpointRepairAfterAscription_decreases host endpoint)
  · exact .inl (.inl (scriptFusionFrameRepair_decreases host frame))
  · exact .inl (.inl erase.decreases)
  · exact .inl bridge.decreases
  · cases alias
    exact .inr ⟨rfl, Nat.le_refl _⟩
  · cases annotation.1 <;> exact .inr ⟨rfl, Nat.le_refl _⟩
  · exact .inl (endpointCutShortcut_decreases (checkedScriptComputations host) host shortcut)
  · cases name
    exact .inr ⟨rfl, Nat.le_refl _⟩

private theorem oldStep_shapeCases {first next : CutSource scope decls}
    (step : ContextStep (checkedWithNameAliasRules host) first next) :
    ShapeOrder (next.lexRank, next.quoteShapeCost) (first.lexRank, first.quoteShapeCost) ∨
      (next.lexRank, next.quoteShapeCost) = (first.lexRank, first.quoteShapeCost) := by
  have split : ContextStep
      (⟨fun before after => structuralShapeRules.moves before after ∨ (sameWordShapeRules 0).moves before after⟩ :
        RootRelation) first next :=
    step.weakenRoots (firstRule := checkedWithNameAliasRules host) (fun root => oldRoot_shapeCases root)
  rcases split.splitRootUnion (left := structuralShapeRules) (right := sameWordShapeRules 0) with smaller | tracks
  · exact .inl (.left _ _ (smaller.decreasesLex id).toProdLex)
  · obtain ⟨words, costs⟩ := tracks.tracksQuoteShape 0 (fun root => root)
    have same := lexRank_eq_of_word words
    rcases Nat.lt_or_eq_of_le costs with lower | equal
    · exact .inl (same.symm ▸ .right _ lower)
    · exact .inr (Prod.ext same equal)

def shapeWitnessedEmptyCompactionRules (host : Host) : RootRelation :=
  ⟨fun first next => EmptyFaceRoot host first next ∧ next.visibleNames ≤ first.visibleNames ∧
    (LexRankLt next first ∨ (next.preorderWord = first.preorderWord ∧ next.quoteShapeCost < first.quoteShapeCost)) ∧
    CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next)⟩

abbrev shapeCompactCanonicalCheckedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  CanonicalMultipleEmptyStepFor (withCompaction host (shapeWitnessedEmptyCompactionRules host)) host

abbrev ShapeCompactConversion (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => shapeCompactCanonicalCheckedEmpty host a b ∨ shapeCompactCanonicalCheckedEmpty host b a)
    first next

theorem shapeWitnessedEmptyCompactionRules_sound (host : Host) :
    RootSound (shapeWitnessedEmptyCompactionRules host) host := by
  rintro _ _ _ _ _ _ ⟨equation, _, _, _⟩
  cases equation with
  | equation empty before after exactGoal => exact .empty_face empty before after exactGoal

theorem shapeWitnessedEmptyCompactionRules_replay (host : Host) :
    RootScriptReplay (shapeWitnessedEmptyCompactionRules host) := by
  rintro _ _ _ _ first next representative ⟨equation, names, smaller, witness⟩ scripts
  have firstClass : scriptClass first = scriptClass representative := Quotient.sound scripts
  have smaller' : LexRankLt next representative ∨
      (next.preorderWord = representative.preorderWord ∧ next.quoteShapeCost < representative.quoteShapeCost) := by
    rcases smaller with (weight | ⟨equal, preorder⟩) | ⟨word, shape⟩
    · exact .inl (.inl (scripts.weight_eq ▸ weight))
    · have sameRank : first.preorderRank = representative.preorderRank :=
        congrArg preorderValue scripts.preorderWord_eq
      exact .inl (.inr ⟨equal.trans scripts.weight_eq, sameRank ▸ preorder⟩)
    · exact .inr ⟨word.trans scripts.preorderWord_eq, scripts.quoteShapeCost_eq ▸ shape⟩
  cases equation with
  | equation empty accepted reached exactGoal =>
    exact ⟨next, ⟨.equation empty (scripts.recheck accepted) reached exactGoal,
      scripts.visibleNames_eq ▸ names, smaller', firstClass ▸ witness⟩, .refl _⟩

private theorem shapeStep_descent {first next : CutSource scope decls}
    (step : ContextStep (shapeWitnessedEmptyCompactionRules host) first next) :
    ShapeOrder (next.lexRank, next.quoteShapeCost) (first.lexRank, first.quoteShapeCost) := by
  have split : ContextStep
      (⟨fun before after => structuralShapeRules.moves before after ∨ (sameWordShapeRules 1).moves before after⟩ :
        RootRelation) first next :=
    step.weakenRoots (firstRule := shapeWitnessedEmptyCompactionRules host) (fun root => root.2.2.1)
  rcases split.splitRootUnion (left := structuralShapeRules) (right := sameWordShapeRules 1) with smaller | tracks
  · exact .left _ _ (smaller.decreasesLex id).toProdLex
  · obtain ⟨words, costs⟩ := tracks.tracksQuoteShape 1 (fun root => root)
    have same := lexRank_eq_of_word words
    exact same.symm ▸ .right _ costs

private theorem shapeOrder_weight_le {first next : (Nat × Nat) × Nat}
    (move : ShapeOrder next first) : next.1.1 ≤ first.1.1 := by
  cases move with
  | right => exact Nat.le_refl _
  | left _ _ lower =>
    cases lower with
    | right => exact Nat.le_refl _
    | left _ _ strict => exact Nat.le_of_lt strict

private theorem shapeCompaction_base_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (withCompaction host (shapeWitnessedEmptyCompactionRules host)) first next) := by
  let inherited : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep (checkedWithNameAliasRules host) first next,
      checkedWithNameAliasRules_stronglyNormalizing host⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (quoteShapeRank q, q))
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) inherited).wf)
  rintro _ _ ⟨first, next, written, rfl, rfl⟩
  have cases : ContextStep (checkedWithNameAliasRules host) first next ∨
      ContextStep (shapeWitnessedEmptyCompactionRules host) first next := ContextStep.splitRootUnion written
  rcases cases with old | compact
  · rcases oldStep_shapeCases old with smaller | same
    · exact .left _ _ smaller
    · change Prod.Lex ShapeOrder inherited.rel ((next.lexRank, next.quoteShapeCost), scriptClass next)
        ((first.lexRank, first.quoteShapeCost), scriptClass first)
      rw [same]
      exact .right _ ⟨first, next, old, rfl, rfl⟩
  · exact .left _ _ (shapeStep_descent compact)

theorem shapeCompactCanonicalCheckedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => shapeCompactCanonicalCheckedEmpty host first next) :=
  canonicalMultipleEmptyFor_stronglyNormalizing host (withCompaction host (shapeWitnessedEmptyCompactionRules host))
    (shapeCompaction_base_stronglyNormalizing host)

theorem lexCompactStep_into_shape {first next : ScriptClass scope decls}
    (step : lexCompactCanonicalCheckedEmpty host first next) :
    shapeCompactCanonicalCheckedEmpty host first next := by
  rcases step with ⟨old, counters⟩ | quote
  · refine .inl ⟨QuotientScriptStep.weakenRoots ?_ old, counters⟩
    intro _ _ _ _ _ _ root
    rcases root with checked | ⟨equation, names, structural, witness⟩
    · exact .inl checked
    · exact .inr ⟨equation, names, .inl structural, witness⟩
  · exact .inr quote

theorem shapeCompactConversion_iff_canonical {first next : ScriptClass scope decls} :
    ShapeCompactConversion host first next ↔ CanonicalWrittenEmptyConversion host first next :=
  canonicalWithCompaction_conversion_iff host (shapeWitnessedEmptyCompactionRules host) (fun root => root.2.2.2)

theorem ContextStep.shapeWitnessedEmptyCompaction_into_canonical {first next : CutSource scope decls}
    (step : ContextStep (shapeWitnessedEmptyCompactionRules host) first next) :
    shapeCompactCanonicalCheckedEmpty host (scriptClass first) (scriptClass next) := by
  have names := step.visibleNames_le (rule := shapeWitnessedEmptyCompactionRules host) (fun root => root.2.1)
  have weight : next.reductionWeight ≤ first.reductionWeight := shapeOrder_weight_le (shapeStep_descent step)
  exact .inl ⟨⟨first, next, step.weakenRoots Or.inr, rfl, rfl⟩, names, weight⟩

private def VariableLeaf {c : Presheaf.{0}} {n : Nat} {site : Telescope c n}
    {variables : VariableDeclarations site} (term : CutSource site variables) : Prop :=
  match term with
  | .variable _ => True
  | _ => False

private def VariableCut {c : Presheaf.{0}} {n : Nat} {site : Telescope c n}
    {variables : VariableDeclarations site} (term : CutSource site variables) : Prop :=
  match term with
  | .cut _ body => VariableLeaf body
  | _ => False

/-- A type ascription around a cut whose body is just a variable. -/
def AscribedVariableCut {c : Presheaf.{0}} {n : Nat} {site : Telescope c n}
    {variables : VariableDeclarations site} (term : CutSource site variables) : Prop :=
  match term with
  | .ascribeBuilt _ child => VariableCut child
  | _ => False

private theorem VariableLeaf.weight_eq_one {term : CutSource scope decls}
    (leaf : VariableLeaf term) : term.reductionWeight = 1 := by
  cases term <;> simp_all only [VariableLeaf, reductionWeight]

private theorem VariableCut.weight_eq_two {term : CutSource scope decls}
    (cut : VariableCut term) : term.reductionWeight = 2 := by
  cases term <;> simp only [VariableCut, reductionWeight] at *
  all_goals first | contradiction | exact congrArg (· + 1) (VariableLeaf.weight_eq_one cut)

theorem AscribedVariableCut.weight_eq_three {term : CutSource scope decls}
    (ascribed : AscribedVariableCut term) : term.reductionWeight = 3 := by
  cases term <;> simp only [AscribedVariableCut, reductionWeight] at *
  all_goals first | contradiction | exact congrArg (· + 1) (VariableCut.weight_eq_two ascribed)

private theorem zero_cost_variableLeaf {term : CutSource scope decls} (leaf : QuoteTieLeaf term)
    (zero : term.quoteShapeCost = 0) : VariableLeaf term := by
  cases term <;> simp_all only [QuoteTieLeaf, quoteShapeCost, VariableLeaf] <;> omega

private theorem zero_cost_variableCut {term : CutSource scope decls} (core : QuoteTieCore term)
    (zero : term.quoteShapeCost = 0) : VariableCut term := by
  cases term <;> simp only [QuoteTieCore, quoteShapeCost, VariableCut] at *
  all_goals first | contradiction | exact zero_cost_variableLeaf core zero

private theorem quoteShapeCost_zero_of_tie {term : CutSource scope decls} (spine : QuoteTieSpine term)
    (zero : term.quoteShapeCost = 0) : AscribedVariableCut term := by
  cases term <;> simp only [QuoteTieSpine, quoteShapeCost, AscribedVariableCut] at *
  all_goals first | contradiction | omega | exact zero_cost_variableCut spine zero

theorem CanonicalWrittenEmptyConversion.checked_goal_on_empty
    {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next))
    (empty : EmptyCubeContext context) (accepted : Derives host first reading) :
    EmptyFaceRoot host first next := by
  have observed := canonicalConversion_observe_eq conversion
  rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact, accepted.accepts] at observed
  obtain ⟨after, acceptedNext, equal⟩ := Option.map_eq_some_iff.mp observed.symm
  exact .equation empty accepted (eliminate_reflects host next after acceptedNext)
    (congrArg inferredExpected equal.symm)

private theorem EmptyFaceRoot.reverse_checked {first next : CutSource scope decls}
    (root : EmptyFaceRoot host first next) : EmptyFaceRoot host next first := by
  cases root with
  | equation empty before after equal => exact .equation empty after before equal.symm

theorem CanonicalWrittenEmptyConversion.symm {first next : ScriptClass scope decls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    CanonicalWrittenEmptyConversion host next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single edge.symm)

/-- At the checked empty goal, every old conversion from the canonical
quotation joins it by the extended rules unless the other term has the
exact zero-cost spine. This includes compatible compactions and finite
zigzags, not just one original principal fork. -/
theorem CanonicalEmptyQuote.shapeJoin_or_variableCut_of_conversion
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {changed : CutSource scope decls}
    (convert : CanonicalWrittenEmptyConversion host (scriptClass quote.quote) (scriptClass changed)) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) ∨
      AscribedVariableCut changed := by
  have forward := convert.checked_goal_on_empty empty quote.presentation.checks
  have backward := forward.reverse_checked
  have convertBack := CanonicalWrittenEmptyConversion.symm convert
  have towardQuote : (0 < changed.visibleNames ∨ 3 < changed.reductionWeight) →
      ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
    intro decreases
    exact ⟨_, .refl _, .single (.inr ⟨_, _, .root (.quote quote backward decreases), rfl, rfl⟩)⟩
  by_cases named : 0 < changed.visibleNames
  · exact .inl (towardQuote (.inl named))
  have names : changed.visibleNames = 0 := by omega
  have fromQuote : (LexRankLt changed quote.quote) →
      ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
    intro decreases
    have root : (shapeWitnessedEmptyCompactionRules host).moves quote.quote changed :=
      ⟨forward, Nat.le_of_eq (names.trans quote.visibleNames_eq_zero.symm), .inl decreases, convert⟩
    exact ⟨_, .single (ContextStep.shapeWitnessedEmptyCompaction_into_canonical (.root root)), .refl _⟩
  have toQuote : (LexRankLt quote.quote changed ∨
        (quote.quote.preorderWord = changed.preorderWord ∧ quote.quote.quoteShapeCost < changed.quoteShapeCost)) →
      ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) := by
    intro decreases
    have root : (shapeWitnessedEmptyCompactionRules host).moves changed quote.quote :=
      ⟨backward, Nat.zero_le _, decreases, convertBack⟩
    exact ⟨_, .refl _, .single (ContextStep.shapeWitnessedEmptyCompaction_into_canonical (.root root))⟩
  by_cases smaller : changed.reductionWeight < 3
  · apply Or.inl (fromQuote (.inl ?_))
    rwa [quote.reductionWeight_eq_three]
  by_cases larger : 3 < changed.reductionWeight
  · exact .inl (towardQuote (.inr larger))
  have tied : changed.reductionWeight = 3 := by omega
  by_cases earlier : changed.preorderRank < 2
  · apply Or.inl (fromQuote (.inr ⟨tied.trans quote.reductionWeight_eq_three.symm, ?_⟩))
    rwa [quote.preorderRank_eq_two]
  by_cases later : 2 < changed.preorderRank
  · apply Or.inl (toQuote (.inl (.inr ⟨quote.reductionWeight_eq_three.trans tied.symm, ?_⟩)))
    rwa [quote.preorderRank_eq_two]
  have preorder : changed.preorderRank = 2 := by omega
  have tie := (quoteTieSpine_iff_rank changed).mpr ⟨names, tied, preorder⟩
  by_cases zero : changed.quoteShapeCost = 0
  · exact .inr (quoteShapeCost_zero_of_tie tie zero)
  have word : quote.quote.preorderWord = [false, true, false] := rfl
  exact .inl (toQuote (.inr ⟨word.trans tie.preorder_eq.symm, Nat.pos_of_ne_zero zero⟩))

/-- The shape order applies to a competing checked step at any
compatible position, including steps below binders and in Kan walls. -/
theorem CanonicalEmptyQuote.shapeCompatible_join_or_variableCut
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {source changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quote.quote)
    (competing : ContextStep (checkedWithNameAliasRules host) source changed)
    (names : changed.visibleNames ≤ source.visibleNames) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) ∨
      AscribedVariableCut changed := by
  have quoteStep : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote.quote) :=
    .inr ⟨_, _, .root initial, rfl, rfl⟩
  have otherStep := competing.checkedNames_into_canonicalMultipleEmpty names
  exact quote.shapeJoin_or_variableCut_of_conversion (.more (.inr quoteStep) (.single (.inl otherStep)))

/-- Principal moves with the canonical cut also retain their earlier join
even when the added shape count is zero. -/
theorem CanonicalEmptyQuote.shapePrincipal_join_or_variableCut
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {source changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quote.quote)
    (principal : PrincipalRoot host source changed) :
    ReductionJoin (shapeCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) ∨
      AscribedVariableCut changed := by
  rcases quote.lexPrincipal_join_or_unmatchedCut initial principal with joined | _
  · exact .inl (joined.map id lexCompactStep_into_shape)
  have competing : ContextStep (checkedWithNameAliasRules host) source changed :=
    .root (.inl (checkedScriptWithCutRepair_includesPrincipal host principal))
  exact quote.shapeCompatible_join_or_variableCut initial competing principal.visibleNames_le

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
