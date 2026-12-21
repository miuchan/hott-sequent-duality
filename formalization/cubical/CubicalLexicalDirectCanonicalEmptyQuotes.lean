import CubicalLexicalDirectMultipleEmptyQuotes
import CubicalLexicalDirectScriptCriticalPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Canonicality concerns the accepted written type spelling at the
exact goal. Metadata and conversion proofs do not enter the
resulting written quotation. -/
structure CanonicalEmptyQuote (host : Host) (decls : VariableDeclarations scope)
    (goal : ExpectedType context) (empty : EmptyCubeContext context) where
  presentation : EmptyQuotePresentation host decls goal empty
  least : ∀ other : EmptyQuotePresentation host decls goal empty,
    writtenFormationRank presentation.written ≤ writtenFormationRank other.written

namespace CanonicalEmptyQuote

variable {goal : ExpectedType context} {empty : EmptyCubeContext context}

def quote (found : CanonicalEmptyQuote host decls goal empty) : CutSource scope decls :=
  found.presentation.quote

theorem exists_of_presentation (known : EmptyQuotePresentation host decls goal empty) :
    Nonempty (CanonicalEmptyQuote host decls goal empty) := by
  classical
  have choose (rank : Nat) :
      ∀ found : EmptyQuotePresentation host decls goal empty, writtenFormationRank found.written = rank →
        Nonempty (CanonicalEmptyQuote host decls goal empty) := by
    induction rank using Nat.strongRecOn with
    | ind rank smaller =>
      intro found exactRank
      by_cases lower : ∃ other : EmptyQuotePresentation host decls goal empty,
          writtenFormationRank other.written < rank
      · obtain ⟨earlier, earlierRank⟩ := lower
        exact smaller _ earlierRank earlier rfl
      · exact ⟨⟨found, fun other => Nat.le_of_not_gt (fun less => lower ⟨other, exactRank ▸ less⟩)⟩⟩
  exact choose _ known rfl

noncomputable def ofPresentation (known : EmptyQuotePresentation host decls goal empty) :
    CanonicalEmptyQuote host decls goal empty :=
  Classical.choice (exists_of_presentation known)

theorem quotes_equal (left right : CanonicalEmptyQuote host decls goal empty) : left.quote = right.quote := by
  have sameRank := Nat.le_antisymm (left.least right.presentation) (right.least left.presentation)
  have sameSpelling := writtenFormationRank_inj sameRank
  exact congrArg (writtenEmptyQuote decls goal empty) sameSpelling

@[simp] theorem visibleNames_eq_zero (found : CanonicalEmptyQuote host decls goal empty) :
    found.quote.visibleNames = 0 := rfl

@[simp] theorem reductionWeight_eq_three (found : CanonicalEmptyQuote host decls goal empty) :
    found.quote.reductionWeight = 3 := rfl

end CanonicalEmptyQuote

/-- A local quotation consumes primitive names, or removes syntax
around a name-free term that is strictly larger than the quote.
The second case is needed after an inner quotation consumed the
last visible name of the enclosing redex. -/
inductive CanonicalEmptyQuoteRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | quote {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {source : CutSource scope decls}
      {goal : ExpectedType context} {empty : EmptyCubeContext context}
      (target : CanonicalEmptyQuote host decls goal empty)
      (checked : EmptyFaceRoot host source target.quote)
      (smaller : 0 < source.visibleNames ∨ 3 < source.reductionWeight) :
      CanonicalEmptyQuoteRoot host source target.quote

def canonicalEmptyQuoteRules (host : Host) : RootRelation := ⟨CanonicalEmptyQuoteRoot host⟩

theorem CanonicalEmptyQuoteRoot.equation {source target : CutSource scope decls}
    (step : CanonicalEmptyQuoteRoot host source target) : EmptyFaceRoot host source target := by
  cases step with
  | quote _ checked _ => exact checked

theorem canonicalEmptyQuoteRules_sound (host : Host) : RootSound (canonicalEmptyQuoteRules host) host := by
  intro _ _ _ _ _ _ step
  cases (CanonicalEmptyQuoteRoot.equation step) with
  | equation empty before after same => exact ContextualEquality.empty_face empty before after same

theorem canonicalEmptyQuoteRules_replay (host : Host) : RootScriptReplay (canonicalEmptyQuoteRules host) := by
  intro _ _ _ _ source target representative step same
  cases step with
  | quote target checked smaller =>
    cases checked with
    | equation empty firstAt nextAt literal =>
      have rank : 0 < representative.visibleNames ∨ 3 < representative.reductionWeight :=
        smaller.imp (fun names => same.visibleNames_eq ▸ names) (fun weight => same.weight_eq ▸ weight)
      exact ⟨target.quote, .quote target (.equation empty (same.recheck firstAt) nextAt literal) rank, .refl _⟩

private theorem CanonicalEmptyQuote.reading_goal {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) :
    inferredExpected quote.presentation.reading.inferredMember = goal :=
  congrArg inferredExpected quote.presentation.reading_exact

private theorem CanonicalEmptyQuote.source_goal {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {source : CutSource scope decls}
    (move : EmptyFaceRoot host source quote.quote) :
    ∃ reading, Derives host source reading ∧ inferredExpected reading.inferredMember = goal := by
  cases move with
  | equation _ sourceAt targetAt shape =>
    have exactTarget := sameReading targetAt quote.presentation.checks
    exact ⟨_, sourceAt, shape.trans ((congrArg (fun read : SurfaceReading scope =>
      inferredExpected read.inferredMember) exactTarget).trans quote.reading_goal)⟩

/-- Two root choices for the same checked source force the same
goal, and the least accepted spelling makes their actual targets
literally equal. -/
theorem CanonicalEmptyQuoteRoot.targets_equal {source left right : CutSource scope decls}
    (one : CanonicalEmptyQuoteRoot host source left) (two : CanonicalEmptyQuoteRoot host source right) :
    left = right := by
  cases one with
  | quote leftQuote leftEq _ =>
    cases two with
    | quote rightQuote rightEq _ =>
      obtain ⟨_, firstAt, firstGoal⟩ := leftQuote.source_goal leftEq
      obtain ⟨_, nextAt, nextGoal⟩ := rightQuote.source_goal rightEq
      have readings := congrArg (fun read : SurfaceReading scope => inferredExpected read.inferredMember)
        (sameReading firstAt nextAt)
      have goals := firstGoal.symm.trans (readings.trans nextGoal)
      cases goals
      exact leftQuote.quotes_equal rightQuote

private theorem contextualQuote_targetWeight {source next : CutSource scope decls}
    (step : ContextStep (canonicalEmptyQuoteRules host) source next) : 3 ≤ next.reductionWeight := by
  induction step with
  | root move => cases move; exact Nat.le_refl 3
  | @composeWall _ _ _ _ _ _ _ _ before after index _ _ ih =>
    have row := wallWeight_ge (fun i => (after i).reductionWeight) index
    simp only [reductionWeight]
    omega
  | _ => simp only [reductionWeight] <;> omega

/-- A proper inner step leaves at least one constructor around its
checked quotation. The rewritten enclosing source is strictly
larger than a single quote. -/
theorem ContextStep.canonicalQuote_root_or_nested {source next : CutSource scope decls}
    (step : ContextStep (canonicalEmptyQuoteRules host) source next) :
    CanonicalEmptyQuoteRoot host source next ∨ 3 < next.reductionWeight := by
  cases step with
  | root atRoot => exact .inl atRoot
  | @composeWall _ _ _ _ _ _ _ _ before after index child _ =>
    have row := wallWeight_ge (fun i => (after i).reductionWeight) index
    have size := contextualQuote_targetWeight child
    simp only [reductionWeight]
    exact .inr (by omega)
  | ascribeBuilt _ child | ascribeBuiltCode _ child | cut _ child | lambda _ child
  | first child | second child | pathAbstract child | pathApply _ child | unglue child =>
    exact .inr (Nat.succ_le_succ (contextualQuote_targetWeight child))
  | applyFn _ child | applyArg _ child | pairLeft _ _ _ child | pairRight _ _ _ child
  | pathLower _ _ _ child | pathUpper _ _ _ child | pathBody _ _ _ child
  | glueBase _ _ child | gluePart _ _ child | composeCap _ _ _ child =>
    have size := contextualQuote_targetWeight child
    simp only [reductionWeight]
    exact .inr (by omega)

/-- A nested quote does not block a new quote at the enclosing
redex, even when the latter lost every visible name. Its ordinary
checker recovers the same literal expected formation. -/
theorem canonicalEmptyQuote_rootPeaks (host : Host) : RootContextPeaks (canonicalEmptyQuoteRules host) := by
  intro _ _ _ _ source left right chosen competing
  rcases competing.canonicalQuote_root_or_nested with atRoot | nested
  · have equal := CanonicalEmptyQuoteRoot.targets_equal chosen atRoot
    subst right
    exact ReductionJoin.refl _ _
  · cases chosen with
    | quote target checked _ =>
      obtain ⟨_, oldAt, oldGoal⟩ := target.source_goal checked
      obtain ⟨_, replayedAt, same⟩ := (competing.toEquality (canonicalEmptyQuoteRules_sound host)).transport oldAt
      have literal := (congrArg inferredExpected same).symm.trans oldGoal
      have newStep : CanonicalEmptyQuoteRoot host right target.quote :=
        .quote target (target.presentation.emptyFaceRoot replayedAt literal) (.inr nested)
      exact ⟨target.quote, .refl _, .single (.root newStep)⟩

private theorem namedQuote_context_lt {source next : CutSource scope decls}
    (step : ContextStep (multipleQuoteRules host) source next) : next.visibleNames < source.visibleNames := by
  induction step with
  | root event =>
    obtain ⟨quote, hasName⟩ := event
    cases quote
    exact hasName
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    have lower := wallWeight_lt_at index ih (fun i different => congrArg visibleNames (others i different))
    simp only [visibleNames]
    omega
  | _ => simp only [visibleNames] <;> omega

private def cleanupQuoteRules (host : Host) : RootRelation :=
  ⟨fun first next => CanonicalEmptyQuoteRoot host first next ∧ 3 < first.reductionWeight⟩

private theorem cleanupQuoteRules_decreases (host : Host) : RootDecreasing (cleanupQuoteRules host) := by
  intro _ _ _ _ _ _ step
  obtain ⟨entered, mass⟩ := step
  cases entered
  exact mass

private abbrev QuoteOrder := Prod.Lex Nat.lt Nat.lt

theorem canonicalQuote_measure_lt {source next : CutSource scope decls}
    (step : ContextStep (canonicalEmptyQuoteRules host) source next) :
    Prod.Lex Nat.lt Nat.lt (next.visibleNames, next.reductionWeight) (source.visibleNames, source.reductionWeight) := by
  have separated : ContextStep
      (⟨fun first next => (multipleQuoteRules host).moves first next ∨ (cleanupQuoteRules host).moves first next⟩ : RootRelation)
      source next := by
    apply step.weakenRoots
    intro _ _ _ _ _ _ edge
    cases edge with
    | quote target checked smaller =>
      rcases smaller with hasName | large
      · exact .inl ⟨.quote target.presentation checked, hasName⟩
      · exact .inr ⟨.quote target checked (.inr large), large⟩
  rcases ContextStep.splitRootUnion separated with named | cleanup
  · exact .left _ _ (namedQuote_context_lt named)
  · have names := cleanup.visibleNames_le (fun edge => by
      obtain ⟨step, _⟩ := edge
      cases step
      exact Nat.zero_le _)
    rcases Nat.lt_or_eq_of_le names with smaller | equal
    · exact .left _ _ smaller
    · rw [equal]
      exact .right _ (cleanup.decreases (cleanupQuoteRules_decreases host))

private theorem quoteOrder_wf : WellFounded QuoteOrder :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

theorem canonicalEmptyQuote_quotient_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (canonicalEmptyQuoteRules host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (visibleNamesOnClass q, scriptClassWeight q)) quoteOrder_wf)
  rintro _ _ ⟨first, next, step, rfl, rfl⟩
  exact canonicalQuote_measure_lt step

/-- The quote-only subsystem is confluent on the actual script
quotient. The same-root, nested, and independent operand cases
are all handled by the compatible peak criterion. -/
theorem canonicalEmptyQuote_quotient_confluent {source left right : ScriptClass scope decls}
    (first : ReductionPath (QuotientScriptStep (canonicalEmptyQuoteRules host)) source left)
    (next : ReductionPath (QuotientScriptStep (canonicalEmptyQuoteRules host)) source right) :
    ReductionJoin (QuotientScriptStep (canonicalEmptyQuoteRules host)) left right :=
  ReductionPath.newman (canonicalEmptyQuote_quotient_stronglyNormalizing host)
    (quotientScriptLocalPeaks_of_rootPeaks (canonicalEmptyQuoteRules_replay host)
      (fun atRoot competing => .ofJoin (canonicalEmptyQuote_rootPeaks host atRoot competing))) first next

/-- Add canonical quotations to a terminating base while retaining
its steps that increase neither measure. Quotation cleanup lowers
the structural weight when no visible name remains. -/
def CanonicalMultipleEmptyStepFor (base : RootRelation) (host : Host) (first next : ScriptClass scope decls) : Prop :=
  (QuotientScriptStep base first next ∧ visibleNamesOnClass next ≤ visibleNamesOnClass first ∧
    scriptClassWeight next ≤ scriptClassWeight first) ∨
  QuotientScriptStep (canonicalEmptyQuoteRules host) first next

theorem canonicalMultipleEmptyFor_stronglyNormalizing (host : Host) (base : RootRelation)
    (terminates : WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep base first next)) :
    WellFounded (fun next first : ScriptClass scope decls => CanonicalMultipleEmptyStepFor base host first next) := by
  let baseOrder : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep base first next, terminates⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun q => ((visibleNamesOnClass q, scriptClassWeight q), q))
    (Prod.lex ⟨QuoteOrder, quoteOrder_wf⟩ baseOrder).wf)
  intro next first step
  change Prod.Lex QuoteOrder baseOrder.rel ((visibleNamesOnClass next, scriptClassWeight next), next)
    ((visibleNamesOnClass first, scriptClassWeight first), first)
  rcases step with ⟨baseStep, namesLe, weightLe⟩ | ⟨before, after, actual, rfl, rfl⟩
  · rcases Nat.lt_or_eq_of_le namesLe with namesLess | namesEq
    · exact .left _ _ (.left _ _ namesLess)
    · rw [namesEq]
      rcases Nat.lt_or_eq_of_le weightLe with weightLess | weightEq
      · exact .left _ _ (.right _ weightLess)
      · rw [weightEq]
        exact .right _ baseStep
  · exact .left _ _ (canonicalQuote_measure_lt actual)

abbrev canonicalMultipleCheckedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  CanonicalMultipleEmptyStepFor (checkedWithNameAliasRules host) host

theorem canonicalMultipleCheckedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => canonicalMultipleCheckedEmpty host first next) :=
  canonicalMultipleEmptyFor_stronglyNormalizing host (checkedWithNameAliasRules host)
    (checkedWithNameAliasRules_stronglyNormalizing host)

theorem CanonicalMultipleEmptyStepFor.reading_eq {base : RootRelation} (sound : RootSound base host)
    {first next : ScriptClass scope decls} (step : CanonicalMultipleEmptyStepFor base host first next)
    (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  rcases step with ⟨old, _⟩ | quote
  · exact old.reading_eq sound receiver
  · exact quote.reading_eq (canonicalEmptyQuoteRules_sound host) receiver

theorem CanonicalMultipleEmptyStepFor.into_equations {base : RootRelation}
    {first next : ScriptClass scope decls} (move : CanonicalMultipleEmptyStepFor base host first next) :
    QuotientScriptStep (⟨fun source target => base.moves source target ∨ EmptyFaceRoot host source target⟩ : RootRelation)
      first next := by
  rcases move with ⟨old, _⟩ | newQuote
  · exact QuotientScriptStep.weakenRoots Or.inl old
  · exact QuotientScriptStep.weakenRoots (old := canonicalEmptyQuoteRules host)
      (fun root => Or.inr (CanonicalEmptyQuoteRoot.equation root)) newQuote

theorem ContextStep.checkedNames_into_canonicalMultipleEmpty {first next : CutSource scope decls}
    (step : ContextStep (checkedWithNameAliasRules host) first next) (names : next.visibleNames ≤ first.visibleNames) :
    canonicalMultipleCheckedEmpty host (scriptClass first) (scriptClass next) :=
  .inl ⟨⟨first, next, step, rfl, rfl⟩, names, checkedWithNameAliasRules_weight_nonincrease host step⟩

theorem retarget_empty_quote {goal : ExpectedType context} {empty : EmptyCubeContext context}
    {source : CutSource scope decls} (prior : EmptyQuotePresentation host decls goal empty)
    (canonical : CanonicalEmptyQuote host decls goal empty) (entered : EmptyFaceRoot host source prior.quote) :
    EmptyFaceRoot host source canonical.quote := by
  cases entered with
  | equation _ sourceAt targetAt evidence =>
    have targetExact := sameReading targetAt prior.checks
    have goalExact : inferredExpected prior.reading.inferredMember = goal :=
      congrArg inferredExpected prior.reading_exact
    exact canonical.presentation.emptyFaceRoot sourceAt
      (evidence.trans ((congrArg (fun read : SurfaceReading scope =>
        inferredExpected read.inferredMember) targetExact).trans goalExact))

/-- An actually checked quotation step under a type ascription
can consume the only name of its enclosing source. That parent
still re-quotes in one step at the exact same native formation. -/
theorem CanonicalEmptyQuote.checked_nested_cleanup
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (canonical : CanonicalEmptyQuote host decls goal empty) {child : CutSource scope decls}
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (entered : EmptyFaceRoot host child canonical.quote) (named : 0 < child.visibleNames) :
    let parent := CutSource.ascribeBuilt canonical.presentation.written child
    let afterward := CutSource.ascribeBuilt canonical.presentation.written canonical.quote
    CanonicalEmptyQuoteRoot host parent canonical.quote ∧
      ContextStep (canonicalEmptyQuoteRules host) parent afterward ∧
      afterward.visibleNames = 0 ∧ CanonicalEmptyQuoteRoot host afterward canonical.quote := by
  obtain ⟨read, oldAt, literal⟩ := canonical.source_goal entered
  have typeEq : read.type = goal.type := congrArg ExpectedType.type literal
  let iso := PathConfluenceObstruction.eqIso typeEq
  let selected : SurfaceAt scope goal.form := ⟨_, .convert goal.form iso read.term, rfl⟩
  have chose : read.coerce host.lexical.conversions goal.form = some selected := by
    apply (read.coerce_exact host.lexical.conversions goal.form _).mpr
    refine ⟨iso, ?_, rfl⟩
    rw [usesRegistry]
    classical
    change (if same : read.type = goal.type then some (PathConfluenceObstruction.eqIso same) else none) = some iso
    exact dite_eq_left typeEq
  have checkedParent := Derives.ascribeBuilt canonical.presentation.formed oldAt chose
  have goalAtParent : inferredExpected (SurfaceReading.ofDecorated selected.term).inferredMember = goal :=
    congrArg inferredExpected (SurfaceAt.literalReading selected)
  have outerEq := canonical.presentation.emptyFaceRoot checkedParent goalAtParent
  have inner : ContextStep (canonicalEmptyQuoteRules host)
      (.ascribeBuilt canonical.presentation.written child) (.ascribeBuilt canonical.presentation.written canonical.quote) :=
    .ascribeBuilt _ (.root (.quote canonical entered (.inl named)))
  obtain ⟨_, final, same⟩ := (inner.toEquality (canonicalEmptyQuoteRules_sound host)).transport checkedParent
  have finalGoal := (congrArg inferredExpected same).symm.trans goalAtParent
  exact ⟨.quote canonical outerEq (.inl named), inner, rfl,
    .quote canonical (canonical.presentation.emptyFaceRoot final finalGoal) (.inr (Nat.lt_succ_self 3))⟩

/-- Specialize to the repository's actual checked false-face
context and primitive end names. The nested residual has no visible
names, so its final join uses the structural cleanup rule. -/
theorem actual_false_face_name_free_nested_cleanup :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (before middle common : CutSource scope decls),
      CanonicalEmptyQuoteRoot host before common ∧
      ContextStep (canonicalEmptyQuoteRules host) before middle ∧
      middle.visibleNames = 0 ∧ CanonicalEmptyQuoteRoot host middle common := by
  obtain ⟨lower, upper, _, oldNonjoin⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (lower.canonicalSource_sameRoot_cases upper).resolve_left oldNonjoin
  obtain ⟨_, offered, left, _⟩ := opposite_endpoints_written_quote rfl lower upper opposite
  let canonical := CanonicalEmptyQuote.ofPresentation offered
  have leftCanonical := retarget_empty_quote offered canonical left
  exact ⟨_, _, _, _, _, _, _, _, canonical.checked_nested_cleanup rfl leftCanonical (Nat.zero_lt_succ 0)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
