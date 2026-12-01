import CubicalLexicalDirectEmptyQuoteTies

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- A witnessed empty equation can also contract at equal weight
when it reduces the preorder rank of explicit cuts. -/
def lexWitnessedEmptyCompactionRules (host : Host) : RootRelation :=
  ⟨fun first next => EmptyFaceRoot host first next ∧ next.visibleNames ≤ first.visibleNames ∧
    LexRankLt next first ∧ CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next)⟩

abbrev lexCompactCanonicalCheckedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  CanonicalMultipleEmptyStepFor (withCompaction host (lexWitnessedEmptyCompactionRules host)) host

abbrev LexCompactConversion (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => lexCompactCanonicalCheckedEmpty host a b ∨ lexCompactCanonicalCheckedEmpty host b a)
    first next

private def scriptLexRank (state : ScriptClass scope decls) : Nat × Nat :=
  Quotient.lift (s := scriptSetoid scope decls) lexRank
    (fun _ _ scripts => Prod.ext scripts.weight_eq (congrArg preorderValue scripts.preorderWord_eq)) state

private theorem computationOrder_structural_cases {before after : ComputationRank}
    (decrease : ComputationOrder after before) :
    Prod.Lex Nat.lt Nat.lt after.1.1 before.1.1 ∨ after.1.1 = before.1.1 := by
  cases decrease with
  | right => exact .inr rfl
  | left _ _ smaller =>
    cases smaller with
    | right => exact .inr rfl
    | left _ _ structural => exact .inl structural

private theorem oldStep_structural_cases {first next : ScriptClass scope decls}
    (move : QuotientScriptStep (checkedWithNameAliasRules host) first next) :
    Prod.Lex Nat.lt Nat.lt (scriptLexRank next) (scriptLexRank first) ∨ scriptLexRank next = scriptLexRank first := by
  obtain ⟨source, target, written, rfl, rfl⟩ := move
  have cases : ContextStep (checkedScriptWithCutRepair host) source target ∨
      ContextStep (checkedNameAliasRules host) source target := ContextStep.splitRootUnion written
  rcases cases with old | alias
  · exact computationOrder_structural_cases (checkedScriptWithCutRepair_rank_decreases ⟨_, _, old, rfl, rfl⟩)
  · exact .inr alias.checkedNameAlias_lexRank_eq

theorem lexWitnessedEmptyCompactionRules_sound (host : Host) :
    RootSound (lexWitnessedEmptyCompactionRules host) host := by
  rintro _ _ _ _ _ _ ⟨equation, _, _, _⟩
  cases equation with
  | equation empty firstAt nextAt reads => exact ContextualEquality.empty_face empty firstAt nextAt reads

theorem lexWitnessedEmptyCompactionRules_replay (host : Host) :
    RootScriptReplay (lexWitnessedEmptyCompactionRules host) := by
  rintro _ _ _ _ first next representative ⟨equation, names, decreases, witness⟩ scripts
  have firstClass : scriptClass first = scriptClass representative := Quotient.sound scripts
  have newRank : LexRankLt next representative := by
    rcases decreases with weight | ⟨equal, preorder⟩
    · exact .inl (Nat.lt_of_lt_of_le weight (Nat.le_of_eq scripts.weight_eq))
    · have bits := congrArg preorderValue scripts.preorderWord_eq
      exact .inr ⟨equal.trans scripts.weight_eq, Nat.lt_of_lt_of_le preorder (Nat.le_of_eq bits)⟩
  cases equation with
  | equation empty accepted reached exactGoal =>
    exact ⟨next, ⟨.equation empty (scripts.recheck accepted) reached exactGoal,
      scripts.visibleNames_eq ▸ names, newRank, firstClass ▸ witness⟩, .refl _⟩

private theorem lexCompaction_base_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (withCompaction host (lexWitnessedEmptyCompactionRules host)) first next) := by
  let inherited : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep (checkedWithNameAliasRules host) first next,
      checkedWithNameAliasRules_stronglyNormalizing host⟩
  let rank : WellFoundedRelation (Nat × Nat) := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (scriptLexRank q, q)) (Prod.lex rank inherited).wf)
  rintro _ _ ⟨first, next, written, rfl, rfl⟩
  have cases : ContextStep (checkedWithNameAliasRules host) first next ∨
      ContextStep (lexWitnessedEmptyCompactionRules host) first next := ContextStep.splitRootUnion written
  rcases cases with old | compact
  · have moved : QuotientScriptStep (checkedWithNameAliasRules host) (scriptClass first) (scriptClass next) :=
      ⟨first, next, old, rfl, rfl⟩
    rcases oldStep_structural_cases moved with smaller | same
    · exact .left _ _ smaller
    · change Prod.Lex rank.rel inherited.rel (scriptLexRank (scriptClass next), scriptClass next)
        (scriptLexRank (scriptClass first), scriptClass first)
      rw [same]
      exact .right _ moved
  · exact .left _ _ (compact.decreasesLex (fun root => root.2.2.1)).toProdLex

theorem lexCompactCanonicalCheckedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => lexCompactCanonicalCheckedEmpty host first next) :=
  canonicalMultipleEmptyFor_stronglyNormalizing host (withCompaction host (lexWitnessedEmptyCompactionRules host))
    (lexCompaction_base_stronglyNormalizing host)

theorem witnessedCompactStep_into_lex {first next : ScriptClass scope decls}
    (step : witnessedCompactCanonicalCheckedEmpty host first next) :
    lexCompactCanonicalCheckedEmpty host first next := by
  rcases step with ⟨old, counters⟩ | quote
  · refine .inl ⟨QuotientScriptStep.weakenRoots ?_ old, counters⟩
    intro _ _ _ _ _ _ root
    rcases root with checked | ⟨⟨eq, names, smaller⟩, witness⟩
    · exact .inl checked
    · exact .inr ⟨eq, names, .inl smaller, witness⟩
  · exact .inr quote

theorem lexCompactConversion_iff_canonical {first next : ScriptClass scope decls} :
    LexCompactConversion host first next ↔ CanonicalWrittenEmptyConversion host first next :=
  canonicalWithCompaction_conversion_iff host (lexWitnessedEmptyCompactionRules host) (fun root => root.2.2.2)

theorem ContextStep.lexWitnessedEmptyCompaction_into_canonical {first next : CutSource scope decls}
    (step : ContextStep (lexWitnessedEmptyCompactionRules host) first next) :
    lexCompactCanonicalCheckedEmpty host (scriptClass first) (scriptClass next) := by
  have names := step.visibleNames_le (rule := lexWitnessedEmptyCompactionRules host) (fun root => root.2.1)
  have structural := step.decreasesLex (fun root => root.2.2.1)
  have weight := structural.elim Nat.le_of_lt (fun same => Nat.le_of_eq same.1)
  exact .inl ⟨⟨first, next, step.weakenRoots Or.inr, rfl, rfl⟩, names, weight⟩

/-- On a formerly unresolved weight tie, a distinct preorder rank
orients a checked empty equation toward the smaller representative.
The witness is the original checked mixed fork. -/
theorem CanonicalEmptyQuoteRoot.lexWitnessed_join_or_equalRank
    {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextStep (checkedWithNameAliasRules host) source changed)
    (names : changed.visibleNames ≤ source.visibleNames) :
    ReductionJoin (lexCompactCanonicalCheckedEmpty host) (scriptClass quoted) (scriptClass changed) ∨
      (SmallUnquotedBranch changed quoted ∧ changed.lexRank = quoted.lexRank) := by
  rcases initial.witnessed_join_or_equalWeight competing names with joined | ⟨pending, weight⟩
  · exact .inl (joined.map id witnessedCompactStep_into_lex)
  have zero : quoted.visibleNames = 0 := by
    cases initial with
    | quote target _ _ => exact target.visibleNames_eq_zero
  have mass : quoted.reductionWeight = 3 := by
    cases initial with
    | quote target _ _ => exact target.reductionWeight_eq_three
  have forward : EmptyFaceRoot host quoted changed :=
    initial.reverse_equation_of_competing (competing.toEquality (checkedWithNameAliasRules_sound host))
  have backward : EmptyFaceRoot host changed quoted := by
    cases forward with
    | equation empty before after equal => exact .equation empty after before equal.symm
  have quoteStep : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quoted) :=
    .inr ⟨source, quoted, .root initial, rfl, rfl⟩
  have otherStep := competing.checkedNames_into_canonicalMultipleEmpty names
  rcases Nat.lt_trichotomy changed.preorderRank quoted.preorderRank with lower | same | higher
  · have root : (lexWitnessedEmptyCompactionRules host).moves quoted changed :=
      ⟨forward, Nat.le_of_eq (pending.noNames.trans zero.symm), .inr ⟨weight.trans mass.symm, lower⟩,
        .more (.inr quoteStep) (.single (.inl otherStep))⟩
    exact .inl ⟨_, .single (ContextStep.lexWitnessedEmptyCompaction_into_canonical (.root root)), .refl _⟩
  · exact .inr ⟨pending, Prod.ext (weight.trans mass.symm) same⟩
  · have root : (lexWitnessedEmptyCompactionRules host).moves changed quoted :=
      ⟨backward, Nat.le_of_eq (zero.trans pending.noNames.symm), .inr ⟨mass.trans weight.symm, higher⟩,
        .more (.inr otherStep) (.single (.inl quoteStep))⟩
    exact .inl ⟨_, .refl _, .single (ContextStep.lexWitnessedEmptyCompaction_into_canonical (.root root))⟩

/-- For actual principal computation, equal-rank ties with the
canonical inner cut also join. The remaining shapes name the
unmatched inner cut or the retained base of identity unglue. -/
theorem CanonicalEmptyQuote.lexPrincipal_join_or_unmatchedCut
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {source changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quote.quote)
    (principal : PrincipalRoot host source changed) :
    ReductionJoin (lexCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass changed) ∨
      (QuoteTieSpine changed ∧
        ((∃ written child, QuoteTieCore child ∧ changed = .ascribeBuilt written child ∧
          ¬ ScriptEquivalent child (emptyVariableCut decls goal empty)) ∨
        ∃ formed part, source = .unglue (.glue formed changed part))) := by
  classical
  have competing : ContextStep (checkedWithNameAliasRules host) source changed :=
    .root (.inl (checkedScriptWithCutRepair_includesPrincipal host principal))
  rcases initial.lexWitnessed_join_or_equalRank competing principal.visibleNames_le with joined | ⟨pending, rank⟩
  · exact .inl joined
  have weight : changed.reductionWeight = 3 :=
    (congrArg Prod.fst rank).trans quote.reductionWeight_eq_three
  have preorder : changed.preorderRank = 2 :=
    (congrArg Prod.snd rank).trans quote.preorderRank_eq_two
  have tie := (quoteTieSpine_iff_rank changed).mpr ⟨pending.noNames, weight, preorder⟩
  rcases principal.quoteTie_target tie with ⟨written, child, core, rfl⟩ | bare
  · by_cases same : ScriptEquivalent child (emptyVariableCut decls goal empty)
    · exact .inl ((quote.ascription_remainder_join initial principal same).map id witnessedCompactStep_into_lex)
    · exact .inr ⟨tie, .inl ⟨written, child, core, rfl, same⟩⟩
  · exact .inr ⟨tie, .inr bare⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EqualWeightCompactionExample

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open PathConfluenceObstruction (registry eqIso)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private def noFace : Face terminal where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev base := noFace.context
private abbrev site := Telescope.face (Telescope.empty terminal) noFace
private abbrev declarations := VariableDeclarations.default site
private theorem empty : EmptyCubeContext base := fun point => point.property

private def natAt (c : Presheaf.{0}) : Small c :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) : SurfaceReading scope :=
  let value : Section (natAt c) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt c)) value)

private abbrev domain := natAt base
private abbrev head : Derivation base domain := .given domain
private abbrev bodyScope := Telescope.term site domain
private abbrev bodyDecls := declarations.termExtension head

private def selected : SurfaceAt site head :=
  ⟨_, .convert head (FibrantIso.identity _) (numeral site).term, rfl⟩

private def innerCut := SubstitutionContext.singleTerm declarations head (.name 0) selected.member
private def outerCut : SubstitutionContext :=
  ⟨site, site, LexicalSubstitution.identity, LexicalSubstitution.Geometry.identity site, declarations, declarations⟩

private abbrev body : CutSource bodyScope bodyDecls := .variable 0
private abbrev application : CutSource site declarations := .apply (.lambda head body) (.name 7)
private abbrev source : CutSource site declarations := .cut outerCut application
private abbrev target : CutSource site declarations := .cut outerCut (.cut innerCut body)

private def targetReading : SurfaceReading site :=
  ((bodyDecls.readVariable 0).pull site innerCut.geometry.map).pull site outerCut.geometry.map

private def goal : ExpectedType base := ⟨targetReading.type, targetReading.formation⟩

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ _ := by
      classical
      exact if same : c = base then some (same.symm ▸ goal) else none
    termName scope _ := some (numeral scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem selectedExact : (numeral site).coerce registry head = some selected := by
  apply ((numeral site).coerce_exact registry head selected).mpr
  refine ⟨FibrantIso.identity _, ?_, rfl⟩
  classical
  change (if same : domain = domain then some (eqIso same) else none) = _
  exact dite_eq_left rfl

private theorem actualCompeting : ContextStep (checkedWithNameAliasRules fixture) source target :=
  .cut outerCut (.root (.inl (checkedScriptWithCutRepair_includesPrincipal fixture
    (.lambda (.variable _ 0) (.name rfl) selectedExact (.name 0)))))

private theorem preferredType : Forms fixture site declarations (.name (kind := .formation) 0) ⟨goal, none⟩ :=
  .typeName (by classical simp [fixture])

private noncomputable def quote : CanonicalEmptyQuote fixture declarations goal empty :=
  .ofPresentation (EmptyQuotePresentation.ofEqualityRegistry rfl _ empty preferredType)

private theorem actualQuotation : CanonicalEmptyQuoteRoot fixture source quote.quote := by
  have bodyAt : Derives fixture body (bodyDecls.readVariable 0) := .variable bodyDecls (0 : Fin 1)
  have targetAt : Derives fixture target targetReading := .cut (.cut bodyAt)
  have equality := actualCompeting.toEquality (checkedWithNameAliasRules_sound fixture)
  obtain ⟨before, sourceAt, exactRead⟩ := equality.symm.transport targetAt
  have sourceGoal : inferredExpected before.inferredMember = goal :=
    (congrArg inferredExpected exactRead).symm
  exact .quote quote (quote.presentation.emptyFaceRoot sourceAt sourceGoal) (.inl (by decide))

/-- The beta result retains two nested cuts at exactly the weight of the
canonical quote. The lexicographic repair joins this actual peak. -/
theorem actual_equal_weight_nested_cut_peak :
    CanonicalEmptyQuoteRoot fixture source quote.quote ∧
    ContextStep (checkedWithNameAliasRules fixture) source target ∧
    target.reductionWeight = quote.quote.reductionWeight ∧
    target.preorderRank ≠ quote.quote.preorderRank ∧
    ReductionJoin (lexCompactCanonicalCheckedEmpty fixture) (scriptClass quote.quote)
      (scriptClass target) := by
  refine ⟨actualQuotation, actualCompeting, rfl, by decide, ?_⟩
  rcases actualQuotation.lexWitnessed_join_or_equalRank actualCompeting (by decide) with joined | ⟨_, equal⟩
  · exact joined
  · have preorder := congrArg Prod.snd equal
    change 6 = 2 at preorder
    omega

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EqualWeightCompactionExample
