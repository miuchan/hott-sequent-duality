import CubicalLexicalDirectEmptyCompaction
import CubicalLexicalDirectMixedCanonicalQuotes
import CubicalLexicalDirectCanonicalEqualityTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A competing exact computation can be checked against the
actual quotation at the original empty-face formation. -/
theorem CanonicalEmptyQuoteRoot.reverse_equation_of_competing
    {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextualEquality host source changed) :
    EmptyFaceRoot host quoted changed := by
  cases initial.equation with
  | equation empty before quoteAt formation =>
    obtain ⟨_, afterward, exactReading⟩ := competing.transport before
    exact .equation empty quoteAt afterward
      (formation.symm.trans (congrArg inferredExpected exactReading))

/-- In this mixed peak the compaction bounds at the quote are
exactly the disappearance of visible names and weight below three. -/
theorem CanonicalEmptyQuoteRoot.compaction_iff
    {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextualEquality host source changed) :
    (emptyCompactionRules host).moves quoted changed ↔
      changed.visibleNames = 0 ∧ changed.reductionWeight < 3 := by
  have quoteNames : quoted.visibleNames = 0 := by
    cases initial with
    | quote canonical _ _ => exact canonical.visibleNames_eq_zero
  have quoteWeight : quoted.reductionWeight = 3 := by
    cases initial with
    | quote canonical _ _ => exact canonical.reductionWeight_eq_three
  constructor
  · rintro ⟨_, names, weight⟩
    rw [quoteNames] at names
    exact ⟨Nat.eq_zero_of_le_zero names, quoteWeight ▸ weight⟩
  · rintro ⟨names, weight⟩
    exact ⟨initial.reverse_equation_of_competing competing,
      Nat.le_of_eq (names.trans quoteNames.symm), quoteWeight.symm ▸ weight⟩

/-- The compaction has the old written conversion witness from the
two arms of the actual peak. -/
theorem CanonicalEmptyQuoteRoot.witnessed_compaction_iff
    {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextStep (checkedWithNameAliasRules host) source changed)
    (names : changed.visibleNames ≤ source.visibleNames) :
    (witnessedEmptyCompactionRules host).moves quoted changed ↔
      changed.visibleNames = 0 ∧ changed.reductionWeight < 3 := by
  have oldQuote : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quoted) :=
    .inr ⟨source, quoted, .root initial, rfl, rfl⟩
  have oldChanged := competing.checkedNames_into_canonicalMultipleEmpty names
  have fromQuotation : CanonicalWrittenEmptyConversion host (scriptClass quoted) (scriptClass source) :=
    .single (.inr oldQuote)
  have conversion := fromQuotation.trans (.single (Or.inl oldChanged))
  have exactCompeting := competing.toEquality (checkedWithNameAliasRules_sound host)
  exact ⟨fun step => (initial.compaction_iff exactCompeting).mp step.1,
    fun bounds => ⟨(initial.compaction_iff exactCompeting).mpr bounds, conversion⟩⟩

/-- A mixed checked peak now joins unless its name-free remainder
has weight exactly three and still differs from the canonical
quote in the script quotient. -/
theorem CanonicalEmptyQuoteRoot.witnessed_join_or_equalWeight
    {source quoted changed : CutSource scope decls}
    (initial : CanonicalEmptyQuoteRoot host source quoted)
    (competing : ContextStep (checkedWithNameAliasRules host) source changed)
    (names : changed.visibleNames ≤ source.visibleNames) :
    ReductionJoin (witnessedCompactCanonicalCheckedEmpty host) (scriptClass quoted) (scriptClass changed) ∨
      (SmallUnquotedBranch changed quoted ∧ changed.reductionWeight = 3) := by
  rcases initial.compatible_join_or_small (checkedWithNameAliasRules_sound host) competing with joined | pending
  · obtain ⟨common, fromQuote, fromCompeting⟩ := joined
    exact .inl ⟨common, fromQuote.lift id (fun step => .single (canonicalStep_into_witnessedCompact step)),
      fromCompeting.lift id (fun step => .single (canonicalStep_into_witnessedCompact step))⟩
  · rcases Nat.lt_or_eq_of_le pending.small with smaller | tied
    · have compact := (initial.witnessed_compaction_iff competing names).mpr ⟨pending.noNames, smaller⟩
      exact .inl ⟨_, .single (ContextStep.witnessedEmptyCompaction_into_canonical (.root compact)), .refl _⟩
    · exact .inr ⟨pending, tied⟩

namespace MixedLambdaQuoteExample

/-- Both new relations repair the original variable-lambda peak
by a single checked compaction to its actual bare beta result.
The conservative step uses the existing two-edge zigzag. -/
theorem actual_variable_lambda_quote_compaction :
    ∃ (ambient : Presheaf.{0}) (scope : Telescope ambient 0)
      (decls : VariableDeclarations scope) (host : Host) (source beta quote : CutSource scope decls),
      canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass beta) ∧
      canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote) ∧
      ¬ ReductionJoin (canonicalMultipleCheckedEmpty host) (scriptClass beta) (scriptClass quote) ∧
      compactCanonicalCheckedEmpty host (scriptClass quote) (scriptClass beta) ∧
      witnessedCompactCanonicalCheckedEmpty host (scriptClass quote) (scriptClass beta) := by
  obtain ⟨_, _, _, host, source, beta, quote, betaRoot, quoteRoot, oldObstruction,
    reverse, noNames, betaWeight, quoteWeight⟩ := actual_variable_lambda_quote_compaction_data
  have betaStep : ContextStep (checkedWithNameAliasRules host) source beta :=
    .root (.inl (checkedScriptWithCutRepair_includesPrincipal host betaRoot))
  have oldBeta := betaStep.checkedNames_into_canonicalMultipleEmpty betaRoot.visibleNames_le
  have oldQuote : canonicalMultipleCheckedEmpty host (scriptClass source) (scriptClass quote) :=
    .inr ⟨source, quote, .root quoteRoot, rfl, rfl⟩
  have broad : (emptyCompactionRules host).moves quote beta := by
    exact ⟨reverse, noNames.symm ▸ Nat.zero_le _, betaWeight.symm ▸ quoteWeight.symm ▸ (by decide : 2 < 3)⟩
  have witnessed := (quoteRoot.witnessed_compaction_iff betaStep betaRoot.visibleNames_le).mpr
    ⟨noNames, betaWeight.symm ▸ (by decide : 2 < 3)⟩
  exact ⟨_, _, _, host, source, beta, quote, oldBeta, oldQuote, oldObstruction,
    ContextStep.emptyCompaction_into_canonical (.root broad),
    ContextStep.witnessedEmptyCompaction_into_canonical (.root witnessed)⟩

end MixedLambdaQuoteExample

/-- An old written conversion supplies both the checking evidence at
its target and the conservative compaction witness. -/
theorem CanonicalWrittenEmptyConversion.compact_checked
    {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next))
    (empty : EmptyCubeContext context) (accepted : Derives host first reading)
    (names : next.visibleNames ≤ first.visibleNames) (size : next.reductionWeight < first.reductionWeight) :
    witnessedCompactCanonicalCheckedEmpty host (scriptClass first) (scriptClass next) := by
  have observed := canonicalConversion_observe_eq conversion
  rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact, accepted.accepts] at observed
  obtain ⟨after, acceptedNext, equal⟩ := Option.map_eq_some_iff.mp observed.symm
  have same : inferredExpected reading.inferredMember = inferredExpected after.inferredMember :=
    congrArg inferredExpected equal.symm
  exact ContextStep.witnessedEmptyCompaction_into_canonical (.root
    ⟨⟨.equation empty accepted (eliminate_reflects host next after acceptedNext) same, names, size⟩, conversion⟩)

/-- A terminal checked source on an empty face has minimal weight
among representatives of its old written conversion class with no
more visible names. -/
theorem witnessedCompact_terminal_minimal {first : CutSource scope decls} {reading : SurfaceReading scope}
    (empty : EmptyCubeContext context) (accepted : Derives host first reading)
    (terminal : ∀ q, ¬ witnessedCompactCanonicalCheckedEmpty host (scriptClass first) q)
    {next : CutSource scope decls}
    (conversion : CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next))
    (names : next.visibleNames ≤ first.visibleNames) :
    first.reductionWeight ≤ next.reductionWeight :=
  Nat.le_of_not_gt (fun size => terminal _ (conversion.compact_checked empty accepted names size))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
