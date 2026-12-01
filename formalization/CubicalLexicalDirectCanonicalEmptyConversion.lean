import CubicalLexicalDirectCanonicalEmptyQuotes
import CubicalLexicalDirectMultipleEmptyConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

abbrev CanonicalWrittenEmptyConversion (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => canonicalMultipleCheckedEmpty host a b ∨ canonicalMultipleCheckedEmpty host b a)
    first next

private def quoteTransportRules (host : Host) : RootRelation :=
  ⟨fun first next => CanonicalEmptyQuoteRoot host first next ∨ AscriptionAliasRoot host writtenFormationRank first next⟩

private theorem quoteTransport_into_canonical {first next : CutSource scope decls}
    (move : ContextStep (quoteTransportRules host) first next) :
    canonicalMultipleCheckedEmpty host (scriptClass first) (scriptClass next) := by
  have cases : ContextStep (canonicalEmptyQuoteRules host) first next ∨
      ContextStep (ascriptionAliasRules host writtenFormationRank) first next := ContextStep.splitRootUnion move
  rcases cases with quote | alias
  · exact .inr ⟨_, _, quote, rfl, rfl⟩
  · have included : ContextStep (checkedWithNameAliasRules host) first next :=
      alias.weakenRoots (nextRule := checkedWithNameAliasRules host) (fun root => .inl (.inl (.inl (.inr root))))
    exact included.checkedNames_into_canonicalMultipleEmpty
      (alias.visibleNames_le (rule := ascriptionAliasRules host writtenFormationRank)
        (fun root => by cases root; exact Nat.le_refl _))

private theorem quoteTransport_path {first next : CutSource scope decls}
    (path : SourceConversion (quoteTransportRules host) first next) :
    CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next) :=
  path.lift scriptClass (fun edge => .single (edge.imp quoteTransport_into_canonical quoteTransport_into_canonical))

private theorem quote_ascription_to_canonical {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (original : EmptyQuotePresentation host decls goal empty) (canonical : CanonicalEmptyQuote host decls goal empty) :
    SourceConversion (quoteTransportRules host) original.quote canonical.quote := by
  rcases Nat.lt_or_eq_of_le (canonical.least original) with smaller | equal
  · have selected : (emptyVariableReading decls goal empty).coerce host.lexical.conversions goal.form =
        some original.chosen :=
      ((emptyVariableReading decls goal empty).coerce_exact host.lexical.conversions goal.form _).mpr
        ⟨original.restoration, original.selected, rfl⟩
    exact .single (.inl (.root (.inr (.changeType original.formed canonical.presentation.formed
      (emptyVariableCut_checked host decls goal empty) selected smaller))))
  · have spelling := writtenFormationRank_inj equal
    have equalQuote : canonical.quote = original.quote :=
      congrArg (writtenEmptyQuote decls goal empty) spelling
    exact equalQuote.symm ▸ .refl original.quote

private theorem originalQuote_expands {first next : CutSource scope decls}
    (move : (multipleQuoteRules host).moves first next) :
    SourceConversion (quoteTransportRules host) first next := by
  obtain ⟨entered, positive⟩ := move
  cases entered with
  | quote prior checked =>
    let canonical := CanonicalEmptyQuote.ofPresentation prior
    have install : CanonicalEmptyQuoteRoot host first canonical.quote :=
      .quote canonical (retarget_empty_quote prior canonical checked) (.inl positive)
    have reaches : SourceConversion (quoteTransportRules host) first canonical.quote :=
      .single (.inl (.root (.inl install)))
    exact reaches.trans (quote_ascription_to_canonical prior canonical).reverse

private theorem canonicalConversion_reverse {first next : ScriptClass scope decls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    CanonicalWrittenEmptyConversion host next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single edge.symm)

private theorem previousMultipleStep_expands {first next : ScriptClass scope decls}
    (move : multipleCheckedWrittenEmpty host first next) : CanonicalWrittenEmptyConversion host first next := by
  rcases move with ⟨old, names⟩ | quote
  · exact .single (.inl (.inl ⟨old, names, old.checkedNameAliasWeight_le⟩))
  · obtain ⟨source, target, written, rfl, rfl⟩ := quote
    exact quoteTransport_path (written.convert_via_roots originalQuote_expands)

/-- The least-code requirement preserves all equations of the previous
multiple-quotation calculus. An old quotation is recovered through the
actual compatible alias of its checked outer type. -/
theorem multipleWrittenEmpty_conversion_into_canonical {first next : ScriptClass scope decls}
    (path : MultipleWrittenEmptyConversion host first next) : CanonicalWrittenEmptyConversion host first next :=
  path.lift id (fun edge => edge.elim previousMultipleStep_expands
    (fun backward => canonicalConversion_reverse (previousMultipleStep_expands backward)))

theorem checkedConversion_into_canonicalWrittenEmpty {first next : ScriptClass scope decls}
    (path : ScriptClassConversion (checkedWithNameAliasRules host) first next) :
    CanonicalWrittenEmptyConversion host first next :=
  multipleWrittenEmpty_conversion_into_canonical (checkedConversion_into_multipleWrittenEmpty path)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
