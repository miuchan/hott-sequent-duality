import CubicalLexicalDirectEmptyCompactionPeaks
import CubicalLexicalDirectContextLexRank

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- The payload of an innermost cut in a name-free quotation-rank tie. -/
def QuoteTieLeaf {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {variables : VariableDeclarations s} (term : CutSource s variables) : Prop :=
  match term with
  | .ascribe _ _ | .ascribeCode _ _ | .variable _ => True
  | _ => False

def QuoteTieCore {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {variables : VariableDeclarations s} (term : CutSource s variables) : Prop :=
  match term with
  | .cut _ child => QuoteTieLeaf child
  | _ => False

/-- An equal-rank remainder has one non-cut unary shell around
the cut, even when the shell itself binds a variable or dimension. -/
def QuoteTieSpine {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {variables : VariableDeclarations s} (term : CutSource s variables) : Prop :=
  match term with
  | .ascribeBuilt _ child | .ascribeBuiltCode _ child
  | .first child | .second child | .pathApply child _ | .unglue child
  | .lambda _ child | .pathAbstract child => QuoteTieCore child
  | _ => False

private theorem word_one (term : CutSource scope decls) (size : term.reductionWeight = 1) :
    term.preorderWord = [false] := by
  cases term <;> simp only [reductionWeight] at size
  all_goals first
    | rfl
    | omega
    | rename_i child
      have positive := reductionWeight_pos child
      omega
    | rename_i left right
      have positive := reductionWeight_pos left
      omega
    | rename_i lower upper line
      have positive := reductionWeight_pos lower
      omega

private theorem one_leaf_of_word (term : CutSource scope decls) (word : term.preorderWord = [false])
    (names : term.visibleNames = 0) : QuoteTieLeaf term := by
  have size : term.reductionWeight = 1 := (preorderWord_length term).symm.trans (congrArg List.length word)
  cases term <;> simp only [QuoteTieLeaf, reductionWeight, visibleNames] at *
  all_goals first
    | trivial
    | omega
    | rename_i child
      have positive := reductionWeight_pos child
      omega
    | rename_i left right
      have positive := reductionWeight_pos left
      omega
    | rename_i lower upper line
      have positive := reductionWeight_pos lower
      omega

private theorem core_of_word (term : CutSource scope decls) (word : term.preorderWord = [true, false])
    (names : term.visibleNames = 0) : QuoteTieCore term := by
  cases term <;> simp only [preorderWord, QuoteTieCore, visibleNames] at *
  all_goals first
    | exact one_leaf_of_word _ (List.cons.inj word).2 names
    | cases word

private theorem no_binary_word {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {variables : VariableDeclarations s}
    (left : CutSource scope decls) (right : CutSource s variables) :
    left.preorderWord ++ right.preorderWord ≠ [true, false] := by
  intro same
  have size := congrArg List.length same
  simp only [List.length_append, preorderWord_length, List.length_cons, List.length_nil] at size
  have lp := reductionWeight_pos left
  have rp := reductionWeight_pos right
  rw [word_one left (by omega)] at same
  cases same

private theorem no_ternary_word {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    {variables : VariableDeclarations s}
    (left middle : CutSource scope decls) (right : CutSource s variables) :
    (left.preorderWord ++ middle.preorderWord) ++ right.preorderWord ≠ [true, false] := by
  intro same
  have size := congrArg List.length same
  simp only [List.length_append, preorderWord_length, List.length_cons, List.length_nil] at size
  have lp := reductionWeight_pos left
  have mp := reductionWeight_pos middle
  have rp := reductionWeight_pos right
  omega

private theorem spine_of_word (term : CutSource scope decls) (word : term.preorderWord = [false, true, false])
    (names : term.visibleNames = 0) : QuoteTieSpine term := by
  cases term <;> simp only [preorderWord, QuoteTieSpine, visibleNames] at *
  all_goals first
    | exact core_of_word _ (List.cons.inj word).2 names
    | exact (no_binary_word _ _ (List.cons.inj word).2).elim
    | exact (no_ternary_word _ _ _ (List.cons.inj word).2).elim
    | cases word

private theorem word_of_rank_two_of_length_three (word : List Bool)
    (size : word.length = 3) (rank : preorderValue word = 2) : word = [false, true, false] := by
  cases word with
  | nil => cases size
  | cons front tail =>
    cases tail with
    | nil => cases size
    | cons middle tail =>
      cases tail with
      | nil => cases size
      | cons back tail =>
        have length : tail.length = 0 := by simpa using size
        cases List.length_eq_zero_iff.mp length
        cases front <;> cases middle <;> cases back <;> first | rfl | revert rank; decide

theorem quoteTieSpine_of_rank (term : CutSource scope decls) (names : term.visibleNames = 0)
    (size : term.reductionWeight = 3) (rank : term.preorderRank = 2) :
    QuoteTieSpine term :=
  spine_of_word term (word_of_rank_two_of_length_three _ ((preorderWord_length term).trans size) rank) names

private theorem tie_leaf_word {term : CutSource scope decls} (leaf : QuoteTieLeaf term) :
    term.preorderWord = [false] ∧ term.visibleNames = 0 := by
  cases term <;> simp_all only [QuoteTieLeaf, preorderWord, visibleNames] <;> trivial

private theorem tie_core_word {term : CutSource scope decls} (core : QuoteTieCore term) :
    term.preorderWord = [true, false] ∧ term.visibleNames = 0 := by
  cases term <;> simp only [QuoteTieCore] at core
  all_goals first
    | exact core.elim
    | obtain ⟨bits, names⟩ := tie_leaf_word core
      exact ⟨congrArg (true :: ·) bits, names⟩

private theorem tie_spine_word {term : CutSource scope decls} (spine : QuoteTieSpine term) :
    term.preorderWord = [false, true, false] ∧ term.visibleNames = 0 := by
  cases term <;> simp only [QuoteTieSpine] at spine
  all_goals first
    | exact spine.elim
    | obtain ⟨bits, names⟩ := tie_core_word spine
      exact ⟨congrArg (false :: ·) bits, names⟩

/-- The equal counter values characterize this exact syntactic shape. -/
theorem quoteTieSpine_iff_rank (term : CutSource scope decls) :
    QuoteTieSpine term ↔ term.visibleNames = 0 ∧ term.reductionWeight = 3 ∧ term.preorderRank = 2 := by
  refine ⟨?_, fun ⟨names, size, rank⟩ => quoteTieSpine_of_rank term names size rank⟩
  intro spine
  obtain ⟨bits, names⟩ := tie_spine_word spine
  exact ⟨names, (preorderWord_length term).symm.trans (congrArg List.length bits),
    congrArg preorderValue bits⟩

theorem QuoteTieSpine.preorder_eq {term : CutSource scope decls} (spine : QuoteTieSpine term) :
    term.preorderWord = [false, true, false] :=
  (tie_spine_word spine).1

/-- The quotation itself has the classified three-node spine. -/
theorem CanonicalEmptyQuote.preorderRank_eq_two {goal : ExpectedType context}
    {empty : EmptyCubeContext context} (quote : CanonicalEmptyQuote host decls goal empty) :
    quote.quote.preorderRank = 2 := rfl

/-- Among the principal rules a tied remainder is a checked type
ascription over a literal cut, or the retained base of identity unglue. -/
theorem PrincipalRoot.quoteTie_target {source target : CutSource scope decls}
    (step : PrincipalRoot host source target) (tie : QuoteTieSpine target) :
    (∃ written child, QuoteTieCore child ∧ target = .ascribeBuilt written child) ∨
      ∃ formed part, source = .unglue (.glue formed target part) := by
  cases step with
  | lambda _ _ _ _ | path _ _ | declaredPath _ _ _ _ _ _ => exact tie.elim
  | endpoint _ _ _ _ _ _ _ _ _ => exact .inl ⟨_, _, tie, rfl⟩
  | first _ _ | second _ _ | unglue _ _ _ _ => exact .inl ⟨_, _, tie, rfl⟩
  | unglueIdentity _ _ _ _ => exact .inr ⟨_, _, rfl⟩
  | kanFull _ _ _ _ _ _ _ _ _ => exact tie.elim

private theorem CanonicalEmptyQuote.alias_to_quote {goal : ExpectedType context}
    {empty : EmptyCubeContext context} (quote : CanonicalEmptyQuote host decls goal empty)
    {written : Expr .formation count scope.dimensionCount} {child : CutSource scope decls}
    {formed : Lexical.TypeReading context} {read : SurfaceReading scope} {selected : SurfaceAt scope formed.expected.form}
    (formation : Forms host scope decls written formed) (exactGoal : formed.expected = goal)
    (childAt : Derives host child read) (coercion : read.coerce host.lexical.conversions formed.expected.form = some selected)
    (childScripts : ScriptEquivalent child (emptyVariableCut decls goal empty)) :
    ReductionPath (canonicalMultipleCheckedEmpty host) (scriptClass (.ascribeBuilt written child))
      (scriptClass quote.quote) := by
  cases formed with
  | mk expected metadata =>
    change expected = goal at exactGoal
    cases exactGoal
    have sameTarget : scriptClass (.ascribeBuilt quote.presentation.written child) = scriptClass quote.quote :=
      Quotient.sound (.ascribeBuilt _ childScripts)
    rw [← sameTarget]
    let offered : EmptyQuotePresentation host decls goal empty :=
      ⟨written, metadata, formation, quote.presentation.restoration, quote.presentation.selected⟩
    rcases Nat.lt_or_eq_of_le (quote.least offered) with smaller | equal
    · have alias : AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt written child)
          (.ascribeBuilt quote.presentation.written child) :=
        .changeType formation quote.presentation.formed childAt coercion smaller
      have step : ContextStep (checkedWithNameAliasRules host) (.ascribeBuilt written child)
          (.ascribeBuilt quote.presentation.written child) :=
        .root (.inl (.inl (.inl (.inr alias))))
      exact .single (step.checkedNames_into_canonicalMultipleEmpty (Nat.le_refl _))
    · have literal : quote.presentation.written = written := writtenFormationRank_inj equal
      rw [literal]
      exact .refl _

/-- If the remainder already has the canonical inner cut in the
script quotient, its checked outer type normalizes to the chosen
least spelling, even when all three structural counters tie. -/
theorem CanonicalEmptyQuote.ascription_remainder_reaches
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {written : Expr .formation count scope.dimensionCount} {child : CutSource scope decls}
    (equation : EmptyFaceRoot host quote.quote (.ascribeBuilt written child))
    (childScripts : ScriptEquivalent child (emptyVariableCut decls goal empty)) :
    ReductionPath (canonicalMultipleCheckedEmpty host) (scriptClass (.ascribeBuilt written child))
      (scriptClass quote.quote) := by
  cases equation with
  | equation _ quoteAt changedAt same =>
    have quoteGoal : inferredExpected quote.presentation.reading.inferredMember = goal :=
      congrArg inferredExpected quote.presentation.reading_exact
    have exactQuote : inferredExpected _ = goal :=
      (congrArg (fun read : SurfaceReading scope => inferredExpected read.inferredMember)
        (sameReading quoteAt quote.presentation.checks)).trans quoteGoal
    have resultGoal := same.symm.trans exactQuote
    cases changedAt with
    | ascribeBuilt formation childAt coercion =>
      rename_i selected
      have formationGoal := (congrArg inferredExpected (SurfaceAt.literalReading selected)).symm.trans resultGoal
      exact quote.alias_to_quote formation formationGoal childAt coercion childScripts

theorem CanonicalEmptyQuote.ascription_remainder_join
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {source : CutSource scope decls} {written : Expr .formation count scope.dimensionCount}
    {child : CutSource scope decls}
    (quoteRoot : CanonicalEmptyQuoteRoot host source quote.quote)
    (principal : PrincipalRoot host source (.ascribeBuilt written child))
    (childScripts : ScriptEquivalent child (emptyVariableCut decls goal empty)) :
    ReductionJoin (witnessedCompactCanonicalCheckedEmpty host)
      (scriptClass quote.quote) (scriptClass (.ascribeBuilt written child)) := by
  have joins := quote.ascription_remainder_reaches (quoteRoot.reverse_equation_of_competing principal.toEquality)
    childScripts
  exact ⟨_, .refl _, joins.lift id (fun edge => .single (canonicalStep_into_witnessedCompact edge))⟩

/-- At exactly the quotation's formed binder, closing the newest
variable by any section has the canonical cut geometry. The written
argument code can be arbitrary. -/
theorem emptyVariableCut_sameBinder {goal : ExpectedType context}
    (empty : EmptyCubeContext context) (written : LexicalTerm count scope.dimensionCount)
    (argument : Section goal.type) :
    ScriptEquivalent (.cut (SubstitutionContext.singleTerm decls goal.form written argument)
      (.variable (0 : Fin (count + 1)))) (emptyVariableCut decls goal empty) := by
  cases empty_sections_equal empty argument (emptySystem empty)
  exact .cut (SubstitutionContext.singleTerm decls goal.form written (emptySystem empty))
    (.singleTerm (.name 0)) (Geometry.singleTerm scope (.name 0) (emptySystem empty)) rfl (.refl _)

/-- This criterion derives inner script equality for a tied peak
from the selected binder and the actual empty face. -/
theorem CanonicalEmptyQuote.sameBinder_remainder_join
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty) {source : CutSource scope decls}
    {written : Expr .formation count scope.dimensionCount} (script : LexicalTerm count scope.dimensionCount)
    (argument : Section goal.type)
    (quoteRoot : CanonicalEmptyQuoteRoot host source quote.quote)
    (competing : ContextualEquality host source (.ascribeBuilt written
      (.cut (SubstitutionContext.singleTerm decls goal.form script argument) (.variable (0 : Fin (count + 1)))))) :
    ReductionJoin (witnessedCompactCanonicalCheckedEmpty host) (scriptClass quote.quote)
      (scriptClass (.ascribeBuilt written
        (.cut (SubstitutionContext.singleTerm decls goal.form script argument) (.variable (0 : Fin (count + 1)))))) := by
  have joins := quote.ascription_remainder_reaches (quoteRoot.reverse_equation_of_competing competing)
    (emptyVariableCut_sameBinder empty script argument)
  exact ⟨_, .refl _, joins.lift id (fun edge => .single (canonicalStep_into_witnessedCompact edge))⟩

/-- A checked dependent second projection produces a tied mixed peak
when its second operand closes the newest variable at the selected
fibre. The converted first section still indexes that fibre. -/
theorem CanonicalEmptyQuote.dependentSecond_sameBinder_peak
    {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : CanonicalEmptyQuote host decls goal empty)
    {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    (chosen : PairPremises host head tail lhs rhs)
    (sameFibre : (⟨_, .pull tail chosen.left.member.member⟩ : ExpectedType context) = goal)
    (script : LexicalTerm count scope.dimensionCount) (argument : Section goal.type)
    (rightSyntax : rhs = .cut (SubstitutionContext.singleTerm decls goal.form script argument)
      (.variable (0 : Fin (count + 1))))
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail chosen.left.member.member⟩)}
    (formed : Forms host scope decls written ⟨⟨_, .pull tail chosen.left.member.member⟩, metadata⟩) :
    let source := CutSource.second (.pair head tail lhs rhs)
    let projection := CutSource.ascribeBuilt written rhs
    PrincipalRoot host source projection ∧ CanonicalEmptyQuoteRoot host source quote.quote ∧
      QuoteTieSpine projection ∧
      ReductionJoin (witnessedCompactCanonicalCheckedEmpty host) (scriptClass quote.quote) (scriptClass projection) := by
  subst rhs
  dsimp
  have principal := PrincipalRoot.second chosen formed
  have exactFibre : inferredExpected chosen.secondReadingOfPair.inferredMember = goal :=
    (congrArg inferredExpected chosen.second_exact_reading).trans sameFibre
  have larger : 3 < (CutSource.second (.pair head tail lhs
      (.cut (SubstitutionContext.singleTerm decls goal.form script argument)
        (.variable (0 : Fin (count + 1)))))).reductionWeight := by
    change 3 < lhs.reductionWeight + 2 + 1 + 1
    omega
  have quoteRoot := CanonicalEmptyQuoteRoot.quote quote
    (quote.presentation.emptyFaceRoot chosen.derivesSecond exactFibre) (.inr larger)
  exact ⟨principal, quoteRoot, True.intro, quote.sameBinder_remainder_join script argument quoteRoot principal.toEquality⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
