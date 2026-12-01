import CubicalLexicalDirectSyntaxDecode
import CubicalLexicalDirectCanonicalEmptyQuotes

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {goal : ExpectedType context} {empty : EmptyCubeContext context}

/-- Decide the goal test only at successful formation-reader outputs. -/
abbrev FormationGoalTest (host : Host) (decls : VariableDeclarations scope) (goal : ExpectedType context) :=
  ∀ (written : Expr .formation count scope.dimensionCount) (read : Lexical.TypeReading context),
    infer host scope decls written = some read → Decidable (read.expected = goal)

/-- The corresponding goal test for successful source checks. -/
abbrev SourceGoalTest (host : Host) (decls : VariableDeclarations scope) (goal : ExpectedType context) :=
  ∀ (source : CutSource scope decls) (read : SurfaceReading scope),
    eliminate host source = some read → Decidable (inferredExpected read.inferredMember = goal)

private def presentationOfReading
    (known : EmptyQuotePresentation host decls goal empty)
    {written : Expr .formation count scope.dimensionCount} {read : Lexical.TypeReading context}
    (accepted : infer host scope decls written = some read) (same : read.expected = goal) :
    EmptyQuotePresentation host decls goal empty := by
  cases read with
  | mk expected metadata =>
    change expected = goal at same
    subst expected
    exact ⟨written, metadata, (infer_iff host scope decls written _).mp accepted, known.restoration, known.selected⟩

@[simp] private theorem presentationOfReading_written
    (known : EmptyQuotePresentation host decls goal empty)
    {written : Expr .formation count scope.dimensionCount} {read : Lexical.TypeReading context}
    (accepted : infer host scope decls written = some read) (same : read.expected = goal) :
    (presentationOfReading known accepted same).written = written := by
  cases read
  cases same
  rfl

private def checkRank (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal) (key : Nat) :
    Option (EmptyQuotePresentation host decls goal empty) :=
  match SyntaxKey.decodeExprBodyNumber .formation count scope.dimensionCount key with
  | none => none
  | some written =>
    (infer host scope decls written).attach.bind fun read =>
      letI := equalGoal written read.val read.property
      if same : read.val.expected = goal then some (presentationOfReading known read.property same) else none

private theorem checkRank_exact
    (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal)
    {key : Nat} {found : EmptyQuotePresentation host decls goal empty}
    (checked : checkRank known equalGoal key = some found) :
    (SyntaxKey.exprTree found.written).number = key := by
  unfold checkRank at checked
  cases decoded : SyntaxKey.decodeExprBodyNumber .formation count scope.dimensionCount key with
  | none => simp [decoded] at checked
  | some written =>
    rw [decoded] at checked
    obtain ⟨read, _, chooses⟩ := Option.bind_eq_some_iff.mp checked
    split at chooses
    · cases chooses
      rw [presentationOfReading_written]
      exact (SyntaxKey.decodeExprBodyNumber_exact.mp decoded).symm
    · contradiction

private theorem checkRank_complete
    (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal)
    (other : EmptyQuotePresentation host decls goal empty) :
    (checkRank known equalGoal (SyntaxKey.exprTree other.written).number).isSome = true := by
  unfold checkRank
  rw [SyntaxKey.decodeExprBodyNumber_encode]
  dsimp only
  rw [Option.attach_eq_some _ ⟨_, other.formed.accepts⟩]
  simp

private def firstAccepted (select : Nat → Option α) (start : Nat) : Nat → Option (Nat × α)
  | 0 => none
  | length + 1 =>
    match select start with
    | some value => some (start, value)
    | none => firstAccepted select (start + 1) length

private theorem firstAccepted_exact {select : Nat → Option α} {length start key : Nat} {found : α}
    (chosen : firstAccepted select start length = some (key, found)) :
    start ≤ key ∧ key < start + length ∧ select key = some found ∧
      ∀ smaller, start ≤ smaller → smaller < key → select smaller = none := by
  induction length generalizing start with
  | zero => contradiction
  | succ length shorter =>
    cases checked : select start with
    | some value =>
      simp only [firstAccepted, checked, Option.some.injEq, Prod.mk.injEq] at chosen
      obtain ⟨rfl, rfl⟩ := chosen
      exact ⟨Nat.le_refl _, by omega, checked, fun _ low high => (Nat.not_lt_of_ge low high).elim⟩
    | none =>
      simp only [firstAccepted, checked] at chosen
      obtain ⟨lower, upper, accept, least⟩ := shorter chosen
      refine ⟨by omega, by omega, accept, fun smaller atStart before => ?_⟩
      by_cases same : smaller = start
      · exact same.symm ▸ checked
      · exact least smaller (by omega) before

private theorem firstAccepted_none {select : Nat → Option α} {length start : Nat}
    (missing : firstAccepted select start length = none) :
    ∀ key, start ≤ key → key < start + length → select key = none := by
  induction length generalizing start with
  | zero => intro _ _ _; omega
  | succ length shorter =>
    cases checked : select start with
    | some value => simp [firstAccepted, checked] at missing
    | none =>
      simp only [firstAccepted, checked] at missing
      intro key atStart later
      by_cases same : key = start
      · exact same.symm ▸ checked
      · exact shorter missing key (by omega) (by omega)

/-- Construct the actual least accepted quotation by bounded search on the
body keys. Their order agrees with the written rank at the fixed scope.
Exact goal comparison is the additional decision operation. -/
def CanonicalEmptyQuote.ofDecidableGoal (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal) :
    CanonicalEmptyQuote host decls goal empty :=
  let bound := (SyntaxKey.exprTree known.written).number
  match selected : firstAccepted (checkRank known equalGoal) 0 bound with
  | none =>
    ⟨known, fun other => Nat.le_of_not_gt fun smaller => by
      have earlier := (SyntaxKey.exprNumber_lt_iff_body_lt other.written known.written).mp smaller
      have rejected := firstAccepted_none selected _ (Nat.zero_le _) (by simpa only [Nat.zero_add] using earlier)
      have accepted := checkRank_complete known equalGoal other
      rw [rejected] at accepted
      contradiction⟩
  | some (key, found) =>
    have spec := firstAccepted_exact selected
    have number := checkRank_exact known equalGoal spec.2.2.1
    ⟨found, fun other => Nat.le_of_not_gt fun smaller => by
      have earlier := (SyntaxKey.exprNumber_lt_iff_body_lt other.written found.written).mp smaller
      have rejected := spec.2.2.2 _ (Nat.zero_le _) (by rwa [← number])
      have accepted := checkRank_complete known equalGoal other
      rw [rejected] at accepted
      contradiction⟩

theorem CanonicalEmptyQuote.ofDecidableGoal_exact (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal) :
    (CanonicalEmptyQuote.ofDecidableGoal known equalGoal).quote = (CanonicalEmptyQuote.ofPresentation known).quote :=
  CanonicalEmptyQuote.quotes_equal _ _

/-- Check and perform canonical quotation at this exact empty goal. -/
def findCanonicalEmptyQuote (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal) (sourceGoal : SourceGoalTest host decls goal)
    (source : CutSource scope decls) : Option (CutSource scope decls) := do
  let read ← (eliminate host source).attach
  letI := sourceGoal source read.val read.property
  if inferredExpected read.val.inferredMember = goal ∧ (0 < source.visibleNames ∨ 3 < source.reductionWeight) then
    some (CanonicalEmptyQuote.ofDecidableGoal known equalGoal).quote
  else
    none

theorem findCanonicalEmptyQuote_exact (known : EmptyQuotePresentation host decls goal empty)
    (equalGoal : FormationGoalTest host decls goal) (sourceGoal : SourceGoalTest host decls goal)
    {source target : CutSource scope decls} :
    findCanonicalEmptyQuote known equalGoal sourceGoal source = some target ↔
      (∃ read, Derives host source read ∧ inferredExpected read.inferredMember = goal) ∧
        CanonicalEmptyQuoteRoot host source target := by
  constructor
  · intro located
    obtain ⟨read, _, selects⟩ := Option.bind_eq_some_iff.mp located
    split at selects
    · rename_i tests
      have readAt := eliminate_reflects host source read.val read.property
      cases selects
      let chosen := CanonicalEmptyQuote.ofDecidableGoal known equalGoal
      exact ⟨⟨read.val, readAt, tests.1⟩, .quote chosen (chosen.presentation.emptyFaceRoot readAt tests.1) tests.2⟩
    · contradiction
  · rintro ⟨⟨read, readAt, sameGoal⟩, root⟩
    have decrease : 0 < source.visibleNames ∨ 3 < source.reductionWeight := by
      cases root with
      | quote _ _ smaller => exact smaller
    let chosen := CanonicalEmptyQuote.ofDecidableGoal known equalGoal
    have step : CanonicalEmptyQuoteRoot host source chosen.quote :=
      .quote chosen (chosen.presentation.emptyFaceRoot readAt sameGoal) decrease
    have sameTarget := step.targets_equal root
    unfold findCanonicalEmptyQuote
    rw [Option.attach_eq_some _ ⟨read, readAt.accepts⟩]
    simp [sameGoal, decrease, ← sameTarget, chosen]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
