import CubicalLexicalDirectEmptyCompaction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

namespace RankedCanonical

abbrev Rank := Nat × Nat
abbrev Lower := Prod.Lex Nat.lt Nat.lt

def counters (source : ScriptClass scope decls) : Rank :=
  (visibleNamesOnClass source, scriptClassWeight source)

private theorem convertReverse {first next : ScriptClass scope decls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    CanonicalWrittenEmptyConversion host next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single edge.symm)

def conversionSetoid (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Setoid (ScriptClass scope decls) where
  r := CanonicalWrittenEmptyConversion host
  iseqv :=
    ⟨fun first => .refl first, fun same => convertReverse same, fun first next => first.trans next⟩

/-- Retain the operational rank inside each certified conversion
class. A rank tie is identified only when a finite old conversion
already relates the representatives. -/
def rankedSetoid (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Setoid (ScriptClass scope decls) where
  r first next := counters first = counters next ∧ CanonicalWrittenEmptyConversion host first next
  iseqv :=
    ⟨fun first => ⟨rfl, .refl first⟩, fun same => ⟨same.1.symm, convertReverse same.2⟩,
      fun first next => ⟨first.1.trans next.1, first.2.trans next.2⟩⟩

abbrev Class (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  Quotient (rankedSetoid host scope decls)

def ofScript (host : Host) (source : ScriptClass scope decls) : Class host scope decls :=
  Quotient.mk _ source

def rank (source : Class host scope decls) : Rank :=
  Quotient.lift (s := rankedSetoid host scope decls) counters (fun _ _ same => same.1) source

def forget (source : Class host scope decls) : Quotient (conversionSetoid host scope decls) :=
  Quotient.lift (s := rankedSetoid host scope decls) (Quotient.mk (conversionSetoid host scope decls))
    (fun _ _ same => Quotient.sound (s := conversionSetoid host scope decls) same.2) source

def Step (first next : Class host scope decls) : Prop :=
  Lower (rank next) (rank first) ∧ forget first = forget next

theorem step_iff_certificate (first next : ScriptClass scope decls) :
    Step (ofScript host first) (ofScript host next) ↔
      Lower (counters next) (counters first) ∧ CanonicalWrittenEmptyConversion host first next :=
  and_congr_right (fun _ => ⟨Quotient.exact (s := conversionSetoid host scope decls),
    Quotient.sound (s := conversionSetoid host scope decls)⟩)

theorem stronglyNormalizing :
    WellFounded (fun next first : Class host scope decls => Step first next) :=
  Subrelation.wf (fun move => move.1) (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

private theorem steps_forget_eq {first next : Class host scope decls}
    (path : ReductionPath Step first next) : forget first = forget next := by
  induction path with
  | refl => rfl
  | more edge _ tail => exact edge.2.trans tail

private theorem eq_of_rank_forget {first next : Class host scope decls}
    (weights : rank first = rank next) (same : forget first = forget next) : first = next := by
  refine Quotient.inductionOn₂ (motive := fun a b : Class host scope decls =>
    rank a = rank b → forget a = forget b → a = b) first next ?_ weights same
  intro a b ranks exactConv
  exact Quotient.sound (s := rankedSetoid host scope decls)
    ⟨ranks, Quotient.exact (s := conversionSetoid host scope decls) exactConv⟩

private theorem rank_cases (first next : Rank) : Lower first next ∨ first = next ∨ Lower next first := by
  rcases first with ⟨firstNames, firstWeight⟩
  rcases next with ⟨nextNames, nextWeight⟩
  rcases Nat.lt_trichotomy firstNames nextNames with less | names | reverse
  · exact .inl (.left _ _ less)
  · subst nextNames
    rcases Nat.lt_trichotomy firstWeight nextWeight with less | same | reverse
    · exact .inl (.right _ less)
    · subst nextWeight
      exact .inr (.inl rfl)
    · exact .inr (.inr (.right _ reverse))
  · exact .inr (.inr (.left _ _ reverse))

theorem join_of_forget {first next : Class host scope decls} (same : forget first = forget next) :
    ReductionJoin Step first next := by
  rcases rank_cases (rank first) (rank next) with before | ranks | after
  · exact ⟨first, .refl _, .single ⟨before, same.symm⟩⟩
  · exact eq_of_rank_forget ranks same ▸ ReductionJoin.refl Step first
  · exact ⟨next, .single ⟨after, same⟩, .refl _⟩

theorem confluent {source first next : Class host scope decls}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next) :
    ReductionJoin Step first next :=
  join_of_forget ((steps_forget_eq left).symm.trans (steps_forget_eq right))

theorem join_iff_canonicalConversion (first next : ScriptClass scope decls) :
    ReductionJoin Step (ofScript host first) (ofScript host next) ↔
      CanonicalWrittenEmptyConversion host first next := by
  constructor
  · rintro ⟨_, left, right⟩
    exact Quotient.exact (s := conversionSetoid host scope decls)
      ((steps_forget_eq left).trans (steps_forget_eq right).symm)
  · intro same
    exact join_of_forget (Quotient.sound (s := conversionSetoid host scope decls) same)

private theorem actual_rank_weakens {first next : ScriptClass scope decls}
    (step : witnessedCompactCanonicalCheckedEmpty host first next) :
    Lower (counters next) (counters first) ∨ counters first = counters next := by
  rcases step with ⟨_, names, weight⟩ | quote
  · rcases Nat.lt_or_eq_of_le names with smaller | sameNames
    · exact .inl (.left _ _ smaller)
    · rcases Nat.lt_or_eq_of_le weight with smaller | sameWeight
      · unfold counters
        rw [sameNames]
        exact .inl (.right _ smaller)
      · exact .inr (Prod.ext sameNames.symm sameWeight.symm)
  · obtain ⟨_, _, actual, rfl, rfl⟩ := quote
    exact .inl (canonicalQuote_measure_lt actual)

/-- Every retained actual computation projects to a genuine ranked
step or to equality inside the rank-preserving quotient. -/
theorem actualStep_projects {first next : ScriptClass scope decls}
    (step : witnessedCompactCanonicalCheckedEmpty host first next) :
    ReductionPath Step (ofScript host first) (ofScript host next) := by
  have witness : CanonicalWrittenEmptyConversion host first next :=
    witnessedCompactConversion_iff_canonical.mp (.single (.inl step))
  rcases actual_rank_weakens step with smaller | equal
  · exact .single ((step_iff_certificate first next).mpr ⟨smaller, witness⟩)
  · have same : ofScript host first = ofScript host next :=
      Quotient.sound (s := rankedSetoid host scope decls) ⟨equal, witness⟩
    exact same ▸ .refl _

theorem actualPath_projects {first next : ScriptClass scope decls}
    (path : ReductionPath (witnessedCompactCanonicalCheckedEmpty host) first next) :
    ReductionPath Step (ofScript host first) (ofScript host next) :=
  path.lift (ofScript host) actualStep_projects

theorem reaches_normal (first : Class host scope decls) :
    ∃ normal, ReductionPath Step first normal ∧ ∀ next, ¬ Step normal next := by
  classical
  apply stronglyNormalizing.induction first
  intro source descend
  by_cases move : ∃ next, Step source next
  · obtain ⟨next, step⟩ := move
    obtain ⟨normal, path, done⟩ := descend next step
    exact ⟨normal, .more step path, done⟩
  · exact ⟨source, .refl _, fun next step => move ⟨next, step⟩⟩

/-- Once terminal representatives have been reached in the ranked
quotient, their equality reflects exactly the old witnessed
conversion. Finding its zigzag certificates is a separate problem. -/
theorem reachedNormal_eq_iff_canonicalConversion {first next : ScriptClass scope decls}
    {normalFirst normalNext : Class host scope decls}
    (left : ReductionPath Step (ofScript host first) normalFirst)
    (right : ReductionPath Step (ofScript host next) normalNext)
    (leftTerminal : ∀ after, ¬ Step normalFirst after)
    (rightTerminal : ∀ after, ¬ Step normalNext after) :
    normalFirst = normalNext ↔ CanonicalWrittenEmptyConversion host first next := by
  constructor
  · intro equal
    exact (join_iff_canonicalConversion first next).mp ⟨normalFirst, left, equal.symm ▸ right⟩
  · intro path
    have same := Quotient.sound (s := conversionSetoid host scope decls) path
    have normalSame : forget normalFirst = forget normalNext :=
      (steps_forget_eq left).symm.trans (same.trans (steps_forget_eq right))
    obtain ⟨_, fromLeft, fromRight⟩ := join_of_forget normalSame
    exact (ReductionPath.eq_of_normal leftTerminal fromLeft).trans
      (ReductionPath.eq_of_normal rightTerminal fromRight).symm

/-- A reached ranked normal class has a genuine written representative
that still checks with the complete original reading. -/
theorem reaches_checked_written_normal {source : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host source reading) :
    ∃ (written : CutSource scope decls) (result : SurfaceReading scope),
      ReductionPath Step (ofScript host (scriptClass source)) (ofScript host (scriptClass written)) ∧
      (∀ next, ¬ Step (ofScript host (scriptClass written)) next) ∧
      Derives host written result ∧ reading.inferredMember = result.inferredMember := by
  obtain ⟨normal, path, terminal⟩ := reaches_normal (ofScript host (scriptClass source))
  obtain ⟨representative, rfl⟩ := Quotient.exists_rep normal
  obtain ⟨written, rfl⟩ := Quotient.exists_rep representative
  have same : CanonicalWrittenEmptyConversion host (scriptClass source) (scriptClass written) :=
    Quotient.exact (s := conversionSetoid host scope decls) (steps_forget_eq path)
  have observations := canonicalConversion_observe_eq same
  change observeScriptClass host (scriptClass source) = observeScriptClass host (scriptClass written) at observations
  rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact,
    accepted.accepts] at observations
  obtain ⟨result, rechecked, exactRead⟩ := Option.map_eq_some_iff.mp observations.symm
  exact ⟨written, result, path, terminal, eliminate_reflects host written result rechecked, exactRead.symm⟩

end RankedCanonical

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
