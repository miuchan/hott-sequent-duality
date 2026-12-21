import CubicalNativeResidualReceiptDiscovery

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualGapNormalization

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch
  (Marker MarkQuery Located locateMarked locateMarked_complete markedRoots)
open NativeJudgement (CompatibleStep)
open NativeJudgement.StepSearch (Inspection)
open CertifiedResidualReplay (PrefixReceipt)
open ResidualReceiptDiscovery (Hints ready)
open GeneratedFormation (Names Resolver)
open NativeTerms (GuardBases)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- A missing answer is an obstruction only when the same native
    premise has an actual root reduction and neither reader answers it. -/
def unanswered (hints : Hints) (checks : Integrated.Partial.Query) : Marker :=
  fun proof => checks proof = none ∧ hints proof = none ∧
    ∃ after, Integrated.searchRoots.moves proof after

private abbrev opportunities (hints : Hints) (checks : Integrated.Partial.Query) :=
  ((Integrated.Partial.available checks).union (markedRoots (ready hints))).union (markedRoots (unanswered hints checks))

private theorem classify_root (hints : Hints) (checks : Integrated.Partial.Query)
    {proof after : NativeJudgement true scope a} (step : Integrated.searchRoots.moves proof after) :
    ∃ target, CompatibleStep (opportunities hints checks) proof target := by
  cases localCheck : checks proof with
  | none =>
    cases offered : hints proof with
    | none => exact ⟨proof, .root (.inr ⟨⟨localCheck, offered, after, step⟩, rfl⟩)⟩
    | some receipt => exact ⟨proof, .root (.inl (.inr ⟨by simp only [ready, offered, Option.isSome_some], rfl⟩))⟩
  | some result =>
    cases result with
    | found selected => exact ⟨selected.val, .root (.inl (.inl (.inr ⟨selected.property, localCheck⟩)))⟩
    | absent noStep => exact (noStep after step).elim

private theorem has_compatible {first next : NativeCutProof scope} (step : Integrated.Exact first next) :
    ∃ target, CompatibleStep Integrated.searchRoots first.proof target := by
  cases Integrated.exact_iff_compatible.mp step with
  | atProof occurrence => exact ⟨_, occurrence⟩

/-- After exhausting both readers, the full relation has a successor
    precisely when an actual unanswered root is present in a native frame. -/
theorem successor_iff_unanswered (hints : Hints) (checks : Integrated.Partial.Query)
    {source : NativeCutProof scope} (result : ResidualReceiptDiscovery.Result hints checks source) :
    (∃ next, Integrated.Full result.search.last next) ↔
      ∃ target, CompatibleStep (markedRoots (unanswered hints checks)) result.search.last.proof target := by
  constructor
  · rintro ⟨next, step⟩
    obtain ⟨smaller, exactStep⟩ := Integrated.full_progress step
    obtain ⟨_, occurrence⟩ := has_compatible exactStep
    obtain ⟨target, alternative⟩ := redirect_compatible (classify_root hints checks) occurrence
    rcases alternative.splitUnion with answered | missing
    · rcases answered.splitUnion with localStep | received
      · exact (result.search.exhausted target localStep).elim
      · exact (result.no_available hints checks received).elim
    · exact ⟨target, missing⟩
  · rintro ⟨target, missing⟩
    obtain ⟨next, selected⟩ := redirect_compatible (into := Integrated.searchRoots) (fun edge => by
      obtain ⟨next, head⟩ := edge.1.2.2
      exact ⟨next, .root head⟩) missing
    exact ⟨pack next, Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof selected))⟩

private noncomputable def testUnanswered (hints : Hints) (checks : Integrated.Partial.Query) :
    MarkQuery (unanswered hints checks) := fun proof => by
  classical
  exact if missing : unanswered hints checks proof then some ⟨missing⟩ else none

/-- Locate a genuinely reducible missing premise, recording its exact
    dependent scope and its frame in the current proof. -/
noncomputable def locate (hints : Hints) (checks : Integrated.Partial.Query) (proof : NativeCutProof scope) :
    Option (Located (unanswered hints checks) proof.proof) :=
  locateMarked (testUnanswered hints checks) proof.proof

theorem locate_iff_successor (hints : Hints) (checks : Integrated.Partial.Query)
    {source : NativeCutProof scope} (result : ResidualReceiptDiscovery.Result hints checks source) :
    (locate hints checks result.search.last).isSome = true ↔
      ∃ next, Integrated.Full result.search.last next := by
  rw [successor_iff_unanswered hints checks result]
  constructor
  · intro found
    obtain ⟨location, _⟩ := Option.isSome_iff_exists.mp found
    exact ⟨_, location.applyRoot ⟨location.marked, rfl⟩⟩
  · rintro ⟨_, occurrence⟩
    exact locateMarked_complete (testUnanswered hints checks) (fun proof actual => by
      unfold testUnanswered
      dsimp only
      rw [dite_eq_left actual]
      rfl) occurrence

noncomputable def repairAt (hints : Hints) (checks : Integrated.Partial.Query) {before : NativeCutProof scope}
    (location : Located (unanswered hints checks) before.proof) : NativeCutProof scope :=
  pack (location.frame.rebuild (Classical.choose location.marked.2.2))

theorem repairAt_exact (hints : Hints) (checks : Integrated.Partial.Query) {before : NativeCutProof scope}
    (location : Located (unanswered hints checks) before.proof) :
    Integrated.Exact before (repairAt hints checks location) := by
  apply Integrated.exact_iff_compatible.mpr
  cases before
  exact .atProof (location.applyRoot (Classical.choose_spec location.marked.2.2))

/-- Ask an additional reader only at a genuine gap of the two original
    interfaces. Its answers are typed inspections of the same root relation. -/
abbrev Fallback (hints : Hints) (checks : Integrated.Partial.Query) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true scope a), checks proof = none → hints proof = none →
      Option (Inspection Integrated.searchRoots.moves proof)

def withFallback (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks) : Hints :=
  fun proof =>
    match hint : hints proof with
    | some receipt => some receipt
    | none =>
      if untested : checks proof = none then
        match fallback proof untested hint with
        | some (.found selected) => some (PrefixReceipt.ofStep ⟨selected.val, .root selected.property⟩)
        | _ => none
      else none

theorem withFallback_preserves (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    (proof : NativeJudgement true scope a) {receipt : PrefixReceipt proof} (offered : hints proof = some receipt) :
    withFallback hints checks fallback proof = some receipt := by
  unfold withFallback
  dsimp only
  split
  · rename_i receipt existing
    exact existing.symm.trans offered
  · rename_i absent
    change hints proof = none at absent
    rw [absent] at offered
    contradiction

theorem withFallback_fills (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    (proof : NativeJudgement true scope a) (untested : checks proof = none) (missing : hints proof = none)
    {selected : {after // Integrated.searchRoots.moves proof after}}
    (accepted : fallback proof untested missing = some (.found selected)) :
    ready (withFallback hints checks fallback) proof := by
  unfold ready withFallback
  dsimp only
  split
  · rfl
  · rw [dite_eq_left untested, accepted]
    rfl

/-- A fallback is required to give positive answers only at unanswered
    premises which actually admit a root reduction. -/
def Covers (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {proof after : NativeJudgement true scope a}, Integrated.searchRoots.moves proof after →
    ∀ (untested : checks proof = none) (missing : hints proof = none),
      ∃ selected, fallback proof untested missing = some (.found selected)

private theorem no_enlarged_gap (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    (covers : Covers hints checks fallback) (proof : NativeJudgement true scope a) :
    ¬ unanswered (withFallback hints checks fallback) checks proof := by
  rintro ⟨untested, failed, after, edge⟩
  change withFallback hints checks fallback proof = none at failed
  cases original : hints proof with
  | some receipt =>
    rw [withFallback_preserves hints checks fallback proof original] at failed
    contradiction
  | none =>
    obtain ⟨selected, dispatched⟩ := covers edge untested original
    have present := withFallback_fills hints checks fallback proof untested original dispatched
    change (withFallback hints checks fallback proof).isSome = true at present
    rw [failed] at present
    contradiction

private theorem excludes_unanswered (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    (covers : Covers hints checks fallback) {proof after : NativeJudgement true scope a}
    (located : CompatibleStep (markedRoots (unanswered (withFallback hints checks fallback) checks)) proof after) : False := by
  induction located with
  | root missing => exact no_enlarged_gap hints checks fallback covers _ missing.1
  | _ => assumption

theorem terminal_of_covered_fallback (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    (covers : Covers hints checks fallback) {source : NativeCutProof scope}
    (result : ResidualReceiptDiscovery.Result (withFallback hints checks fallback) checks source) :
    ∀ next, ¬ Integrated.Full result.search.last next := by
  intro next step
  obtain ⟨_, located⟩ := (successor_iff_unanswered _ checks result).mp ⟨next, step⟩
  exact excludes_unanswered hints checks fallback covers located

/-- Covering only genuine gaps in reachable proofs suffices. The
    additional answer may use the actual enclosing dependent frame. -/
theorem terminal_of_reachable_gaps (hints : Hints) (checks : Integrated.Partial.Query) (fallback : Fallback hints checks)
    {source : NativeCutProof scope}
    (result : ResidualReceiptDiscovery.Result (withFallback hints checks fallback) checks source)
    (covers : ∀ current, SimpleFunctions.ReductionPath Integrated.Exact source current →
      ∀ location : Located (unanswered hints checks) current.proof,
        ∃ selected, fallback location.proof location.marked.1 location.marked.2.1 = some (.found selected)) :
    ∀ next, ¬ Integrated.Full result.search.last next := by
  intro next step
  have found := (locate_iff_successor _ checks result).mpr ⟨next, step⟩
  obtain ⟨location, _⟩ := Option.isSome_iff_exists.mp found
  have failed : withFallback hints checks fallback location.proof = none := location.marked.2.1
  have original : hints location.proof = none := by
    cases otherwise : hints location.proof with
    | none => rfl
    | some receipt =>
      rw [withFallback_preserves hints checks fallback location.proof otherwise] at failed
      contradiction
  let earlier : Located (unanswered hints checks) result.search.last.proof :=
    ⟨location.context, location.count, location.scope, location.type, location.member, location.proof,
      ⟨location.marked.1, original, location.marked.2.2⟩, location.frame⟩
  obtain ⟨selected, dispatched⟩ := covers _ result.search.trace earlier
  have present := withFallback_fills hints checks fallback location.proof location.marked.1 original dispatched
  change (withFallback hints checks fallback location.proof).isSome = true at present
  rw [failed] at present
  contradiction

/-- Complete any two certified partial readers on the existing native
    relation. At unanswered premises, the existence of a native root
    reduction is decided classically. -/
noncomputable def classicalFallback (hints : Hints) (checks : Integrated.Partial.Query) : Fallback hints checks :=
  fun proof _ _ => by
    classical
    exact if hasMove : ∃ after, Integrated.searchRoots.moves proof after then
      some (.found ⟨Classical.choose hasMove, Classical.choose_spec hasMove⟩)
    else some (.absent fun after step => hasMove ⟨after, step⟩)

theorem classicalFallback_covers (hints : Hints) (checks : Integrated.Partial.Query) :
    Covers hints checks (classicalFallback hints checks) := by
  intro site count localScope type member proof after edge untested missing
  unfold classicalFallback
  dsimp only
  rw [dite_eq_left ⟨after, edge⟩]
  exact ⟨_, rfl⟩

/-- Finish the real local search and receipt scan, with every added answer
    going through the same typed receipt mechanism as an original answer. -/
noncomputable def normalize (hints : Hints) (checks : Integrated.Partial.Query)
    (source : NativeCutProof scope) : Integrated.Result source :=
  let fallback : Fallback hints checks := classicalFallback hints checks
  let result := ResidualReceiptDiscovery.run (withFallback hints checks fallback) checks source
  ⟨result.search.last, result.search.trace,
    terminal_of_covered_fallback hints checks fallback (classicalFallback_covers hints checks) result,
    result.search.reads⟩

noncomputable def normalizeWritten (hints : Hints) (checks : Integrated.Partial.Query)
    (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option ((source : NativeCutProof scope) × Integrated.Result source) :=
  let fallback : Fallback hints checks := classicalFallback hints checks
  (ResidualReceiptDiscovery.runWritten (withFallback hints checks fallback) checks host recognizer resolve bases written).map
    fun ⟨source, result⟩ => ⟨source, result.search.last, result.search.trace,
      terminal_of_covered_fallback hints checks fallback (classicalFallback_covers hints checks) result,
      result.search.reads⟩

theorem normalizeWritten_checked (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, normalizeWritten hints checks host recognizer resolve bases written = some result ∧
      result.2.last.inferredMember = term.inferredMember := by
  obtain ⟨answer, returned, same⟩ := ResidualReceiptDiscovery.runWritten_reads
    (withFallback hints checks (classicalFallback hints checks)) checks host recognizer resolve bases checked selects
  unfold normalizeWritten
  dsimp only
  rw [returned]
  exact ⟨_, rfl, same⟩

theorem normalizeWritten_compiles (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {result : (source : NativeCutProof scope) × Integrated.Result source}
    (returned : normalizeWritten hints checks host recognizer resolve bases written = some result) :
    NativeTerms.compile host recognizer written = some result.1 := by
  unfold normalizeWritten ResidualReceiptDiscovery.runWritten at returned
  dsimp only at returned
  cases found : CertifiedResidualReplay.readInitial host recognizer resolve bases written with
  | none =>
    rw [found] at returned
    cases compiled : NativeTerms.compile host recognizer written with
    | none => simp only [compiled, Option.map_none] at returned; contradiction
    | some original =>
      simp only [compiled, Option.map_some, Option.some.injEq] at returned
      exact congrArg (some ∘ Sigma.fst) returned
  | some initial =>
    rw [found] at returned
    simp only [Option.map_some, Option.some.injEq] at returned
    exact initial.compiles.trans (congrArg (some ∘ Sigma.fst) returned)

theorem normalizeWritten_sound (hints : Hints) (checks : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {result : (source : NativeCutProof scope) × Integrated.Result source}
    (returned : normalizeWritten hints checks host recognizer resolve bases written = some result) :
    ∃ output, Written.Checks host recognizer written output ∧
      ∃ term, NativeTerms.termReading goal output = some term ∧ result.2.last.inferredMember = term.inferredMember := by
  have compiled := normalizeWritten_compiles hints checks host recognizer resolve bases returned
  have reads := NativeTerms.compile_reads host recognizer written
  rw [compiled, Option.map_some] at reads
  cases selected : Written.read host recognizer written with
  | none => simp only [selected, Option.bind_none, Option.map_none] at reads; contradiction
  | some output =>
    rw [selected, Option.bind_some] at reads
    obtain ⟨term, termRead, exactMember⟩ := Option.map_eq_some_iff.mp reads.symm
    exact ⟨output, Written.sound host recognizer written selected, term, termRead, result.2.reads.trans exactMember.symm⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualGapNormalization
