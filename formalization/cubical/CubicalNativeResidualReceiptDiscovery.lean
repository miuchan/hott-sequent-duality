import CubicalNativeCertifiedResidualReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptDiscovery

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch
  (Marker MarkQuery Located locateMarked locateMarked_complete markedRoots)
open NativeJudgement (CompatibleStep)
open Integrated.Partial (Query Run)
open CertifiedResidualReplay (PrefixReceipt readInitial)
open SimpleFunctions (ReductionPath)
open NativeTerms (GuardBases)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- At each actual native premise a reader can supply a checked,
    nonempty exact prefix, indexed by that premise. -/
abbrev Hints :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A},
    (proof : NativeJudgement true scope a) → Option (PrefixReceipt proof)

variable (hints : Hints)

abbrev ready : Marker := fun proof => (hints proof).isSome = true

private def test : MarkQuery (ready hints) := fun proof =>
  match actual : hints proof with
  | none => none
  | some _ => some ⟨by simp only [ready, actual, Option.isSome_some]⟩

private theorem test_complete {A : Small c} {a : Section A} (proof : NativeJudgement true scope a)
    (eligible : ready hints proof) : (test hints proof).isSome = true := by
  obtain ⟨receipt, found⟩ := Option.isSome_iff_exists.mp eligible
  unfold test
  split
  · rename_i denied
    rw [found] at denied
    cases denied
  · rfl

/-- The retained frame is the one in the present residual. The receipt
    carries the exact local native type and section. -/
structure Found (proof : NativeCutProof scope) where
  position : Located (ready hints) proof.proof
  receipt : PrefixReceipt position.proof

/-- Search every compatible proof position for a positive receipt.
    Positions with no receipt are skipped during this scan. -/
def find (proof : NativeCutProof scope) : Option (Found hints proof) :=
  (locateMarked (test hints) proof.proof).map fun location => ⟨location, (hints location.proof).get location.marked⟩

theorem find_complete {proof : NativeCutProof scope} {next : NativeJudgement true scope proof.member}
    (present : CompatibleStep (markedRoots (ready hints)) proof.proof next) : (find hints proof).isSome = true := by
  rw [find, Option.isSome_map]
  exact locateMarked_complete (test hints) (test_complete hints) present

theorem find_iff (proof : NativeCutProof scope) : (find hints proof).isSome = true ↔
    ∃ next, CompatibleStep (markedRoots (ready hints)) proof.proof next := by
  constructor
  · intro found
    obtain ⟨hit, _⟩ := Option.isSome_iff_exists.mp found
    let location := hit.position
    exact ⟨location.frame.rebuild location.proof, location.applyRoot ⟨location.marked, rfl⟩⟩
  · rintro ⟨_, present⟩
    exact find_complete hints present

namespace Found

variable {hints} {proof : NativeCutProof scope} (hit : Found hints proof)

def rebuild : PrefixReceipt proof.proof := hit.receipt.reframe hit.position.frame

def target : NativeCutProof scope := pack hit.rebuild.reduct

theorem trace : ReductionPath Integrated.Exact proof hit.target :=
  hit.rebuild.trace.lift pack (fun step => .single (Integrated.exact_iff_compatible.mpr (.atProof step)))

private theorem target_ne : hit.target ≠ proof := by
  intro same
  have packed : pack hit.rebuild.reduct = pack proof.proof := same
  have exact : hit.rebuild.reduct = proof.proof := eq_of_heq (NativeCutProof.mk.inj packed).2.2
  exact hit.rebuild.progress exact.symm

end Found

private abbrev Earlier (scope : Telescope c n) :=
  Relation.TransGen (fun (next before : NativeCutProof scope) => Integrated.Exact before next)

private theorem descends {before after : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact before after) : after = before ∨ Earlier scope after before := by
  induction trace with
  | refl => exact .inl rfl
  | more step _ rest =>
    rcases rest with rfl | more
    · exact .inr (.single step)
    · exact .inr (.tail more step)

private theorem descends_after_local {before : NativeCutProof scope} {check : Query}
    (localRun : Run check before) (hit : Found hints localRun.last) : Earlier scope hit.target before := by
  have positive := (descends hit.trace).resolve_left hit.target_ne
  rcases descends localRun.trace with same | prior
  · exact (congrArg (fun endpoint => Earlier scope hit.target endpoint) same).mp positive
  · exact positive.trans prior

variable (check : Query)

/-- The result retains both the genuine reduction path and a negative
    certificate for the final complete scan of the available receipts. -/
structure Result (source : NativeCutProof scope) where
  search : Run check source
  used : Nat
  exhausted : find hints search.last = none

def Result.prepend {first next : NativeCutProof scope} (path : ReductionPath Integrated.Exact first next)
    (last : Result hints check next) : Result hints check first :=
  ⟨last.search.prepend path, last.used, last.exhausted⟩

private def loop (source : NativeCutProof scope) : Result hints check source :=
  Integrated.exact_stronglyNormalizing.transGen.fix (C := Result hints check) (fun before recurse =>
    let searched := Integrated.Partial.run check before
    match found : find hints searched.last with
    | none => ⟨searched, 0, found⟩
    | some receipt =>
      let rest := recurse receipt.target (descends_after_local hints searched receipt)
      let replayed := Result.prepend hints check (searched.trace.trans receipt.trace) rest
      { replayed with used := replayed.used + 1 }) source

/-- After each local search, discover any available receipt in the
    remaining proof before returning a pending answer. Each positive
    receipt restarts the search at a strictly smaller exact residual. -/
def run (source : NativeCutProof scope) : Result hints check source := loop hints check source

theorem Result.inferred_member {source : NativeCutProof scope} (result : Result hints check source) :
    result.search.last.inferredMember = source.inferredMember := result.search.reads

theorem Result.no_available {source : NativeCutProof scope} (result : Result hints check source)
    {next : NativeJudgement true scope result.search.last.member} :
    ¬ CompatibleStep (markedRoots (ready hints)) result.search.last.proof next := by
  intro present
  have found := find_complete hints present
  rw [result.exhausted] at found
  cases found

/-- Coverage concerns reachable residuals where local search is exhausted
    and a native step is still possible. A ready receipt anywhere in such
    a residual suffices. -/
def Covered (source : NativeCutProof scope) : Prop :=
  ∀ current, ReductionPath Integrated.Exact source current →
    (∀ next, ¬ CompatibleStep (Integrated.Partial.available check) current.proof next) →
    (∃ next, Integrated.Full current next) → ∃ candidate, CompatibleStep (markedRoots (ready hints)) current.proof candidate

theorem Result.terminal_of_covered {source : NativeCutProof scope} (result : Result hints check source)
    (covered : Covered hints check source) : ∀ next, ¬ Integrated.Full result.search.last next := by
  intro next step
  obtain ⟨_, found⟩ := covered _ result.search.trace result.search.exhausted ⟨next, step⟩
  exact result.no_available hints check found

open GeneratedFormation (Names Resolver)

/-- Read the initial accepted written source once. Later exact prefixes
    are obtained at the current typed residual. -/
noncomputable def runWritten (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) : Option ((proof : NativeCutProof scope) × Result hints check proof) :=
  match readInitial host recognizer resolve bases written with
  | none => (NativeTerms.compile host recognizer written).map fun proof => ⟨proof, run hints check proof⟩
  | some initial => some ⟨initial.source, Result.prepend hints check initial.trace (run hints check initial.reduct)⟩

theorem runWritten_reads (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten hints check host recognizer resolve bases written = some result ∧
      result.2.search.last.inferredMember = term.inferredMember := by
  obtain ⟨source, compiled, original⟩ := NativeTerms.compile_checked host recognizer checked selects
  unfold runWritten
  cases found : readInitial host recognizer resolve bases written with
  | none =>
    refine ⟨⟨source, run hints check source⟩, ?_, (run hints check source).inferred_member.trans original⟩
    simp only [compiled, Option.map_some]
  | some initial =>
    let result := Result.prepend hints check initial.trace (run hints check initial.reduct)
    have same := Option.some.inj (initial.compiles.symm.trans compiled)
    exact ⟨⟨initial.source, result⟩, rfl, result.inferred_member.trans ((congrArg NativeCutProof.inferredMember same).trans original)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptDiscovery
