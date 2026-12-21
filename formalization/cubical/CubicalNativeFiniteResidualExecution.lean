import CubicalNativeRegisteredPrincipalExecution
import CubicalNativeSuppliedTerminal

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteResidualExecution

open NativeCutProof.NatNormalization
open ResidualReceiptCatalogue (View ScopedProof)
open ResidualReceiptDiscovery (Hints find)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeTerms (GuardBases)
open RegisteredPrincipalExecution (Prelude)
open SimpleFunctions (ReductionPath)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {Key : Type u}
  (view : View Key)

/-- A state of the proposed finite run retains the actual native proof
    and a code for its entire scoped presentation. -/
structure State (scope : Telescope c n) where
  proof : NativeCutProof scope
  code : Key
  named : view.key (ScopedProof.ofProof proof) = some code

variable (table : List (State view scope))

def InTable (proof : NativeCutProof scope) : Prop :=
  ∃ row ∈ table, row.proof = proof

section Validation

variable [DecidableEq Key] (hints : Hints) (checks : Integrated.Partial.Query)

def contains (proof : NativeCutProof scope) : Bool :=
  match view.key (ScopedProof.ofProof proof) with
  | none => false
  | some code => table.any fun row => decide (row.code = code)

theorem contains_exact (proof : NativeCutProof scope) : contains view table proof = true ↔ InTable view table proof := by
  unfold contains
  cases named : view.key (ScopedProof.ofProof proof) with
  | none =>
    constructor
    · intro denied
      cases denied
    · rintro ⟨row, _, same⟩
      have original := same ▸ row.named
      rw [named] at original
      cases original
  | some code =>
    rw [List.any_eq_true]
    constructor
    · rintro ⟨row, listed, same⟩
      have keyEq : row.code = code := of_decide_eq_true same
      have proofEq := view.reflects (keyEq ▸ row.named) named
      exact ⟨row, listed, by cases proofEq; rfl⟩
    · rintro ⟨row, listed, same⟩
      have original := same ▸ row.named
      exact ⟨row, listed, decide_eq_true (Option.some.inj (original.symm.trans named))⟩

def readTerminal {source : NativeCutProof scope} (search : Integrated.Partial.Run checks source) :
    Option (PLift (∀ next, ¬ Integrated.Full search.last next)) :=
  match search.stop with
  | .terminal certificate => some ⟨certificate⟩
  | .pending _ => NativeCutProof.SuppliedTerminal.read search.last

private abbrev stopped {source : NativeCutProof scope} (search : Integrated.Partial.Run checks source) : Bool :=
  (readTerminal checks search).isSome

private theorem stopped_proof {source : NativeCutProof scope} (search : Integrated.Partial.Run checks source)
    (accepted : stopped checks search = true) : ∀ next, ¬ Integrated.Full search.last next :=
  ((readTerminal checks search).get accepted).down

/-- Inspect one actual state using the same local search and receipt scan
    as execution. A positive continuation needs its rebuilt destination
    in the table. A stop needs an actual native terminal certificate. -/
def validateState (proof : NativeCutProof scope) : Bool :=
  let searched := Integrated.Partial.run checks proof
  match find hints searched.last with
  | none => stopped checks searched
  | some receipt => contains view table receipt.target

def validate : Bool := table.all fun row => validateState view table hints checks row.proof

theorem validated (checked : validate view table hints checks = true) {proof : NativeCutProof scope}
    (listed : InTable view table proof) : validateState view table hints checks proof = true := by
  obtain ⟨row, present, rfl⟩ := listed
  exact List.all_eq_true.mp checked row present

private abbrev Earlier (scope : Telescope c n) :=
  Relation.TransGen (fun (later before : NativeCutProof scope) => Integrated.Exact before later)

private theorem earlier_or_same {before later : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact before later) : later = before ∨ Earlier scope later before := by
  induction trace with
  | refl => exact .inl rfl
  | more edge _ rest =>
    rcases rest with rfl | more
    · exact .inr (.single edge)
    · exact .inr (.tail more edge)

private theorem found_earlier {before : NativeCutProof scope} (searched : Integrated.Partial.Run checks before)
    (found : ResidualReceiptDiscovery.Found hints searched.last) : Earlier scope found.target before := by
  have different : found.target ≠ searched.last := by
    intro same
    have packed : pack found.rebuild.reduct = pack searched.last.proof := same
    exact found.rebuild.progress (eq_of_heq (NativeCutProof.mk.inj packed).2.2).symm
  have advances := (earlier_or_same found.trace).resolve_left different
  rcases earlier_or_same searched.trace with same | earlier
  · exact (congrArg (fun original => Earlier scope found.target original) same).mp advances
  · exact advances.trans earlier

/-- The finite validation test certifies all destinations taken by the
    real deterministic search. A listed input thus reaches a genuinely
    terminal native proof with its whole inference preserved. -/
def runListed (checked : validate view table hints checks = true) (proof : NativeCutProof scope)
    (listed : InTable view table proof) : Integrated.Result proof :=
  Integrated.exact_stronglyNormalizing.transGen.fix
    (C := fun before => InTable view table before → Integrated.Result before)
    (fun before recurse present =>
      let searched := Integrated.Partial.run checks before
      have valid := validated view table hints checks checked present
      match found : find hints searched.last with
      | none =>
        have done : stopped checks searched = true := by
          change (match find hints searched.last with
            | none => stopped checks searched
            | some receipt => contains view table receipt.target) = true at valid
          rw [found] at valid
          exact valid
        ⟨searched.last, searched.trace, stopped_proof checks searched done, searched.reads⟩
      | some hit =>
        have inTable : InTable view table hit.target := by
          apply (contains_exact view table hit.target).mp
          change (match find hints searched.last with
            | none => stopped checks searched
            | some receipt => contains view table receipt.target) = true at valid
          rw [found] at valid
          exact valid
        (recurse hit.target (found_earlier hints checks searched hit) inTable).prepend (searched.trace.trans hit.trace))
    proof listed

open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeTerms (GuardBases)

structure Completed (host : Host) (recognizer : Recognizer) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) where
  initial : RegisteredPrincipalExecution.Prelude host recognizer written
  tail : Integrated.Result initial.target

namespace Completed

variable {host : Host} {recognizer : Recognizer} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal} (result : Completed host recognizer written)

theorem trace : ReductionPath ContextualNatReplay.Exact result.initial.source result.tail.last :=
  result.initial.trace.trans (result.tail.trace.lift id (fun step => .single (ContextualNatReplay.includes step)))

theorem reads : result.tail.last.inferredMember = result.initial.source.inferredMember :=
  (ContextualNatReplay.trace_reads result.trace).symm

end Completed

noncomputable def readInitial (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (RegisteredPrincipalExecution.Prelude host recognizer written) :=
  (RegisteredPrincipalExecution.read host recognizer resolve bases generators written).orElse fun _ =>
    (NativeTerms.compile host recognizer written).attach.map fun source => ⟨source.val, source.val, source.property, .refl _⟩

/-- The verified finite entry validates the table and tests the actual
    compiled input. A returned result includes an exact terminal proof. -/
noncomputable def runWritten (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) : Option (Completed host recognizer written) :=
  if checked : validate view table hints checks = true then
    (readInitial host recognizer resolve bases generators written).bind fun initial =>
      if named : contains view table initial.target = true then
        some ⟨initial, runListed view table hints checks checked initial.target ((contains_exact view table _).mp named)⟩
      else none
  else none

theorem runWritten_of_validated (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {initial : RegisteredPrincipalExecution.Prelude host recognizer written}
    (found : readInitial host recognizer resolve bases generators written = some initial)
    (checked : validate view table hints checks = true) (listed : InTable view table initial.target) :
    ∃ result, runWritten view table hints checks host recognizer resolve bases generators written = some result ∧
      result.initial = initial := by
  unfold runWritten
  rw [dite_eq_left checked, found, Option.bind_some, dite_eq_left ((contains_exact view table _).mpr listed)]
  exact ⟨_, rfl, rfl⟩

private theorem state_none (proof : NativeCutProof scope)
    (found : find hints (Integrated.Partial.run checks proof).last = none) :
    validateState view table hints checks proof = stopped checks (Integrated.Partial.run checks proof) := by
  unfold validateState
  dsimp only
  rw [found]

private theorem state_some (proof : NativeCutProof scope)
    {hit : ResidualReceiptDiscovery.Found hints (Integrated.Partial.run checks proof).last}
    (found : find hints (Integrated.Partial.run checks proof).last = some hit) :
    validateState view table hints checks proof = contains view table hit.target := by
  unfold validateState
  dsimp only
  rw [found]

private theorem validateState_mono {larger : List (State view scope)} (includeRow : table.Subset larger)
    (proof : NativeCutProof scope) (state : validateState view table hints checks proof = true) :
    validateState view larger hints checks proof = true := by
  cases found : find hints (Integrated.Partial.run checks proof).last with
  | none =>
    rw [state_none view table hints checks proof found] at state
    rw [state_none view larger hints checks proof found]
    exact state
  | some hit =>
    rw [state_some view table hints checks proof found] at state
    rw [state_some view larger hints checks proof found]
    obtain ⟨row, listed, same⟩ := (contains_exact view table hit.target).mp state
    exact (contains_exact view larger hit.target).mpr ⟨row, includeRow listed, same⟩

/-- A successful collection records the states actually visited, with
    the finite validation proof and terminal execution they certify. -/
structure Collection (source : NativeCutProof scope) where
  states : List (State view scope)
  verified : validate view states hints checks = true
  includes : InTable view states source
  normal : Integrated.Result source

/-- Build the certificate while executing the actual positive receipts.
    Each reached state needs an exact proof key, and the final local run
    needs a terminal certificate. The listed edges are the observed
    continuations, not guessed equality tests on native proofs. -/
def collect (source : NativeCutProof scope) : Option (Collection view hints checks source) :=
  Integrated.exact_stronglyNormalizing.transGen.fix (C := fun before => Option (Collection view hints checks before))
    (fun before recurse =>
      match named : view.key (ScopedProof.ofProof before) with
      | none => none
      | some code =>
        let row : State view scope := ⟨before, code, named⟩
        let searched := Integrated.Partial.run checks before
        match found : find hints searched.last with
        | none =>
          match stoppedAt : readTerminal checks searched with
          | none => none
          | some terminal =>
            have valid : validate view [row] hints checks = true := by
              apply List.all_eq_true.mpr
              intro item listed
              have same := List.mem_singleton.mp listed
              subst item
              change validateState view [row] hints checks before = true
              rw [state_none view [row] hints checks before found]
              change (readTerminal checks searched).isSome = true
              rw [stoppedAt]
              rfl
            some ⟨[row], valid, ⟨row, List.mem_cons_self, rfl⟩,
              ⟨searched.last, searched.trace, terminal.down, searched.reads⟩⟩
        | some hit =>
          (recurse hit.target (found_earlier hints checks searched hit)).map fun suffix =>
            let states := row :: suffix.states
            have valid : validate view states hints checks = true := by
              apply List.all_eq_true.mpr
              intro item listed
              rcases List.mem_cons.mp listed with same | prior
              · subst item
                change validateState view states hints checks before = true
                rw [state_some view states hints checks before found]
                obtain ⟨witness, present, same⟩ := suffix.includes
                exact (contains_exact view states hit.target).mpr ⟨witness, List.mem_cons_of_mem _ present, same⟩
              · exact validateState_mono view suffix.states hints checks
                  (fun _ present => List.mem_cons_of_mem row present) item.proof
                  (List.all_eq_true.mp suffix.verified item prior)
            ⟨states, valid, ⟨row, List.mem_cons_self, rfl⟩,
              suffix.normal.prepend (searched.trace.trans hit.trace)⟩) source

private theorem terminal_trace_eq {first last : NativeCutProof scope}
    (terminal : ∀ next, ¬ Integrated.Full first next) (trace : ReductionPath Integrated.Exact first last) :
    last = first := by
  cases trace with
  | refl => rfl
  | more move _ => exact (terminal _ (Integrated.exact_in_full move)).elim

theorem find_none_of_terminal (proof : NativeCutProof scope) (terminal : ∀ next, ¬ Integrated.Full proof next) :
    find hints proof = none := by
  cases located : find hints proof with
  | none => rfl
  | some hit =>
    have same := terminal_trace_eq terminal hit.trace
    have packed : pack hit.rebuild.reduct = pack proof.proof := same
    exact (hit.rebuild.progress (eq_of_heq (NativeCutProof.mk.inj packed).2.2).symm).elim

/-- If the initial local run already gives a certified stop, collection
    retains exactly one row and returns that local result. -/
theorem collect_singleton (source : NativeCutProof scope)
    (named : (view.key (ScopedProof.ofProof source)).isSome = true)
    (stoppedAt : (readTerminal checks (Integrated.Partial.run checks source)).isSome = true) :
    ∃ collection, collect view hints checks source = some collection ∧
      collection.states.map State.proof = [source] ∧ collection.normal.last = (Integrated.Partial.run checks source).last := by
  let localRun := Integrated.Partial.run checks source
  have terminal := ((readTerminal checks localRun).get stoppedAt).down
  have missing := find_none_of_terminal hints localRun.last terminal
  unfold collect
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · rename_i absent
    rw [absent] at named
    contradiction
  · split
    · split
      · rename_i unexpected
        rw [unexpected] at stoppedAt
        contradiction
      · exact ⟨_, rfl, rfl, rfl⟩
    · rename_i receipt found
      change find hints localRun.last = some receipt at found
      rw [missing] at found
      contradiction

/-- A recognized supplied terminal with a reflected key is collected
    immediately, independently of the local query and receipt catalog. -/
theorem collect_of_supplied_terminal (source : NativeCutProof scope)
    (named : (view.key (ScopedProof.ofProof source)).isSome = true)
    (recognized : (NativeCutProof.SuppliedTerminal.read source).isSome = true) :
    ∃ collection, collect view hints checks source = some collection ∧
      collection.states.map State.proof = [source] ∧ collection.normal.last = source := by
  let localRun := Integrated.Partial.run checks source
  have terminal := ((NativeCutProof.SuppliedTerminal.read source).get recognized).down
  have stationary := terminal_trace_eq terminal localRun.trace
  have stoppedAt : (readTerminal checks localRun).isSome = true := by
    unfold readTerminal
    split
    · rfl
    · rw [stationary]
      exact recognized
  obtain ⟨collection, result, rows, same⟩ := collect_singleton view hints checks source named stoppedAt
  exact ⟨collection, result, rows, same.trans stationary⟩

/-- A validated finite table is sufficient for the collector to recover
    its own certificate from any listed proof. -/
theorem collect_of_validated (checked : validate view table hints checks = true)
    (source : NativeCutProof scope) (listed : InTable view table source) :
    (collect view hints checks source).isSome = true := by
  induction source using Integrated.exact_stronglyNormalizing.transGen.induction with
  | h before recurse =>
    obtain ⟨row, present, same⟩ := listed
    have named : view.key (ScopedProof.ofProof before) = some row.code := same ▸ row.named
    have valid := List.all_eq_true.mp checked row present
    rw [same] at valid
    unfold collect
    rw [WellFounded.fix_eq]
    dsimp only
    split
    · rename_i absent
      rw [named] at absent
      contradiction
    · split
      · rename_i missing
        rw [state_none view table hints checks before missing] at valid
        unfold stopped at valid
        split
        · rename_i terminalMissing
          rw [terminalMissing] at valid
          contradiction
        · rfl
      · rename_i hit found
        rw [state_some view table hints checks before found] at valid
        have included := (contains_exact view table hit.target).mp valid
        have collected := recurse hit.target (found_earlier hints checks _ hit) included
        change ((collect view hints checks hit.target).map _).isSome = true
        simpa only [Option.isSome_map] using collected

theorem collect_iff_exists_validated (source : NativeCutProof scope) :
    (collect view hints checks source).isSome = true ↔
      ∃ selected : List (State view scope), validate view selected hints checks = true ∧ InTable view selected source := by
  constructor
  · intro accepted
    exact ⟨_, ((collect view hints checks source).get accepted).verified,
      ((collect view hints checks source).get accepted).includes⟩
  · rintro ⟨selected, checked, included⟩
    exact collect_of_validated view selected hints checks checked source included

/-- Collect a finite certificate directly from the checked written input
    and its registered principal prefix. -/
noncomputable def collectWritten (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option ((initial : RegisteredPrincipalExecution.Prelude host recognizer written) × Collection view hints checks initial.target) :=
  (readInitial host recognizer resolve bases generators written).bind fun initial =>
    (collect view hints checks initial.target).map fun result => ⟨initial, result⟩

theorem collectWritten_iff (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (collectWritten view hints checks host recognizer resolve bases generators written).isSome = true ↔
      ∃ initial : Prelude host recognizer written,
        readInitial host recognizer resolve bases generators written = some initial ∧
        ∃ selected : List (State view scope),
          validate view selected hints checks = true ∧ InTable view selected initial.target := by
  unfold collectWritten
  cases initialized : readInitial host recognizer resolve bases generators written with
  | none => simp
  | some initial =>
    simp only [Option.bind_some, Option.isSome_map, Option.some.injEq, exists_eq_left']
    exact collect_iff_exists_validated view hints checks initial.target

end Validation
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteResidualExecution
