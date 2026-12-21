import CubicalNativeResidualReceiptDiscovery

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptCatalogue

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeCutProof.NatNormalization
open WrittenNat (Recognizer)
open GeneratedFormation (Names Resolver)
open NativeTerms (GuardBases)
open NativeJudgement (CompatibleStep)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Located markedRoots)
open CertifiedResidualReplay (PrefixReceipt)
open ResidualReceiptDiscovery (Hints)

universe u

/-- A registered proof retains its actual telescope and native proof. -/
structure ScopedProof where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  proof : NativeCutProof scope

namespace ScopedProof

def ofProof {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} (proof : NativeCutProof scope) : ScopedProof :=
  ⟨c, n, scope, proof⟩

abbrev Reply (site : ScopedProof) := PrefixReceipt site.proof.proof

end ScopedProof

/-- Retain a positive prefix from a genuine accepted written source. -/
structure Entry (host : Host) (recognizer : Recognizer) where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  decls : VariableDeclarations scope
  mode : Judgement
  goal : Goal context mode
  source : Written scope decls goal
  prepared : NativeTerms.CompiledPrefix host recognizer source
  positive : prepared.source ≠ prepared.reduct

namespace Entry

variable {host : Host} {recognizer : Recognizer} (entry : Entry host recognizer)

abbrev anchor := ScopedProof.ofProof entry.prepared.source

def receipt : entry.anchor.Reply := PrefixReceipt.ofWritten entry.prepared rfl entry.positive

theorem checked_source_compile : NativeTerms.compile host recognizer entry.source = some entry.anchor.proof :=
  entry.prepared.compiles

end Entry

/-- A partial proof code reflects equality only at the registered exact
    presentations where it returns a key. -/
structure View (Key : Type u) where
  key : ScopedProof → Option Key
  reflects : ∀ {first next : ScopedProof} {code : Key}, key first = some code → key next = some code → first = next

variable {Key : Type u} (view : View Key) {host : Host} {recognizer : Recognizer}

structure Binding where
  entry : Entry host recognizer
  key : Key
  named : view.key entry.anchor = some key

section Lookup

variable [DecidableEq Key] (table : List (Binding (host := host) (recognizer := recognizer) view))

structure Found (site : ScopedProof) where
  binding : Binding (host := host) (recognizer := recognizer) view
  listed : binding ∈ table
  anchor : binding.entry.anchor = site

def Found.receipt {site : ScopedProof} (found : Found view table site) : site.Reply :=
  found.anchor ▸ found.binding.entry.receipt

private def candidate (site : ScopedProof) (key : Key) (seen : view.key site = some key)
    (chosen : {binding // binding ∈ table}) : Option (Found view table site) :=
  if same : chosen.val.key = key then
    some ⟨chosen.val, chosen.property, view.reflects (same ▸ chosen.val.named) seen⟩
  else none

/-- Successful lookup certifies equality of the actual scoped native
    proofs, then transports the original source receipt. -/
def find (site : ScopedProof) : Option (Found view table site) :=
  match seen : view.key site with
  | none => none
  | some key => table.attach.findSome? (candidate view table site key seen)

theorem find_of_named (site : ScopedProof) (binding : Binding (host := host) (recognizer := recognizer) view)
    (listed : binding ∈ table) (seen : view.key site = some binding.key) : (find view table site).isSome = true := by
  unfold find
  split
  · rename_i denied
    rw [seen] at denied
    cases denied
  · rename_i key read
    have same : binding.key = key := Option.some.inj (seen.symm.trans read)
    exact List.findSome?_isSome_iff.mpr ⟨⟨binding, listed⟩, List.mem_attach _ _, by simp [candidate, same]⟩

end Lookup

section Execution

variable [DecidableEq Key] (table : List (Binding (host := host) (recognizer := recognizer) view))

def hints : Hints := fun proof => (find view table (ScopedProof.ofProof (pack proof))).map (Found.receipt view table)

theorem hints_of_named {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true scope a) (binding : Binding (host := host) (recognizer := recognizer) view)
    (listed : binding ∈ table) (named : view.key (ScopedProof.ofProof (pack proof)) = some binding.key) :
    ResidualReceiptDiscovery.ready (hints view table) proof := by
  change ((find view table (ScopedProof.ofProof (pack proof))).map (Found.receipt view table)).isSome = true
  rw [Option.isSome_map]
  exact find_of_named view table _ binding listed named

/-- A registered right-hand receipt can be located in the real Σ proof
    independently of the presence of a receipt for the left premise. -/
theorem pair_right_available {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
    (tail : Derivation A.family.total B) (left : NativeJudgement true scope a) (right : NativeJudgement true scope b)
    (binding : Binding (host := host) (recognizer := recognizer) view) (listed : binding ∈ table)
    (named : view.key (ScopedProof.ofProof (pack right)) = some binding.key) :
    (ResidualReceiptDiscovery.find (hints view table) (pack (.pair tail left right))).isSome = true := by
  have ready := hints_of_named view table right binding listed named
  exact ResidualReceiptDiscovery.find_complete (hints view table)
    (.pairRight tail left (.root ⟨ready, rfl⟩))

/-- Use the checked catalogue at each actual residual of the written
    input while retaining the initial source and the entire exact trace. -/
noncomputable def runWritten (check : Integrated.Partial.Query) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option ((proof : NativeCutProof scope) × ResidualReceiptDiscovery.Result (hints view table) check proof) :=
  ResidualReceiptDiscovery.runWritten (hints view table) check host recognizer resolve bases written

theorem runWritten_reads (check : Integrated.Partial.Query) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten view table check resolve bases written = some result ∧
      result.2.search.last.inferredMember = term.inferredMember :=
  ResidualReceiptDiscovery.runWritten_reads (hints view table) check host recognizer resolve bases checked selects

/-- A catalogue coverage proof can exhibit a named premise in the current
    frame. It concerns only reachable residuals at which local search has
    no available move and a full native step still exists. -/
theorem terminal_of_catalogued {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    (check : Integrated.Partial.Query) {source : NativeCutProof scope}
    (result : ResidualReceiptDiscovery.Result (hints view table) check source)
    (covered : ∀ current, SimpleFunctions.ReductionPath Integrated.Exact source current →
      (∀ next, ¬ CompatibleStep (Integrated.Partial.available check) current.proof next) →
      (∃ next, Integrated.Full current next) →
      ∃ position : Located (fun _ => True) current.proof,
        ∃ binding ∈ table, view.key (ScopedProof.ofProof (pack position.proof)) = some binding.key) :
    ∀ next, ¬ Integrated.Full result.search.last next := by
  apply ResidualReceiptDiscovery.Result.terminal_of_covered (hints view table) check result
  intro current reachable exhausted possible
  obtain ⟨position, binding, listed, named⟩ := covered current reachable exhausted possible
  exact ⟨position.frame.rebuild position.proof, position.applyRoot ⟨hints_of_named view table position.proof binding listed named, rfl⟩⟩

end Execution
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptCatalogue
