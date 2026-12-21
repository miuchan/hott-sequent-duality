import CubicalNativeCoveringKanFiniteExecution
import CubicalNativeResidualSigmaKeys
import CubicalGeneratedFormationInventory

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanAutomaticExecution

open FormationCompiler (Derivation)
open GeneratedFormation (Names Located Payload Certificate Resolver)
open ResidualReceiptCatalogue (ScopedProof)
open ResidualSigmaKeys (Atom Atoms AtomReader Named)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)
open NativeCutProof.NatNormalization

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- Keep the first occurrence of each literal primitive payload.
The registry uses classical equality tests on a finite list of primitives. -/
private noncomputable def firstIndex {Entry : Type u} (entries : List Entry) (item : Entry) : Option Nat := by
  classical
  exact entries.idxOf? item

private noncomputable def lookup {Entry : Type u} (entries : List Entry) (index : Nat) : Option Entry := do
  let item ← entries[index]?
  if firstIndex entries item = some index then some item else none

private theorem lookup_iff {Entry : Type u} (entries : List Entry) (item : Entry) (index : Nat) :
    lookup entries index = some item ↔ firstIndex entries item = some index := by
  classical
  constructor
  · unfold lookup
    cases entries[index]? with
    | none => intro impossible; cases impossible
    | some chosen =>
      by_cases agrees : firstIndex entries chosen = some index
      · intro seen
        simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left agrees, Option.some.injEq] at seen
        exact seen ▸ agrees
      · simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_right agrees]
        intro impossible
        cases impossible
  · intro found
    have ⟨bound, exactAt, _⟩ := List.idxOf?_eq_some_iff.mp found
    have reads : entries[index]? = some item := List.getElem?_eq_some_iff.mpr ⟨bound, exactAt⟩
    unfold lookup
    rw [reads]
    simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left found]

private noncomputable def resolveList {Entry : Type u} (entries : List Entry) (item : Entry) :
    Option {index // lookup entries index = some item} :=
  (firstIndex entries item).attach.map fun located => ⟨located.val, (lookup_iff entries item _).mpr located.property⟩

private theorem resolveList_complete {Entry : Type u} (entries : List Entry) (item : Entry) (member : item ∈ entries) :
    (resolveList entries item).isSome = true := by
  classical
  simpa only [resolveList, Option.isSome_map, Option.isSome_attach, firstIndex] using
    (List.isSome_idxOf?.mpr member)

private noncomputable def formationNames {A : Small c} (form : Derivation c A) : Names where
  lookup := lookup (GeneratedFormation.Inventory.fields form)
  unique first next := Option.some.inj (((lookup_iff _ _ _).mp first).symm.trans ((lookup_iff _ _ _).mp next))

private noncomputable def formationReader {A : Small c} (form : Derivation c A) : Resolver (formationNames form) :=
  fun item => (resolveList (GeneratedFormation.Inventory.fields form) item).map fun named => ⟨named.val, named.property⟩

private theorem formationReader_complete {A : Small c} (form : Derivation c A) : (formationReader form).Complete := by
  intro item located
  obtain ⟨named⟩ := located
  have seen := (lookup_iff (GeneratedFormation.Inventory.fields form) item named.name).mp named.reads
  have member : item ∈ GeneratedFormation.Inventory.fields form := by
    classical
    apply List.isSome_idxOf?.mp
    change (firstIndex (GeneratedFormation.Inventory.fields form) item).isSome = true
    rw [seen]
    rfl
  rw [formationReader, Option.isSome_map]
  exact resolveList_complete _ _ member

private theorem formation_certificate {A : Small c} (form : Derivation c A) : Nonempty (Certificate (formationNames form) form) := by
  apply GeneratedFormation.Inventory.certificate_of_fields
  intro item present
  obtain ⟨named, reads⟩ := Option.isSome_iff_exists.mp (resolveList_complete _ _ present)
  exact ⟨⟨named.val, named.property⟩⟩

private def suppliedAtoms (proof : NativeCutProof scope) : List Atom := [.scope scope, .member proof.member]

private noncomputable def atoms (proof : NativeCutProof scope) : Atoms := ⟨lookup (suppliedAtoms proof)⟩

private noncomputable def atomReader (proof : NativeCutProof scope) : AtomReader (atoms proof) :=
  fun item => (resolveList (suppliedAtoms proof) item).map fun named => ⟨named.val, named.property⟩

private theorem atomReader_complete (proof : NativeCutProof scope) : ResidualSigmaKeys.Complete (atomReader proof) := by
  intro atom located
  obtain ⟨named⟩ := located
  have seen := (lookup_iff (suppliedAtoms proof) atom named.index).mp named.exact
  have member : atom ∈ suppliedAtoms proof := by
    classical
    apply List.isSome_idxOf?.mp
    change (firstIndex (suppliedAtoms proof) atom).isSome = true
    rw [seen]
    rfl
  rw [atomReader, Option.isSome_map]
  exact resolveList_complete _ _ member

private theorem atom_named (proof : NativeCutProof scope) (item : Atom) (member : item ∈ suppliedAtoms proof) :
    Nonempty (Named (atoms proof) item) := by
  obtain ⟨named, reads⟩ := Option.isSome_iff_exists.mp (resolveList_complete _ _ member)
  exact ⟨⟨named.val, named.property⟩⟩

noncomputable def suppliedView (proof : NativeCutProof scope) : ResidualReceiptCatalogue.View ResidualSigmaKeys.Key :=
  ResidualSigmaKeys.view (formationReader proof.proof.formation) (atomReader proof)

theorem suppliedView_available (proof : NativeCutProof scope)
    (supplied : proof.proof = .supplied proof.proof.formation proof.member) :
    ((suppliedView proof).key (ScopedProof.ofProof proof)).isSome = true := by
  let fields := formationReader proof.proof.formation
  let members := atomReader proof
  obtain ⟨code⟩ := formation_certificate proof.proof.formation
  obtain ⟨member⟩ := atom_named proof (.member proof.member) (by simp [suppliedAtoms])
  obtain ⟨named, scopeRead⟩ := Option.isSome_iff_exists.mp (atomReader_complete proof _ (atom_named proof (.scope scope) (by simp [suppliedAtoms])))
  have precise : ResidualSigmaKeys.Coded (formationNames proof.proof.formation) (atoms proof) proof.proof :=
    supplied.symm ▸ ResidualSigmaKeys.Coded.supplied code member
  exact ResidualSigmaKeys.view_available fields members proof scopeRead
    (ResidualSigmaKeys.read_complete fields members (formationReader_complete _) (atomReader_complete _) precise)

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer} {written : Written scope decls goal}

theorem candidate_supplied (candidate : CoveringKan.Candidate host recognizer written) :
    candidate.target.proof = .supplied candidate.target.proof.formation candidate.target.member := by
  cases candidate
  rfl

theorem target_key (candidate : CoveringKan.Candidate host recognizer written) :
    ((suppliedView candidate.target).key (ScopedProof.ofProof candidate.target)).isSome = true :=
  suppliedView_available candidate.target (candidate_supplied candidate)

theorem target_recognized (candidate : CoveringKan.Candidate host recognizer written)
    (admitted : n = 0 ∨ NativeCutProof.SuppliedTerminal.variableForm candidate.target.proof.formation = false) :
    (NativeCutProof.SuppliedTerminal.read candidate.target).isSome = true := by
  let chosen := candidate.target
  have literal : chosen = pack (.supplied chosen.proof.formation chosen.member) :=
    congrArg (NativeCutProof.mk chosen.type chosen.member) (candidate_supplied candidate)
  apply Eq.mp (congrArg (fun proof => (NativeCutProof.SuppliedTerminal.read proof).isSome = true) literal.symm)
  rcases admitted with empty | different
  · exact NativeCutProof.SuppliedTerminal.read_without_variables empty chosen.proof.formation chosen.member
  · exact NativeCutProof.SuppliedTerminal.read_of_shape chosen.proof.formation chosen.member different

private def noHints : ResidualReceiptDiscovery.Hints := fun _ => none
private def noChecks : Integrated.Partial.Query := fun _ => none

/-- The finite run uses the registry built from its actual covering
assembly. It takes no caller-supplied equality keys or residual tests. -/
structure Result (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) where
  candidate : CoveringKan.Candidate host recognizer written
  tail : FiniteResidualExecution.Collection (suppliedView candidate.target) noHints noChecks candidate.target

theorem Result.compiles (result : Result host recognizer written) :
    NativeTerms.compile host recognizer written = some result.candidate.initial := result.candidate.compiles

theorem Result.terminal (result : Result host recognizer written) :
    ∀ next, ¬ Integrated.Full result.tail.normal.last next := result.tail.normal.terminal

theorem Result.reads (result : Result host recognizer written) :
    result.tail.normal.last.inferredMember = result.candidate.initial.inferredMember :=
  result.tail.normal.reads.trans result.candidate.reduction.reads.symm

theorem Result.originalConversion (result : Result host recognizer written) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      result.candidate.initial result.tail.normal.last :=
  (CoveringKanFiniteExecution.Result.mk (view := suppliedView result.candidate.target) (hints := noHints) (checks := noChecks)
    result.candidate result.tail).originalConversion

noncomputable def run (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (written : Written scope decls goal) : Option (Result host recognizer written) :=
  (CoveringKan.readWritten host recognizer bases written).bind fun candidate =>
    (FiniteResidualExecution.collect (suppliedView candidate.target) noHints noChecks candidate.target).map fun tail =>
      ⟨candidate, tail⟩

/-- When the supplied recognizer accepts the actual chosen assembly,
the source entry collects exactly that proof as its single residual.
The legacy conversion relates the original compiled proof to the
literal terminal of the narrower integrated residual relation. -/
theorem run_of_checked {bases : CoveringKan.Bases} {candidate : CoveringKan.Candidate host recognizer written}
    (checked : CoveringKan.readWritten host recognizer bases written = some candidate)
    (admitted : n = 0 ∨ NativeCutProof.SuppliedTerminal.variableForm candidate.target.proof.formation = false) :
    ∃ result, run host recognizer bases written = some result ∧ result.candidate = candidate ∧
      result.tail.states.map FiniteResidualExecution.State.proof = [candidate.target] ∧
      result.tail.normal.last = candidate.target ∧
      (∀ next, ¬ Integrated.Full result.tail.normal.last next) ∧
      NativeTerms.compile host recognizer written = some candidate.initial ∧
      result.tail.normal.last.inferredMember = candidate.initial.inferredMember ∧
      NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization candidate.initial result.tail.normal.last := by
  obtain ⟨tail, found, states, literal⟩ := FiniteResidualExecution.collect_of_supplied_terminal (suppliedView candidate.target)
    noHints noChecks candidate.target (target_key candidate) (target_recognized candidate admitted)
  let result : Result host recognizer written := ⟨candidate, tail⟩
  refine ⟨result, ?_, rfl, states, literal, result.terminal, result.compiles, result.reads, result.originalConversion⟩
  unfold run
  rw [checked, Option.bind_some, found]
  rfl

theorem run_iff_without_variables (bases : CoveringKan.Bases) (empty : n = 0) :
    (run host recognizer bases written).isSome = true ↔ (CoveringKan.readWritten host recognizer bases written).isSome = true := by
  constructor
  · intro executed
    unfold run at executed
    cases read : CoveringKan.readWritten host recognizer bases written with
    | none => rw [read, Option.bind_none] at executed; contradiction
    | some candidate => rfl
  · intro accepted
    obtain ⟨candidate, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨result, exactRun, _⟩ := run_of_checked found (Or.inl empty)
    exact Option.isSome_iff_exists.mpr ⟨result, exactRun⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanAutomaticExecution
