import Lean
import CubicalNativeFiniteResidualExecution
import CubicalNativeResidualSigmaKeys

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteSigmaExecutionExample

open PresheafNat (terminal)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Payload Located)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Located locateMarked)
open ResidualReceiptCatalogue (ScopedProof)
open ResidualSigmaKeys (Atom Atoms Named Coded Key)
open CertifiedResidualReplay (PrefixReceipt)
open SimpleFunctions (ReductionPath)

noncomputable section

/-- Decode a name only when it is the first occurrence of that exact payload.
    This fixture confines the classical equality tests to a finite registry. -/
private def lookup {A : Type u} [DecidableEq A] (entries : List A) (index : Nat) : Option A := do
  let item ← entries[index]?
  if entries.idxOf? item = some index then some item else none

private theorem lookup_unique {A : Type u} [DecidableEq A] (entries : List A)
    {first next : Nat} {item : A} (left : lookup entries first = some item)
    (right : lookup entries next = some item) : first = next := by
  have reads {index : Nat} (selected : lookup entries index = some item) : entries.idxOf? item = some index := by
    obtain ⟨value, _, exactValue⟩ := Option.bind_eq_some_iff.mp selected
    split at exactValue
    · rename_i indexEq
      have same := Option.some.inj exactValue
      cases same
      exact indexEq
    · contradiction
  exact Option.some.inj ((reads left).symm.trans (reads right))

private def locate {A : Type u} [DecidableEq A] (entries : List A) (item : A) :
    Option {index : Nat // lookup entries index = some item} :=
  match known : entries.idxOf? item with
  | none => none
  | some index =>
    some ⟨index, by
      obtain ⟨bound, same, _⟩ := List.idxOf?_eq_some_iff.mp known
      simp only [lookup, List.getElem?_eq_getElem bound, same, Option.bind_eq_bind, Option.bind_some, known, ↓reduceIte]⟩

private theorem locate_available {A : Type u} [DecidableEq A] (entries : List A) {item : A}
    (present : item ∈ entries) : (locate entries item).isSome = true := by
  unfold locate
  split
  · rename_i missed
    exact ((List.idxOf?_eq_none_iff.mp missed) present).elim
  · rfl

private theorem lookup_present {A : Type u} [DecidableEq A] (entries : List A) {item : A} {index : Nat}
    (known : lookup entries index = some item) : item ∈ entries := by
  obtain ⟨value, listed, agreed⟩ := Option.bind_eq_some_iff.mp known
  split at agreed
  · exact Option.some.inj agreed ▸ List.mem_of_getElem? listed
  · contradiction

abbrev scope : Telescope terminal 0 := .empty terminal
abbrev domain := natural terminal
abbrev family := natural domain.family.total
abbrev tail : Derivation domain.family.total family := .given family
abbrev zeroValue : Section domain := zero

private def other : Section (family.reindex zeroValue.member) :=
  ⟨⟨fun site => ⟨site, (1 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def left : NativeJudgement false scope zeroValue := .supplied (.given domain) zeroValue
def right : NativeJudgement false scope other := .supplied (.given _) other

/-- The initial proof performs the actual first projection of a dependent pair. -/
def initial : NativeCutProof scope := NativeCutProof.firstRedex tail left right

/-- The final supplied Nat is the primitive formation terminal. -/
def terminalProof : NativeCutProof scope := pack left.allowCuts

theorem actual_projection : ResidualSigmaKeys.Root initial terminalProof := .first tail left right

local instance : DecidableEq Payload := fun first next => Classical.propDecidable (first = next)
local instance : DecidableEq Atom := fun first next => Classical.propDecidable (first = next)

private def formations : List Payload := [.given domain, .given family, .given (family.reindex zeroValue.member)]

def names : Names := ⟨lookup formations, lookup_unique formations⟩

def forms : Resolver names := fun item =>
  (locate formations item).map fun found => ⟨found.val, found.property⟩

theorem forms_complete : forms.Complete := by
  intro payload found
  obtain ⟨found⟩ := found
  exact Option.isSome_map.trans (locate_available formations (lookup_present formations found.reads))

private def registered : List Atom := [.scope scope, .family family, .member zeroValue, .member other]

def atoms : Atoms := ⟨lookup registered⟩

def readAtom : ResidualSigmaKeys.AtomReader atoms := fun item =>
  (locate registered item).map fun found => ⟨found.val, found.property⟩

private theorem namedFormation {item : Payload} (present : item ∈ formations) :
    Nonempty (Located names item) := by
  have presentIn := locate_available formations present
  obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp presentIn
  exact ⟨⟨found.val, found.property⟩⟩

private theorem namedAtom {item : Atom} (present : item ∈ registered) : Nonempty (Named atoms item) := by
  have presentIn := locate_available registered present
  obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp presentIn
  exact ⟨⟨found.val, found.property⟩⟩

theorem readAtom_complete : ResidualSigmaKeys.Complete readAtom := by
  intro item found
  obtain ⟨found⟩ := found
  exact Option.isSome_map.trans (locate_available registered (lookup_present registered found.exact))

def view := ResidualSigmaKeys.view forms readAtom

theorem initial_named : (view.key (ScopedProof.ofProof initial)).isSome = true := by
  obtain ⟨context⟩ := namedAtom (item := .scope scope) (by simp [registered])
  obtain ⟨outer⟩ := namedAtom (item := .family family) (by simp [registered])
  obtain ⟨first⟩ := namedAtom (item := .member zeroValue) (by simp [registered])
  obtain ⟨second⟩ := namedAtom (item := .member other) (by simp [registered])
  obtain ⟨headForm⟩ := namedFormation (item := .given domain) (by simp [formations])
  obtain ⟨tailForm⟩ := namedFormation (item := .given family) (by simp [formations])
  obtain ⟨otherForm⟩ := namedFormation (item := .given (family.reindex zeroValue.member)) (by simp [formations])
  have coded : Coded names atoms initial.proof :=
    .first (.given headForm) outer (.pair (.given tailForm) (.supplied (.given headForm) first)
      (.supplied (.given otherForm) second))
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (readAtom_complete _ ⟨context⟩)
  have registeredProof := ResidualSigmaKeys.read_complete forms readAtom forms_complete readAtom_complete coded
  exact ResidualSigmaKeys.view_available forms readAtom initial found registeredProof

theorem terminal_named : (view.key (ScopedProof.ofProof terminalProof)).isSome = true :=
  ResidualSigmaKeys.trace_named forms readAtom
    (.single (ResidualSigmaKeys.sigmaRoots.compatible actual_projection actual_projection.ordinary.preserves_inferredMember))
    initial_named

theorem terminal_exact : ∀ next, ¬ Integrated.Full terminalProof next :=
  NativeCutProof.SuppliedTerminal.terminal zeroValue

theorem initial_exact : Integrated.Exact initial terminalProof :=
  ResidualSigmaKeys.includes (ResidualSigmaKeys.sigmaRoots.compatible actual_projection
    actual_projection.ordinary.preserves_inferredMember)

theorem initial_ne : initial ≠ terminalProof := by
  intro same
  have trees := congrArg (fun proof : NativeCutProof scope => proof.proof.tree) same
  change NativeJudgement.RuleTree.node .first _ = NativeJudgement.RuleTree.node .leaf [] at trees
  cases trees

private theorem terminal_in_fibre : ∃ proof : NativeJudgement true scope initial.member,
    pack proof = terminalProof := by
  have actual := initial_exact
  generalize terminalProof = target at actual ⊢
  obtain ⟨type, member, proof⟩ := target
  have same := InferredMember.mk.inj (Integrated.exact_reads actual)
  have typeEq : initial.type = type := same.1
  subst type
  have memberEq : initial.member = member := eq_of_heq same.2.1
  subst member
  exact ⟨proof, rfl⟩

def initialReceipt : PrefixReceipt initial.proof :=
  ⟨Classical.choose terminal_in_fibre, by
    apply NativeCutProof.Compatible.path_atProof_iff.mp
    change ReductionPath (NativeCutProof.Compatible Integrated.searchRoots) initial
      (pack (Classical.choose terminal_in_fibre))
    rw [Classical.choose_spec terminal_in_fibre]
    exact .single (Integrated.exact_iff_compatible.mp initial_exact),
    fun same => initial_ne ((congrArg pack same).trans (Classical.choose_spec terminal_in_fibre))⟩

theorem initialReceipt_target : pack initialReceipt.reduct = terminalProof :=
  Classical.choose_spec terminal_in_fibre

def initialKey : Key := (view.key (ScopedProof.ofProof initial)).get initial_named

def terminalKey : Key := (view.key (ScopedProof.ofProof terminalProof)).get terminal_named

theorem initial_key : view.key (ScopedProof.ofProof initial) = some initialKey :=
  Option.eq_some_of_isSome initial_named

theorem terminal_key : view.key (ScopedProof.ofProof terminalProof) = some terminalKey :=
  Option.eq_some_of_isSome terminal_named

private def reply (current : ScopedProof) : Option current.Reply :=
  if found : view.key current = some initialKey then
    some (view.reflects initial_key found ▸ initialReceipt)
  else none

def hints : ResidualReceiptDiscovery.Hints := fun proof => reply (ScopedProof.ofProof (pack proof))

theorem hints_initial : hints initial.proof = some initialReceipt := by
  change reply (ScopedProof.ofProof initial) = some initialReceipt
  unfold reply
  rw [dite_eq_left initial_key]
  rfl

theorem hints_terminal : hints terminalProof.proof = none := by
  change reply (ScopedProof.ofProof terminalProof) = none
  have denied : view.key (ScopedProof.ofProof terminalProof) ≠ some initialKey := by
    intro same
    have identical := view.reflects initial_key same
    exact initial_ne (eq_of_heq (ScopedProof.mk.inj identical).2.2.2)
  simp only [reply, dite_eq_right denied]

def noChecks : Integrated.Partial.Query := fun _ => none

private theorem noMove {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a} (count : before.explicitCuts = 0)
    (move : NativeJudgement.CompatibleStep (Integrated.Partial.available noChecks) before after) : False := by
  rcases move.splitUnion with cut | chosen
  · have drops := (cut.toInnermostCut).decreases
    omega
  · clear count move
    induction chosen with
    | root edge => obtain ⟨_, impossible⟩ := edge; contradiction
    | _ => assumption

private theorem localLast (proof : NativeCutProof scope) (cutFree : proof.proof.explicitCuts = 0) :
    (Integrated.Partial.run noChecks proof).last = proof := by
  unfold Integrated.Partial.run
  rw [WellFounded.fix_eq]
  split
  · rename_i step found
    exact (noMove cutFree step).elim
  · split <;> rfl

private theorem find_terminal : ResidualReceiptDiscovery.find hints terminalProof = none := by
  cases found : ResidualReceiptDiscovery.find hints terminalProof with
  | none => rfl
  | some hit =>
    have positive : hit.target ≠ terminalProof := by
      intro same
      have packed : pack hit.rebuild.reduct = pack terminalProof.proof := same
      exact hit.rebuild.progress (eq_of_heq (NativeCutProof.mk.inj packed).2.2).symm
    have trace := hit.trace
    generalize hit.target = target at trace positive
    cases trace with
    | refl => exact (positive rfl).elim
    | more step _ => exact (terminal_exact _ (Integrated.exact_in_full step)).elim

private theorem find_initial : ∃ found, ResidualReceiptDiscovery.find hints initial = some found ∧ found.target = terminalProof := by
  have available : ResidualReceiptDiscovery.ready hints initial.proof := by
    change (hints initial.proof).isSome = true
    rw [hints_initial]
    rfl
  let mkPosition (on : PLift (ResidualReceiptDiscovery.ready hints initial.proof)) :
      Located (ResidualReceiptDiscovery.ready hints) initial.proof :=
    ⟨terminal, 0, scope, initial.type, initial.member, initial.proof, on.down, ⟨id, rfl, fun step => step⟩⟩
  let position := mkPosition ⟨available⟩
  let found : ResidualReceiptDiscovery.Found hints initial := ⟨position, initialReceipt⟩
  refine ⟨found, ?_, initialReceipt_target⟩
  unfold ResidualReceiptDiscovery.find
  rw [locateMarked.eq_def]
  run_tac
    let names := #[
      (Lean.Name.num `_private.CubicalNativePrincipalObligationLocations 0).append
        `NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.PartialPrincipalSearch.atMarkedRoot,
      (Lean.Name.num `_private.CubicalNativeResidualReceiptDiscovery 0).append
        `NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptDiscovery.test]
    Lean.Elab.Tactic.deltaTarget names
  dsimp only
  conv =>
    lhs
    arg 2
    arg 1
    arg 2
    tactic =>
      change _ = (some ⟨available⟩ : Option (PLift (ResidualReceiptDiscovery.ready hints initial.proof)))
      split
      · rename_i missing
        rw [hints_initial] at missing
        contradiction
      · rfl
  simp only [Option.map_some, Option.orElse_some]
  have selected := Option.get_of_eq_some available hints_initial
  change some (ResidualReceiptDiscovery.Found.mk position ((hints initial.proof).get available)) = some found
  rw [selected]

/-- The residual discovery actually selects the original registered
    projection receipt, with its primitive result as the destination. -/
theorem initial_transition :
    ∃ found, ResidualReceiptDiscovery.find hints (Integrated.Partial.run noChecks initial).last = some found ∧
      found.target = terminalProof := by
  have atStart (proof : NativeCutProof scope) (same : proof = initial) :
      ∃ hit, ResidualReceiptDiscovery.find hints proof = some hit ∧ hit.target = terminalProof := by
    subst proof
    exact find_initial
  exact atStart _ (localLast initial rfl)

def initialState : FiniteResidualExecution.State view scope := ⟨initial, initialKey, initial_key⟩
def terminalState : FiniteResidualExecution.State view scope := ⟨terminalProof, terminalKey, terminal_key⟩

def expectedStates : List (FiniteResidualExecution.State view scope) := [initialState, terminalState]

theorem validated : FiniteResidualExecution.validate view expectedStates hints noChecks = true := by
  apply List.all_eq_true.mpr
  intro row listed
  rcases List.mem_cons.mp listed with rfl | last
  · change FiniteResidualExecution.validateState view expectedStates hints noChecks initial = true
    obtain ⟨hit, found, target⟩ := initial_transition
    unfold FiniteResidualExecution.validateState
    dsimp only
    rw [found]
    change FiniteResidualExecution.contains view expectedStates hit.target = true
    rw [target]
    exact (FiniteResidualExecution.contains_exact view expectedStates terminalProof).mpr
      ⟨terminalState, by simp [expectedStates], rfl⟩
  · have same := List.mem_singleton.mp last
    subst row
    change FiniteResidualExecution.validateState view expectedStates hints noChecks terminalProof = true
    unfold FiniteResidualExecution.validateState
    dsimp only
    have noFind (proof : NativeCutProof scope) (same : proof = terminalProof) :
        ResidualReceiptDiscovery.find hints proof = none := by
      subst proof
      exact find_terminal
    rw [noFind _ (localLast terminalProof rfl)]
    change (FiniteResidualExecution.readTerminal noChecks
      (Integrated.Partial.run noChecks terminalProof)).isSome = true
    unfold FiniteResidualExecution.readTerminal
    split
    · rfl
    · change (NativeCutProof.SuppliedTerminal.read (Integrated.Partial.run noChecks terminalProof).last).isSome = true
      have ready (proof : NativeCutProof scope) (same : proof = terminalProof) :
          (NativeCutProof.SuppliedTerminal.read proof).isSome = true := by
        subst proof
        rfl
      exact ready _ (localLast terminalProof rfl)

/-- The implemented collector successfully constructs a finite run from the
    actual registered projection and independently certified primitive terminal. -/
theorem collects : (FiniteResidualExecution.collect view hints noChecks initial).isSome = true :=
  FiniteResidualExecution.collect_of_validated view expectedStates hints noChecks validated initial
    ⟨initialState, List.mem_cons_self, rfl⟩

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteSigmaExecutionExample
