import CubicalSignatureInfinitaryIndexedResults

namespace NatCubical.Glue.Sections.SignatureRecursiveIndexedResults

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteTerms (Raw Adapter Supplier)
open SignatureCompleteSignature (termAdapter)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureFiniteIndexedResults (ResultArrow Layouts withFiniteResults)
open SignatureInfinitaryIndexedResults (indexedName selectedChart read_indexed_restriction Checked callWithOutput)
open BoundSides (CubeSub)

universe m

noncomputable section

section Output

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : InfinitaryEnvironment.{m,m} domains rows)
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))

/-- The selected row is interpreted in the varying fibre on indexed
    branches. Every other branch reads that same row by its old name. -/
def indexedOrOrdinaryCore (Γ : Context.{m}) (operation : signature.lower.Operation) (row : rows.Row operation) :
    Synthesized Γ :=
  match indices operation with
  | none => (environment.result Γ operation).read (rows.output row)
  | some selection => indexedName environment Γ operation row selection

variable {Γ : Context.{m}} {operation : signature.lower.Operation} (row : rows.Row operation)

theorem core_indexed {selection : ResultArrow X (signature.lower.head operation).sort}
    (selected : indices operation = some selection) :
    indexedOrOrdinaryCore environment indices Γ operation row = indexedName environment Γ operation row selection := by
  unfold indexedOrOrdinaryCore
  rw [selected]

theorem core_ordinary (absent : indices operation = none) :
    indexedOrOrdinaryCore environment indices Γ operation row =
      (environment.result Γ operation).read (rows.output row) := by
  unfold indexedOrOrdinaryCore
  rw [absent]

variable (full : FullTarget rows (domains.templates C))
  {V : Context.{m} → Type (m+2)} (adapter : Adapter V)

/-- This hook consumes the original certificate and uses its canonical
    chosen row. The host input checks precede result naming. -/
def indexedOrOrdinary {Γ : Context.{m}} {operation : signature.lower.Operation}
    {children : Attempts Γ operation} (certificate : NodeCertificate environment children) : Option (V Γ) :=
  some (adapter.reflect (indexedOrOrdinaryCore environment indices Γ operation (certificate.row full).val))

theorem output_ordinary {children : Attempts Γ operation} (certificate : NodeCertificate environment children)
    (absent : indices operation = none) :
    indexedOrOrdinary environment indices full adapter certificate = some (adapter.reflect (certificate.result full)) :=
  congrArg (fun named => some (adapter.reflect named)) (core_ordinary environment indices (certificate.row full).val absent)

theorem output_indexed {children : Attempts Γ operation} (certificate : NodeCertificate environment children)
    {selection : ResultArrow X (signature.lower.head operation).sort}
    (selected : indices operation = some selection) :
    indexedOrOrdinary environment indices full adapter certificate =
      some (adapter.reflect (indexedName environment Γ operation (certificate.row full).val selection)) :=
  congrArg (fun named => some (adapter.reflect named)) (core_indexed environment indices (certificate.row full).val selected)

end Output

section Native

open SignatureDependentResultRealization (code)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : InfinitaryEnvironment.{m,m} domains rows)
  (external : SignatureExternalProducts.Host.{m}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value)
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))

/-- Use the indexed naming policy at every constructor occurrence
    visited by the original recursive traversal. -/
def elaborate : ∀ Γ : Context.{m}, List (Value Γ) → Raw registry → Option (Value Γ) :=
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier
    (termAdapter environment.localCompiler.identity external)
    (indexedOrOrdinary environment indices full (termAdapter environment.localCompiler.identity external))


/-- The indexed reader specializes to the original entire recursive
    evaluator when no indexed branch is configured. -/
theorem all_ordinary (unindexed : ∀ operation, indices operation = none)
    (Γ : Context.{m}) (locals : List (Value Γ)) (source : Raw registry) :
    elaborate registry environment external full supplier indices Γ locals source =
      SignatureCompleteTerms.elaborate registry environment external full supplier
        (termAdapter environment.localCompiler.identity external) Γ locals source := by
  let adapter := termAdapter environment.localCompiler.identity external
  have same : @Eq (SignatureCompleteTerms.OutputReader environment Value)
      (indexedOrOrdinary environment indices full adapter) (SignatureCompleteTerms.ordinaryOutput environment full adapter) := by
    funext scope operation children certificate
    exact output_ordinary environment indices full adapter certificate (unindexed operation)
  unfold elaborate
  rw [same, SignatureCompleteTerms.elaborateWithOutput_ordinary]

variable {Γ : Context.{m}} (locals : List (Value Γ)) (head : Nat) (labels : List Nat)
  (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)

set_option hygiene false in
local notation "NativeRead" => elaborate registry environment external full supplier indices Γ locals
set_option hygiene false in
local notation "NativeAdapter" => termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Clause" => Checked registry environment supplier NativeAdapter locals head labels operands NativeRead

/-- The recursive production uses the same supplier certificate and
    chosen row as the isolated arbitrary-arity cut. -/
theorem call_eq :
    NativeRead (.call head labels operands) =
      callWithOutput registry environment supplier NativeAdapter locals head labels operands NativeRead full
        (fun operation row => some (indexedOrOrdinaryCore environment indices Γ operation row)) := by
  rw [SignatureInfinitaryIndexedResults.call_eq_bind, elaborate, SignatureCompleteTerms.elaborateWithOutput]
  rfl

theorem call_eq_some_iff (result : Value Γ) :
    NativeRead (.call head labels operands) = some result ↔
      ∃ checked : Clause,
        result = .core (indexedOrOrdinaryCore environment indices Γ checked.selected.val (checked.row full)) := by
  rw [call_eq]
  constructor
  · intro accepted
    obtain ⟨checked, named, read, same⟩ := (SignatureInfinitaryIndexedResults.call_eq_some_iff _ _ _ _ _ _ _ _ _ _ _ _).mp accepted
    exact ⟨checked, same.trans (congrArg Value.core (Option.some.inj read).symm)⟩
  · rintro ⟨checked, rfl⟩
    exact (SignatureInfinitaryIndexedResults.call_eq_some_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨checked, _, rfl, rfl⟩


/-- Optional indexed naming never adds a new rejection after the
    recursive operands have supplied the original certificate. -/
theorem call_iff_fibres (complete : supplier.Complete) :
    (NativeRead (.call head labels operands)).isSome ↔
      ∃ selected : Resolved registry head labels,
        registry.check head labels = some selected ∧
        ∃ values : Inputs (Y := X) selected.val,
          (∀ slot, ∃ core,
            SignatureInfinitaryIndexedResults.children registry NativeAdapter head labels operands NativeRead selected slot =
              some core ∧ (environment.host Γ).operand core (values slot)) ∧
          (domains.context selected.val).Valid rows values := by
  have same : (NativeRead (.call head labels operands)).isSome ↔
      (SignatureInfinitaryIndexedResults.check registry environment supplier NativeAdapter locals head labels operands NativeRead).isSome := by
    rw [call_eq]
    unfold callWithOutput
    cases SignatureInfinitaryIndexedResults.check registry environment supplier NativeAdapter locals head labels operands NativeRead <;> rfl
  exact same.trans (SignatureInfinitaryIndexedResults.check_iff_fibres registry environment supplier NativeAdapter
    locals head labels operands NativeRead full complete)

theorem call_replays (accepted : Clause) :
    NativeRead (.call head labels operands) =
      some (.core (indexedOrOrdinaryCore environment indices Γ accepted.selected.val (accepted.row full))) :=
  (call_eq_some_iff registry environment external full supplier indices locals head labels operands _).mpr ⟨accepted, rfl⟩

theorem call_ordinary (accepted : Clause) (absent : indices accepted.selected.val = none) :
    NativeRead (.call head labels operands) =
      some (.core (accepted.certificate.result full)) := by
  rw [call_replays registry environment external full supplier indices locals head labels operands accepted]
  exact congrArg (fun value : Synthesized Γ => some (Value.core value))
    (core_ordinary environment indices (accepted.row full) absent)

theorem call_indexed (accepted : Clause)
    (chosen : ResultArrow X (signature.lower.head accepted.selected.val).sort)
    (found : indices accepted.selected.val = some chosen) :
    NativeRead (.call head labels operands) =
      some (.core (indexedName environment Γ accepted.selected.val (accepted.row full) chosen)) := by
  rw [call_replays registry environment external full supplier indices locals head labels operands accepted]
  exact congrArg (fun value : Synthesized Γ => some (Value.core value))
    (core_indexed environment indices (accepted.row full) found)

variable (accepted : Clause)

/-- The native value returned by a recursive child is the actual
    operand read against the same selected model row. -/
theorem child_admitted (slot : Slot accepted.selected.val) (child : Synthesized Γ)
    (found : NativeRead (operands accepted.selected slot) = some (.core child)) :
    (environment.host Γ).operand child (rows.input (accepted.row full) slot) := by
  obtain ⟨original, core, read, erased, admitted⟩ := accepted.operand_read full slot
  obtain rfl := Option.some.inj (read.symm.trans found)
  change some child = some core at erased
  obtain rfl := Option.some.inj erased
  exact admitted

variable (chosen : ResultArrow X (signature.lower.head accepted.selected.val).sort)
  (selected : indices accepted.selected.val = some chosen)

set_option hygiene false in
local notation "SelectedChart" => selectedChart environment Γ accepted.selected.val (accepted.row full) chosen

include selected in
/-- The revised recursive rule produces the whole indexed output
    and reads any signed or mixed restriction of that exact row. -/
theorem call_observes_indexed (point : Γ.At (signature.lower.head accepted.selected.val).cube)
    (generic : (environment.result Γ accepted.selected.val).parameterMap.apply point =
      genericCube (signature.lower.head accepted.selected.val).cube)
    (reflects : environment.localCompiler.identity.converts
      (code chosen.kan (SelectedChart).index) (code chosen.kan (SelectedChart).index))
    (substitution : CubeSub (signature.lower.head accepted.selected.val).cube d) :
    ((NativeRead (.call head labels operands)).bind Value.eraseCore).bind
      ((SelectedChart).readAt environment.localCompiler.identity (Γ.restrict point substitution)) =
      some ((X.carrier (signature.lower.head accepted.selected.val).sort).restrict
        (rows.output (accepted.row full)) substitution) := by
  rw [call_indexed registry environment external full supplier indices locals head labels operands accepted chosen selected]
  exact read_indexed_restriction environment Γ accepted.selected.val (accepted.row full) chosen point generic reflects substitution

end Native


section Finite

open ConstructorOperands
open SignatureFiniteIndexedResults (Accepted constructorKernel emit_indexed indexedResult)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (regular : InfinitaryEnvironment.{m,m} domains rows)
  (external : SignatureExternalProducts.Host.{m}) (full : FullTarget rows (domains.templates C))
  (layouts : Layouts domains)
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))

set_option hygiene false in
local notation "FiniteEnvironment" => withFiniteResults registry regular full layouts indices

variable (supplier : Supplier registry (FiniteEnvironment) Value)
  {Γ : Context.{m}} (locals : List (Value Γ))
  (head : Nat) (labels : List Nat) (count : Nat) (operands : Fin count → Raw registry)

set_option hygiene false in
local notation "NativeRead" =>
  elaborate registry (FiniteEnvironment) external full supplier indices Γ locals

/-- Where finite layouts are supplied, the same recursive invocation
    can also use the genuine checked finite callback and its indexed
    emission. The children still use the indexed recursive reader. -/
theorem finite_call_indexed
    (arguments : Fin count → Synthesized Γ)
    (childrenRead : ∀ slot, (NativeRead (operands slot)).bind Value.eraseCore = some (arguments slot))
    (accepted : Accepted registry regular layouts Γ ⟨head, labels, count, arguments⟩)
    (acceptedAt : Kernel.check registry domains rows (constructorKernel regular layouts Γ) full
      ⟨head, labels, count, arguments⟩ = some accepted)
    (chosen : ResultArrow X (signature.lower.head accepted.operation).sort)
    (selected : indices accepted.operation = some chosen) :
    NativeRead (.finiteCall head labels count operands) =
      some (.core (indexedResult registry regular layouts accepted chosen)) := by
  have collected := (Finite.tables_eq_some count _ arguments).mpr childrenRead
  have emitted : (FiniteEnvironment).localCompiler.constructor Γ ⟨head, labels, count, arguments⟩ =
      some (indexedResult registry regular layouts accepted chosen) :=
    (SignatureFiniteIndexedResults.constructor_eq_some_iff registry regular full layouts indices _ _).mpr
      ⟨accepted, acceptedAt, emit_indexed registry regular layouts indices accepted selected⟩
  rw [elaborate, SignatureCompleteTerms.elaborateWithOutput]
  change (Finite.tables count (fun slot => (NativeRead (operands slot)).bind Value.eraseCore)).bind
    (fun collected => ((FiniteEnvironment).localCompiler.constructor Γ ⟨head, labels, count, collected⟩).map
      Value.core) = _
  rw [collected, Option.bind_some, emitted]
  rfl

end Finite

end
end NatCubical.Glue.Sections.SignatureRecursiveIndexedResults
