import CubicalSignatureConstructorObservation
import CubicalSignatureCompleteSignature

namespace NatCubical.Glue.Sections.SignatureFiniteIndexedResults

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ConstructorOperands
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureUnifiedSurface (InfinitaryEnvironment ResultName)
open SignatureConstructorObservation (IndexedChart indexedOutput)
open SignatureCompleteSignature (termAdapter)
open BoundSides (CubeSub)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (regular : InfinitaryEnvironment.{m,m} domains rows) (full : FullTarget rows (domains.templates C))

/-- The finite callback uses precisely the stored enumerations of slots
    and their generated domain tests. -/
structure Layouts (domains : Signature.Domains signature.lower) where
  positions : ∀ op : signature.lower.Operation, Layout (signature.lower.head op).inputs.scope.Variable
  guards : ∀ op : signature.lower.Operation, Layout (domains.context op).Guard

variable (layouts : Layouts domains)

/-- Use the original checker and its real typed input and row host.
    Only the finite enumerations and decisions are supplied here. -/
def constructorKernel (Γ : Context.{m}) : Kernel domains rows (Synthesized Γ) where
  positions := layouts.positions
  guards := layouts.guards
  read := (regular.host Γ).read
  operand := (regular.host Γ).operand
  read_exact := (regular.host Γ).read_exact
  test operation tuple guard := Classical.propDecidable (((domains.context operation).test C guard).Holds rows tuple)
  row := (regular.host Γ).row

/-- An indexed output uses a named structural map and its chosen
    relative composition on the original model. -/
structure ResultArrow (X : Diagram.{m,m,m} J) (sort : J.Obj) where
  base : J.Obj
  arrow : J.Hom sort base
  kan : Kan Cofibrations.original (X.arrow arrow)

variable (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))
  {Γ : Context.{m}} {raw : Kernel.Call (Synthesized Γ)}

abbrev Accepted (Γ : Context.{m}) (raw : Kernel.Call (Synthesized Γ)) :=
  Kernel.Checked registry domains rows (constructorKernel regular layouts Γ) raw

variable (checked : Accepted registry regular layouts Γ raw)

abbrev output := checked.value registry domains rows (constructorKernel regular layouts Γ)

abbrev parameter := (regular.result Γ checked.operation).parameterMap

/-- The index is evaluated on the specific output that the real finite
    checker selected, at the original contextual parameter name. -/
def resultChart (selection : ResultArrow X (signature.lower.head checked.operation).sort) :
    IndexedChart X Γ (signature.lower.head checked.operation).sort :=
  indexedOutput selection.arrow selection.kan (parameter registry regular layouts checked) (output registry regular layouts checked)

def indexedResult (selection : ResultArrow X (signature.lower.head checked.operation).sort) : Synthesized Γ :=
  (resultChart registry regular layouts checked selection).nameResult
    (parameter registry regular layouts checked) (output registry regular layouts checked) rfl

def emit : Synthesized Γ :=
  match indices checked.operation with
  | none => (regular.result Γ checked.operation).read (output registry regular layouts checked)
  | some chosen => indexedResult registry regular layouts checked chosen

theorem emit_indexed {chosen : ResultArrow X (signature.lower.head checked.operation).sort}
    (selected : indices checked.operation = some chosen) :
    emit registry regular layouts indices checked = indexedResult registry regular layouts checked chosen := by
  unfold emit
  rw [selected]

theorem emit_ordinary (absent : indices checked.operation = none) :
    emit registry regular layouts indices checked =
      (regular.result Γ checked.operation).read (output registry regular layouts checked) := by
  unfold emit
  rw [absent]

/-- Replace the finite constructor callback, leaving the actual
    arbitrary-index constructor host and result-name interface intact. -/
def withFiniteResults : InfinitaryEnvironment.{m,m} domains rows :=
  let compiler : SignatureUnifiedSurface.LocalCompiler.{m} :=
    ⟨regular.localCompiler.identity, fun Γ raw =>
      (Kernel.check registry domains rows (constructorKernel regular layouts Γ) full raw).map
        (emit registry regular layouts indices)⟩
  { regular with localCompiler := compiler }

theorem constructor_eq_some_iff (raw : Kernel.Call (Synthesized Γ)) (value : Synthesized Γ) :
    (withFiniteResults registry regular full layouts indices).localCompiler.constructor Γ raw = some value ↔
      ∃ accepted : Accepted registry regular layouts Γ raw,
        Kernel.check registry domains rows (constructorKernel regular layouts Γ) full raw = some accepted ∧
        emit registry regular layouts indices accepted = value :=
  Option.map_eq_some_iff

theorem constructor_eq_none_iff (raw : Kernel.Call (Synthesized Γ)) :
    (withFiniteResults registry regular full layouts indices).localCompiler.constructor Γ raw = none ↔
      ¬ Kernel.Admitted registry domains rows (constructorKernel regular layouts Γ) raw := by
  change ((Kernel.check registry domains rows (constructorKernel regular layouts Γ) full raw).map _ = none) ↔ _
  rw [Option.map_eq_none_iff, Kernel.check_rejects]



section Observation

open SignatureDependentResultRealization (code)

variable (selection : ResultArrow X (signature.lower.head checked.operation).sort)

theorem result_index :
    (resultChart registry regular layouts checked selection).index =
      ((parameter registry regular layouts checked).thenMap (nameMap (output registry regular layouts checked))).thenMap
        (X.arrow selection.arrow) := rfl

variable
  (reflects : regular.localCompiler.identity.converts
    (code selection.kan (resultChart registry regular layouts checked selection).index)
    (code selection.kan (resultChart registry regular layouts checked selection).index))

include reflects in
/-- Reading the returned dependent term recovers the selected row at
    its full incoming cube, with its actually evaluated index. -/
theorem read_indexed_exact
    (point : Γ.At (signature.lower.head checked.operation).cube)
    (generic : (parameter registry regular layouts checked).apply point =
      genericCube (signature.lower.head checked.operation).cube) :
    (resultChart registry regular layouts checked selection).readAt regular.localCompiler.identity point
      (indexedResult registry regular layouts checked selection) = some (output registry regular layouts checked) :=
  (resultChart registry regular layouts checked selection).read_named_generic regular.localCompiler.identity
    (parameter registry regular layouts checked) (output registry regular layouts checked) point generic rfl reflects

include reflects in
/-- Signed faces, degeneracies and mixed restrictions all come from
    restricting the output of the same actual model row. -/
theorem read_indexed_restriction
    (point : Γ.At (signature.lower.head checked.operation).cube)
    (generic : (parameter registry regular layouts checked).apply point =
      genericCube (signature.lower.head checked.operation).cube)
    (substitution : CubeSub (signature.lower.head checked.operation).cube d) :
    (resultChart registry regular layouts checked selection).readAt regular.localCompiler.identity
      (Γ.restrict point substitution) (indexedResult registry regular layouts checked selection) =
      some ((X.carrier (signature.lower.head checked.operation).sort).restrict
        (output registry regular layouts checked) substitution) :=
  (resultChart registry regular layouts checked selection).read_named_signed regular.localCompiler.identity
    (parameter registry regular layouts checked) (output registry regular layouts checked) point generic rfl reflects substitution

end Observation

section ObservedHost

open SignatureConstructorObservation (withIndexedOperands read_indexed_result)

variable (points : ∀ Γ : Context.{m}, J.Obj → (d : Nat) → Option (Γ.At d))
  (chartAt : ∀ (Γ : Context.{m}) (sort : J.Obj), Option (IndexedChart X Γ sort))

set_option hygiene false in
local notation "Prepared" => (withIndexedOperands regular points chartAt)

variable (accepted : Accepted registry Prepared layouts Γ raw)
  (chosen : ResultArrow X (signature.lower.head accepted.operation).sort)
  (found : indices accepted.operation = some chosen)

set_option hygiene false in
local notation "CarrierSort" => (signature.lower.head accepted.operation).sort
set_option hygiene false in
local notation "Cube" => (signature.lower.head accepted.operation).cube
set_option hygiene false in
local notation "NativeChart" => resultChart registry Prepared layouts accepted chosen
set_option hygiene false in
local notation "NativeResult" => indexedResult registry Prepared layouts accepted chosen

include found in
/-- The dependent output of this finite kernel can be read by the
    actual extended operand host when it is chosen at the same index. -/
theorem read_emitted_as_operand (point : Γ.At Cube)
    (generic : (parameter registry Prepared layouts accepted).apply point = genericCube Cube)
    (selectedChart : chartAt Γ CarrierSort = some NativeChart)
    (selectedPoint : points Γ CarrierSort Cube = some point)
    (reflects : regular.localCompiler.identity.converts
      (SignatureDependentResultRealization.code chosen.kan (NativeChart).index)
      (SignatureDependentResultRealization.code chosen.kan (NativeChart).index))
    (unread : (regular.host Γ).read (i := CarrierSort) (d := Cube) NativeResult = none) :
    ((withFiniteResults registry Prepared full layouts indices).host Γ).read (i := CarrierSort) (d := Cube)
      (emit registry Prepared layouts indices accepted) = some (output registry Prepared layouts accepted) := by
  rw [emit_indexed registry Prepared layouts indices accepted found]
  exact read_indexed_result regular points chartAt (parameter registry Prepared layouts accepted)
    (output registry Prepared layouts accepted) chosen.arrow chosen.kan point generic selectedChart selectedPoint reflects unread

end ObservedHost

section Recursive

variable (external : SignatureExternalProducts.Host.{m})
  (supplier : SignatureCompleteTerms.Supplier registry (withFiniteResults registry regular full layouts indices) Value)
  (locals : List (Value Γ))

set_option hygiene false in
local notation "Native" => (withFiniteResults registry regular full layouts indices)

set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborate registry Native external full supplier
    (termAdapter regular.localCompiler.identity external) Γ locals

variable (head : Nat) (labels : List Nat) (count : Nat)
  (operands : Fin count → SignatureCompleteTerms.Raw registry)

/-- The real recursive checker collects its actual child cores, runs
    the normal finite kernel once, and uses that very row's result. -/
theorem finite_call_eq :
    Check (.finiteCall head labels count operands) =
      (Finite.tables count (fun slot => (Check (operands slot)).bind Value.eraseCore)).bind
        fun arguments => (Kernel.check registry domains rows (constructorKernel regular layouts Γ) full
          ⟨head, labels, count, arguments⟩).map (fun accepted => .core (emit registry regular layouts indices accepted)) := by
  rw [SignatureCompleteTerms.elaborate_finiteCall]
  simp only [Option.bind_eq_bind, withFiniteResults, termAdapter, Option.map_map]
  rfl

theorem finite_call_eq_some_iff (value : Value Γ) :
    Check (.finiteCall head labels count operands) = some value ↔
      ∃ arguments : Fin count → Synthesized Γ,
        (∀ slot, (Check (operands slot)).bind Value.eraseCore = some (arguments slot)) ∧
        ∃ accepted : Accepted registry regular layouts Γ ⟨head, labels, count, arguments⟩,
          Kernel.check registry domains rows (constructorKernel regular layouts Γ) full ⟨head, labels, count, arguments⟩ =
            some accepted ∧
          value = .core (emit registry regular layouts indices accepted) := by
  rw [finite_call_eq]
  constructor
  · intro found
    obtain ⟨arguments, read, output⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨accepted, checked, same⟩ := Option.map_eq_some_iff.mp output
    exact ⟨arguments, (Finite.tables_eq_some _ _ _).mp read, accepted, checked, same.symm⟩
  · rintro ⟨arguments, read, accepted, checked, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨arguments, (Finite.tables_eq_some _ _ _).mpr read,
      Option.map_eq_some_iff.mpr ⟨accepted, checked, rfl⟩⟩

/-- A checked indexed branch yields a dependent term through the real
    finite callback, retaining the native member representation. -/
theorem finite_call_indexed_replays
    (arguments : Fin count → Synthesized Γ)
    (read : ∀ slot, (Check (operands slot)).bind Value.eraseCore = some (arguments slot))
    (accepted : Accepted registry regular layouts Γ ⟨head, labels, count, arguments⟩)
    (checked : Kernel.check registry domains rows (constructorKernel regular layouts Γ) full
      ⟨head, labels, count, arguments⟩ = some accepted)
    (chosen : ResultArrow X (signature.lower.head accepted.operation).sort)
    (indexed : indices accepted.operation = some chosen) :
    Check (.finiteCall head labels count operands) = some (.core (indexedResult registry regular layouts accepted chosen)) :=
  (finite_call_eq_some_iff registry regular full layouts indices external supplier locals head labels count operands _).mpr
    ⟨arguments, read, accepted, checked, congrArg Value.core (emit_indexed registry regular layouts indices accepted indexed).symm⟩


open SignatureDependentResultRealization (code)

/-- Composing the genuine finite source checker with the dependent
    readback observes the requested restriction of the original row. -/
theorem finite_call_observes_indexed
    (arguments : Fin count → Synthesized Γ)
    (read : ∀ slot, (Check (operands slot)).bind Value.eraseCore = some (arguments slot))
    (accepted : Accepted registry regular layouts Γ ⟨head, labels, count, arguments⟩)
    (checked : Kernel.check registry domains rows (constructorKernel regular layouts Γ) full
      ⟨head, labels, count, arguments⟩ = some accepted)
    (chosen : ResultArrow X (signature.lower.head accepted.operation).sort)
    (indexed : indices accepted.operation = some chosen)
    (point : Γ.At (signature.lower.head accepted.operation).cube)
    (generic : (parameter registry regular layouts accepted).apply point =
      genericCube (signature.lower.head accepted.operation).cube)
    (reflects : regular.localCompiler.identity.converts
      (code chosen.kan (resultChart registry regular layouts accepted chosen).index)
      (code chosen.kan (resultChart registry regular layouts accepted chosen).index))
    (substitution : CubeSub (signature.lower.head accepted.operation).cube d) :
    ((Check (.finiteCall head labels count operands)).bind Value.eraseCore).bind
      ((resultChart registry regular layouts accepted chosen).readAt regular.localCompiler.identity (Γ.restrict point substitution)) =
      some ((X.carrier (signature.lower.head accepted.operation).sort).restrict
        (output registry regular layouts accepted) substitution) := by
  rw [finite_call_indexed_replays registry regular full layouts indices external supplier locals head labels count operands
    arguments read accepted checked chosen indexed]
  exact read_indexed_restriction registry regular layouts accepted chosen reflects point generic substitution

end Recursive

end
end NatCubical.Glue.Sections.SignatureFiniteIndexedResults
