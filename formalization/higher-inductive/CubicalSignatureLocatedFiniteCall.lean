import CubicalSignatureLocatedCallReader
import CubicalSignatureFiniteIndexedResults
import CubicalSignatureIntrinsicOutputSemantics

namespace NatCubical.Glue.Sections.SignatureLocatedClosureDispatch

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Position)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open ConstructorOperands (Layout)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {joined : Table.Checked sorts table}
  {native : InterleavedSignature J} {registry : HeadResolution.Registry native}
  {head : Nat} {labels : List Nat} {count : Nat} {root : SignatureCompleteTerms.Raw registry}
  {written : Fin count → SignatureCompleteTerms.Raw registry}

/-- Read the slot numbering at the actual written operand count. -/
structure FiniteNumberingReader (registry : HeadResolution.Registry native) where
  read : ∀ {head labels} (selected : Resolved registry head labels),
    registry.check head labels = some selected → (count : Nat) →
      Option {layout : Layout (Slot selected.val) // layout.size = count}

def noFiniteNumbering (registry : HeadResolution.Registry native) : FiniteNumberingReader registry :=
  ⟨fun _ _ _ => none⟩

namespace FiniteNumberingReader

variable {domains : Signature.Domains native.lower}
  (layouts : SignatureFiniteIndexedResults.Layouts domains)
  (registry : HeadResolution.Registry native)

/-- Use exactly the layout read by the native finite kernel.
Only the written argument count is compared. -/
def registered : FiniteNumberingReader registry :=
  ⟨fun selected _ count =>
    if sized : (layouts.positions selected.val).size = count then
      some ⟨layouts.positions selected.val, sized⟩ else none⟩

variable {head : Nat} {labels : List Nat} (selected : Resolved registry head labels)
  (found : registry.check head labels = some selected) (count : Nat)

theorem registered_replays (sized : (layouts.positions selected.val).size = count) :
    (registered layouts registry).read selected found count = some ⟨layouts.positions selected.val, sized⟩ := by
  simp only [registered, dite_eq_left sized]

theorem registered_eq_some_iff (numbering : {layout : Layout (Slot selected.val) // layout.size = count}) :
    (registered layouts registry).read selected found count = some numbering ↔
      numbering.val = layouts.positions selected.val := by
  constructor
  · intro recorded
    by_cases sized : (layouts.positions selected.val).size = count
    · rw [registered_replays layouts registry selected found count sized] at recorded
      exact congrArg Subtype.val (Option.some.inj recorded).symm
    · simp only [registered, dite_eq_right sized] at recorded
      cases recorded
  · intro same
    have sized := (congrArg Layout.size same).symm.trans numbering.property
    exact (registered_replays layouts registry selected found count sized).trans
      (congrArg some (Subtype.ext same.symm))

theorem registered_eq_none_iff :
    (registered layouts registry).read selected found count = none ↔
      (layouts.positions selected.val).size ≠ count := by
  by_cases sized : (layouts.positions selected.val).size = count <;> simp [registered, sized]

end FiniteNumberingReader

/-- A finite source call retains the original callback's numbering
and the very same head/reference used for joined guard construction. -/
structure LocatedFiniteCall (reader : CallReader joined registry)
    (numbers : FiniteNumberingReader registry)
    (position : Position root (.finiteCall head labels count written)) where
  selected : Resolved registry head labels
  found : registry.check head labels = some selected
  reference : CallReference joined selected
  read : reader.read selected found = some reference
  numbering : {layout : Layout (Slot selected.val) // layout.size = count}
  numbered : numbers.read selected found count = some numbering

namespace LocatedFiniteCall

variable (reader : CallReader joined registry) (numbers : FiniteNumberingReader registry)
  (position : Position root (.finiteCall head labels count written))

/-- Read the original branch, its joined reference and the callback's
registered numbering in order. -/
def locate : Option (LocatedFiniteCall reader numbers position) :=
  (registry.check head labels).attach.bind fun chosen =>
    (reader.read chosen.val chosen.property).attach.bind fun named =>
      (numbers.read chosen.val chosen.property count).attach.map fun numbered =>
        ⟨chosen.val, chosen.property, named.val, named.property, numbered.val, numbered.property⟩

theorem locate_replay (call : LocatedFiniteCall reader numbers position) :
    locate reader numbers position = some call := by
  rcases call with ⟨selected, found, reference, read, numbering, recorded⟩
  rw [locate, Option.attach_eq_some _ ⟨selected, found⟩, Option.bind_some,
    Option.attach_eq_some _ ⟨reference, read⟩, Option.bind_some,
    Option.attach_eq_some _ ⟨numbering, recorded⟩, Option.map_some]

theorem locate_iff : (locate reader numbers position).isSome ↔
    Nonempty (LocatedFiniteCall reader numbers position) :=
  ⟨fun found => ⟨(locate reader numbers position).get found⟩,
    fun ⟨call⟩ => Option.isSome_of_eq_some (locate_replay reader numbers position call)⟩

variable {reader numbers position} (call : LocatedFiniteCall reader numbers position)

def operandIndex (slot : Slot call.selected.val) : Fin count :=
  call.numbering.2 ▸ call.numbering.1.number slot

theorem operandIndex_injective : Function.Injective call.operandIndex := by
  intro first next same
  have castValue {first next : Nat} (size : first = next) (index : Fin first) :
      (size ▸ index : Fin next).val = index.val := by
    cases size
    rfl
  have native : call.numbering.1.number first = call.numbering.1.number next :=
    Fin.ext (by simpa only [operandIndex, castValue] using congrArg Fin.val same)
  exact (call.numbering.1.slot_number first).symm.trans
    ((congrArg call.numbering.1.slot native).trans (call.numbering.1.slot_number next))

def operandPosition (slot : Slot call.selected.val) : Position root (written (call.operandIndex slot)) :=
  .descend position (.finiteArgument (call.operandIndex slot))

theorem operand_position_exact (slot : Slot call.selected.val) :
    call.operandPosition slot = .descend position (.finiteArgument (call.numbering.2 ▸ call.numbering.1.number slot)) := rfl

end LocatedFiniteCall

section NativeCheck

open SignatureLexicalTypeClosure (Value)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureCompleteSignature (Locals termAdapter)
open SignatureComputationScopes (State followWithOutput)
open SignatureIntrinsicBoundaries (FiniteOutputCoherence)
open SignatureLexicalBoundaryLowering (Denotes)
open LedgerIteration

variable {Old OldLabel : Type m} {old : Table SortLabel VarLabel Token Old OldLabel}
  {before : Table.Checked sorts old} {registry : HeadResolution.Registry before.interleaved}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains before.signature} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (before.signature.profile C) X}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  (output : SignatureCompleteTerms.OutputReader environment Value)
  {head : Nat} {labels : List Nat} {count : Nat} {root : SignatureCompleteTerms.Raw registry}
  {written : Fin count → SignatureCompleteTerms.Raw registry} {reader : CallReader joined registry}
  {numbers : FiniteNumberingReader registry}
  {position : Position root (.finiteCall head labels count written)} (call : LocatedFiniteCall reader numbers position)
  {Γ : Context.{u}} {lexical : Locals Γ} {result : Value Γ} {initial : State.{u} Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Native" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output Γ lexical
set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output initial

/-- Invert the real finite callback after the same recursive output-aware
reader has supplied the erased arguments at every written index. -/
theorem nativeFiniteCut_iff :
    Native (.finiteCall head labels count written) = some result ↔
      ∃ (arguments : Fin count → Synthesized Γ) (returned : Synthesized Γ),
        (∀ index, (Native (written index)).bind Value.eraseCore = some (arguments index)) ∧
        environment.localCompiler.constructor Γ ⟨head, labels, count, arguments⟩ = some returned ∧
        Value.core returned = result := by
  simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind]
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨arguments, collected, observed⟩
    obtain ⟨returned, callback, checked⟩ := Option.map_eq_some_iff.mp observed
    exact ⟨arguments, returned, (ConstructorOperands.Finite.tables_eq_some _ _ _).mp collected, callback, checked⟩
  · rintro ⟨arguments, returned, children, callback, rfl⟩
    exact ⟨arguments, (ConstructorOperands.Finite.tables_eq_some _ _ _).mpr children,
      Option.map_eq_some_iff.mpr ⟨returned, callback, rfl⟩⟩

namespace LocatedFiniteCall

theorem operand_scope (slot : Slot call.selected.val) :
    Follow (call.operandPosition slot) = Follow position := by
  rw [operandPosition, followWithOutput]
  cases Follow position <;> rfl

/-- Reuse finite callback coherence only at the selected numbering.
The lexical readings and row observations have exactly the same slots
as the joined named call. -/
theorem native_observed
    (law : FiniteOutputCoherence (Γ := Γ) full output external supplier)
    (reached : Follow position = some ⟨Γ, lexical⟩)
    (checked : Native (.finiteCall head labels count written) = some result) :
    ∃ row : rows.Row call.selected.val,
      (∀ slot, Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ ∧
        ∃ value, Native (written (call.operandIndex slot)) = some value ∧ Denotes before environment value (rows.input row slot)) ∧
      Denotes before environment result (rows.output row) := by
  obtain ⟨row, arguments, outputAt⟩ := law call.selected call.found call.numbering lexical written result checked
  exact ⟨row, fun slot => ⟨(operand_scope (external := external) (full := full) (supplier := supplier) output call slot).trans
    reached, arguments slot⟩, outputAt⟩

end LocatedFiniteCall

end NativeCheck

section RegisteredKernel

open SignatureIdentityCompiler (Context)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains native.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (native.lower.profile C) Y}
  (regular : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows)
  (layouts : SignatureFiniteIndexedResults.Layouts domains) (Γ : Context.{m})
  {reader : CallReader joined registry}
  {position : Position root (.finiteCall head labels count written)}
  (call : LocatedFiniteCall reader (FiniteNumberingReader.registered layouts registry) position)

/-- The located numbering is the actual kernel layout read at the
resolved operation. -/
theorem LocatedFiniteCall.numbered_by_kernel :
    call.numbering.val =
      (SignatureFiniteIndexedResults.constructorKernel regular layouts Γ).positions call.selected.val :=
  (FiniteNumberingReader.registered_eq_some_iff layouts registry call.selected call.found count call.numbering).mp
    call.numbered

end RegisteredKernel

end NatCubical.Glue.Sections.SignatureLocatedClosureDispatch
