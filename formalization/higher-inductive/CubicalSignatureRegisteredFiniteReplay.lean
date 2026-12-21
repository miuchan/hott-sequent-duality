import CubicalSignatureLocatedFiniteCall
import CubicalSignatureFiniteIndexedResults

namespace NatCubical.Glue.Sections.SignatureRegisteredFiniteReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals termAdapter)
open SignatureGeneratedComputations (Position)
open SignatureComputationScopes (State followWithOutput)
open SignatureLocatedClosureDispatch (CallReader FiniteNumberingReader LocatedFiniteCall nativeFiniteCut_iff)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureFiniteIndexedResults (Layouts ResultArrow constructorKernel emit withFiniteResults constructor_eq_some_iff)
open ConstructorOperands (Kernel Layout)
open InfinitaryOperands (Slot)
open LedgerIteration

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} (registry : HeadResolution.Registry header.interleaved)
  {domains : Signature.Domains header.signature} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) X}
  (regular : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows)
  (full : FullTarget rows (domains.templates C)) (layouts : Layouts domains)
  (indices : ∀ op : header.signature.Operation, Option (ResultArrow X (header.signature.head op).sort))

set_option hygiene false in
local notation "Native" => withFiniteResults registry regular full layouts indices

variable {external : SignatureExternalProducts.Host.{m}}
  {supplier : SignatureCompleteTerms.Supplier registry Native Value}
  (output : SignatureCompleteTerms.OutputReader Native Value)
  {Γ : Context.{m}} {initial : State.{m} Value} {lexical : Locals Γ}
  {head : Nat} {labels : List Nat} {count : Nat} {root : SignatureCompleteTerms.Raw registry}
  {operands : Fin count → SignatureCompleteTerms.Raw registry}
  {JoinRoot JoinLabel : Type m} {joinTable : Table SortLabel VarLabel Token JoinRoot JoinLabel}
  {joined : Table.Checked sorts joinTable} {reader : CallReader joined registry}
  {position : Position root (.finiteCall head labels count operands)}
  (call : LocatedFiniteCall reader (FiniteNumberingReader.registered layouts registry) position)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter regular.localCompiler.identity external
set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput registry Native external full supplier Adapter output Γ lexical
set_option hygiene false in
local notation "Follow" => followWithOutput registry Native external full supplier Adapter output initial
set_option hygiene false in
local notation "KernelAt" => constructorKernel regular layouts Γ

private theorem fin_cast {first next : Nat} (same : first = next) (index : Fin first) :
    (same ▸ index : Fin next) = Fin.cast same index := by
  cases same
  rfl

/-- Observe the actual finite callback at its one registered layout.
The only output hypothesis concerns the name emitted for that same
successful kernel certificate. -/
theorem registered_native_observed {result : Value Γ}
    (readOutput : ∀ {raw : Kernel.Call (Synthesized Γ)}
      (selected : Kernel.Checked registry domains rows KernelAt raw),
      Kernel.check registry domains rows KernelAt full raw = some selected →
        ((Native).host Γ).operand (emit registry regular layouts indices selected) (rows.output selected.row))
    (reached : Follow position = some ⟨Γ, lexical⟩)
    (checked : Check (.finiteCall head labels count operands) = some result) :
    ∃ row : rows.Row call.selected.val,
      (∀ slot, Follow (call.operandPosition slot) = some ⟨Γ, lexical⟩ ∧
        ∃ value, Check (operands (call.operandIndex slot)) = some value ∧
          Denotes header Native value (rows.input row slot)) ∧
      Denotes header Native result (rows.output row) := by
  obtain ⟨actual, returned, args, callback, returnedAt⟩ :=
    (nativeFiniteCut_iff (full := full) (supplier := supplier) output).mp checked
  obtain ⟨selected, fromKernel, rfl⟩ :=
    (constructor_eq_some_iff registry regular full layouts indices _ _).mp callback
  have resultAtRow : Denotes header Native result (rows.output selected.row) :=
    ⟨_, (congrArg Value.eraseCore returnedAt).symm, readOutput selected fromKernel⟩
  have selectedAt := (registry.lookup_iff head labels _).mpr selected.headReads
  have namedAt := (registry.lookup_iff head labels _).mpr call.selected.property
  have sameDecoded := Option.some.inj (selectedAt.symm.trans namedAt)
  have sameOperation : selected.operation = call.selected.val := by
    simpa only [header.interleaved.encode_decode] using congrArg header.interleaved.encode sameDecoded
  rcases selected with ⟨operation, branch, sizeAt, inputs, typedInputs, valid, row, rowInputs⟩
  change operation = call.selected.val at sameOperation
  subst operation
  refine ⟨row, ?_, resultAtRow⟩
  intro slot
  refine ⟨(LocatedFiniteCall.operand_scope (external := external) (full := full) (supplier := supplier) output call slot).trans reached, ?_⟩
  let layout := layouts.positions call.selected.val
  have exactNumbering : call.numbering = ⟨layout, sizeAt.symm⟩ :=
    Subtype.ext (call.numbered_by_kernel regular layouts Γ)
  have exactIndex : call.operandIndex slot = Fin.cast sizeAt.symm (layout.number slot) := by
    have transported := congrArg (fun numbered : {layout : Layout (Slot call.selected.val) // layout.size = count} =>
      numbered.property ▸ numbered.val.number slot) exactNumbering
    exact transported.trans (fin_cast sizeAt.symm (layout.number slot))
  obtain ⟨value, readValue, erased⟩ := Option.bind_eq_some_iff.mp (args (call.operandIndex slot))
  have observed := typedInputs (layout.number slot)
  change ((Native).host Γ).operand (actual (Fin.cast sizeAt.symm (layout.number slot))) (inputs (layout.slot (layout.number slot))) at observed
  rw [← exactIndex, layout.slot_number, ← rowInputs slot] at observed
  exact ⟨value, readValue, _, erased, observed⟩

end
end NatCubical.Glue.Sections.SignatureRegisteredFiniteReplay
