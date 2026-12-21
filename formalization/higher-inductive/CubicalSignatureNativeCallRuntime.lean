import CubicalSignatureNativeConstructorModel
import CubicalSignatureGeneratedBoundaryCompiler

namespace NatCubical.Glue.Sections.SignatureNativeCallRuntime

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler LedgerIteration
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeIdentityTranslation (Supplies)
open SignatureNativeBoundaryTranslation (PrimitiveRules SelectedRules ProperReads elaborate_replays_with_proper)
open SignatureNativeBoundaryApplications (Argument Binding Operands Call Located locate Naming Modeled NativeInputs)
open SignatureGeneratedBoundaryCompiler (dispatch lower dispatch_exact)
open SignatureNestedInfinitary (NodeCertificate certificate_iff)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Root RootLabel : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel (ULift.{m,0} Nat) Root RootLabel}
  (header : Table.Checked sorts table) (printRoot : Nat → RootLabel)

set_option hygiene false in
local notation "Registry" => header.numericRegistry printRoot (fun n => ULift.up n)

variable {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier (Registry) environment Value)

set_option hygiene false in
local notation "Reader" => SignatureCompleteTerms.elaborateWithOutput (Registry) environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external)

abbrev Grade (op : header.signature.Operation) := (Y.carrier (header.signature.head op).sort).At (header.signature.head op).cube

/-- An output reader indexed by the actual row's whole cube. This is compatible with dependent
    result charts as well as the default constructor name. -/
def rowReader (name : ∀ (Γ : Context.{u}) (op : header.signature.Operation), Inputs Y op → Grade (Y := Y) header op → Option (Value Γ)) :
    SignatureCompleteTerms.OutputReader environment Value :=
  fun {Γ op _} cert => name Γ op cert.inputs (rows.output (cert.row full).val)

theorem ordinary_rowReader {Γ : Context.{u}} {op : header.signature.Operation}
    {children : SignatureNestedInfinitary.Attempts Γ op} (cert : NodeCertificate environment children) :
    rowReader header environment full (fun Γ op _ cube => some (.core ((environment.result Γ op).read cube))) cert =
      SignatureCompleteTerms.ordinaryOutput environment full (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) cert := rfl

variable {printRoot}
  {binding : Binding (table := table) printRoot} {arguments : List Argument}
  {decoded : Operands (table.declare binding.root) .empty arguments}
  (call : Call header binding arguments decoded)
  {Γ : Context.{u}} (locals : List (Value Γ))
  (written : Slot call.selected.val → SignatureCompleteTerms.Raw (Registry))
  (name : ∀ (Γ : Context.{u}) (op : header.signature.Operation), Inputs Y op → Grade (Y := Y) header op → Option (Value Γ))

set_option hygiene false in
local notation "Source" => call.children written call.selected
set_option hygiene false in
local notation "Children" => fun slot => ((Reader) (rowReader header environment full name) Γ locals ((Source) slot)).bind Value.eraseCore

/-- The actual supplier sees the recursively checked sources. A model row can witness the guard
    condition, and the host's read determines exactly the inputs of the returned certificate. -/
theorem call_from_row
    (complete : supplier.Complete) (chosen : rows.Row call.selected.val)
    (gives : ∀ slot, ∃ value : Value Γ,
      (Reader) (rowReader header environment full name) Γ locals (written slot) = some value ∧
      ∃ core, value.eraseCore = some core ∧ (environment.host Γ).operand core (rows.input chosen slot)) :
    ∃ cert : NodeCertificate environment (Children),
      supplier.node Γ locals binding.head (Argument.tape arguments) call.selected (Source) (Children) = some cert ∧
      (∀ slot, cert.inputs slot = rows.input chosen slot) ∧
      rows.output (cert.row full).val = rows.output chosen ∧
      (Reader) (rowReader header environment full name) Γ locals (call.term written) =
        name Γ call.selected.val (fun slot => rows.input chosen slot) (rows.output chosen) := by
  let inputs : Inputs Y call.selected.val := fun slot => rows.input chosen slot
  have observed (slot : Slot call.selected.val) :
      ∃ core, (Children) slot = some core ∧ (environment.host Γ).operand core (inputs slot) := by
    obtain ⟨value, actual, core, erased, reads⟩ := gives slot
    exact ⟨core, Option.bind_eq_some_iff.mpr ⟨value,
      (congrArg ((Reader) (rowReader header environment full name) Γ locals) (call.children_at written slot)).trans actual, erased⟩, reads⟩
  have admissible : (domains.context call.selected.val).Valid rows inputs :=
    (domains.argument_fibres_iff_rows C rows full call.selected.val inputs).mpr ⟨chosen, fun _ => rfl⟩
  have ready := (certificate_iff environment full (Children)).mpr ⟨inputs, observed, admissible⟩
  have admitted := complete Γ locals binding.head (Argument.tape arguments) call.selected (Source) (Children) ready
  let cert := (supplier.node Γ locals binding.head (Argument.tape arguments) call.selected (Source) (Children)).get admitted
  have supplied : supplier.node Γ locals binding.head (Argument.tape arguments) call.selected (Source) (Children) = some cert :=
    (Option.some_get admitted).symm
  have sameInputs (slot : Slot call.selected.val) : cert.inputs slot = rows.input chosen slot := by
    obtain ⟨actualCore, actualRead, actual⟩ := cert.typed slot
    obtain ⟨expectedCore, expectedRead, expected⟩ := observed slot
    cases Option.some.inj (actualRead.symm.trans expectedRead)
    exact Option.some.inj (((environment.host Γ).read_exact actualCore _).mpr actual |>.symm.trans
      (((environment.host Γ).read_exact actualCore _).mpr expected))
  have sameCube := full.functional (cert.row full).val chosen fun slot => ((cert.row full).property slot).trans (sameInputs slot)
  refine ⟨cert, supplied, sameInputs, sameCube, ?_⟩
  rw [Call.term, SignatureCompleteTerms.elaborateWithOutput, call.selectedRead, Option.bind_some]
  change (supplier.node Γ locals binding.head (Argument.tape arguments) call.selected (Source) (Children)).bind
    (rowReader header environment full name) = _
  rw [supplied, Option.bind_some]
  change name Γ call.selected.val cert.inputs (rows.output (cert.row full).val) = _
  exact (congrArg (name Γ call.selected.val cert.inputs) sameCube).trans
    (congrArg (fun tuple : Inputs Y call.selected.val => name Γ call.selected.val tuple (rows.output chosen)) (funext sameInputs))

section Generated

variable (host : Host.{u}) (bindings : Nat → Nat → Option (Binding (table := table) printRoot))
  (admitted : Nat → Scope.{u} → Prop)

set_option hygiene false in
local notation "Output" => rowReader header environment full name
set_option hygiene false in
local notation "Dispatch" => dispatch header printRoot bindings
set_option hygiene false in
local notation "Lower" => lower header printRoot bindings

/-- The model interpretation of the written native spine produces a row. Its obligations are
    the original operand reads and the name of that row's output cube. -/
structure Receipt {depth : Nat} {source : RawTerm} (scope : Scope.{u})
    (selected : Located (bindings depth) source) (result : Value scope.total) where
  row : rows.Row (selected.checkedCall (header := header)).selected.val
  inputs : ∀ slot, ∃ value : Value scope.total,
    RawTerm.elaborate host scope ((selected.checkedCall (header := header)).source slot) = some value ∧
    ∃ core, value.eraseCore = some core ∧ (environment.host scope.total).operand core (rows.input row slot)
  named : name scope.total (selected.checkedCall (header := header)).selected.val
    (fun slot => rows.input row slot) (rows.output row) = some result

def Receipts : Prop :=
  ∀ depth (scope : Scope.{u}) (source : RawTerm) (selected : Located (bindings depth) source)
    (result : Value scope.total), admitted depth scope → locate (bindings depth) source = some selected →
    RawTerm.elaborate host scope source = some result →
    Nonempty (Receipt header environment name host bindings scope selected result)

/-- Discharge the selected-call case by recursively replaying the actual native operands. The
    supplier's returned certificate may select another row with the same tuple. -/
theorem selected_from_receipts (complete : supplier.Complete)
    (receipts : Receipts header environment name host bindings admitted) :
    SelectedRules host environment external full supplier (Output) (Dispatch) admitted := by
  intro depth scope source raw entered picked recursive result native
  obtain ⟨selected, exactSelection, rfl⟩ := dispatch_exact header printRoot bindings picked
  obtain ⟨model⟩ := receipts depth scope source selected result entered exactSelection native
  let call := selected.checkedCall (header := header)
  obtain ⟨_, _, _, _, read⟩ := call_from_row header environment external full supplier call scope.locals
    (fun slot => (Lower) depth (call.source slot)) name complete model.row (by
      intro slot
      obtain ⟨value, selectedValue, core, erased, actual⟩ := model.inputs slot
      have read := @recursive (call.source slot) (selected.operand_smaller (header := header) slot)
        depth scope entered value selectedValue
      exact ⟨value, read, core, erased, actual⟩)
  exact read.trans model.named

/-- Structural native replay using local primitive rules and a model interpretation of each
    actually selected constructor spine. -/
theorem elaborate_from_receipts (complete : supplier.Complete)
    (primitive : PrimitiveRules host environment external admitted)
    (receipts : Receipts header environment name host bindings admitted)
    (source : RawTerm) (depth : Nat) (scope : Scope.{u}) (entered : admitted depth scope) :
    Supplies (RawTerm.elaborate host scope source) ((Reader) (Output) scope.total scope.locals ((Lower) depth source)) :=
  elaborate_replays_with_proper host environment external full supplier (Output) (Dispatch) primitive
    (selected_from_receipts (printRoot := printRoot) header environment external full supplier name host bindings admitted complete receipts)
    source depth scope entered

variable {depth : Nat} {source : RawTerm} (scope : Scope.{u}) (selected : Located (bindings depth) source)

abbrev naming : Naming (header := header) (Y := Y) scope selected :=
  fun inputs cube native => name scope.total (selected.checkedCall (header := header)).selected.val inputs cube = some native

/-- The native root is interpreted by its individual cuts, and each original operand is observed
    at the slot computed by the selected branch. This data does not name the native result of the call. -/
structure LocalModel where
  tuple : Inputs Y (selected.checkedCall (header := header)).selected.val
  root : Modeled environment host scope selected (naming header name bindings scope selected)
  operands : NativeInputs environment host scope selected tuple

def ModelsAt : Prop :=
  ∀ depth (scope : Scope.{u}) (source : RawTerm) (selected : Located (bindings depth) source),
    admitted depth scope → locate (bindings depth) source = some selected →
    (RawTerm.elaborate host scope source).isSome →
    Nonempty (LocalModel header environment name host bindings scope selected)

/-- Recover a row and its output name by replaying the actual typed native cuts, before asking the
    guarded frontend for any certificate. -/
theorem receipts_of_models (models : ModelsAt header environment name host bindings admitted) :
    Receipts header environment name host bindings admitted := by
  intro depth scope source selected result entered located native
  obtain ⟨model⟩ := models depth scope source selected entered located (Option.isSome_of_eq_some native)
  have original := SignatureKaposiKovacsDeclarativeProvenance.elaborate_iff.mp native
  obtain ⟨row, agrees, named⟩ := Modeled.replays environment host scope selected
    (naming header name bindings scope selected) model.root original model.operands
  refine ⟨⟨row, ?_, ?_⟩⟩
  · intro slot
    obtain ⟨value, derived, core, erased, observed⟩ := model.operands slot
    exact ⟨value, SignatureKaposiKovacsDeclarativeProvenance.elaborate_iff.mpr derived, core, erased, (agrees slot).symm ▸ observed⟩
  · exact (congrArg (fun tuple : Inputs Y (selected.checkedCall (header := header)).selected.val =>
      name scope.total (selected.checkedCall (header := header)).selected.val tuple (rows.output row)) (funext agrees)).trans named

theorem elaborate_from_models (complete : supplier.Complete)
    (primitive : PrimitiveRules host environment external admitted)
    (models : ModelsAt header environment name host bindings admitted)
    (source : RawTerm) (depth : Nat) (scope : Scope.{u}) (entered : admitted depth scope) :
    Supplies (RawTerm.elaborate host scope source) ((Reader) (Output) scope.total scope.locals ((Lower) depth source)) :=
  elaborate_from_receipts (printRoot := printRoot) header environment external full supplier name host bindings admitted
    complete primitive (receipts_of_models header environment name host bindings admitted models) source depth scope entered

end Generated

end
end NatCubical.Glue.Sections.SignatureNativeCallRuntime
