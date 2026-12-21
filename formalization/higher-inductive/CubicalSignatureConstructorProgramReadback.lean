import CubicalSignatureConstructorResultProgram
import CubicalSignatureCompleteTerms

namespace NatCubical.Glue.Sections.SignatureCompleteTerms

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context Expr)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment Environment ResultName)
open SignatureNestedInfinitary (Resolved NodeCertificate)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : Supplier registry environment Value) (adapter : Adapter Value)

set_option hygiene false in
local notation "checkTerm" => elaborate registry environment external full supplier adapter

set_option hygiene false in
local notation "checkCore" => fun Γ locals term => (checkTerm Γ locals term).bind adapter.eraseCore

variable {Γ : Context.{u}} {locals : List (Value Γ)}

/-- The actual source children, operation, and constructor certificate for
    a call with any of the retained slot families. -/
structure CallProgram (locals : List (Value Γ)) (head : Nat) (labels : List Nat)
    (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)
    (output : Value Γ) where
  selected : Resolved registry head labels
  headRead : registry.check head labels = some selected
  certificate : NodeCertificate environment (fun slot => checkCore Γ locals (operands selected slot))
  supplied : supplier.node Γ locals head labels selected (operands selected)
    (fun slot => checkCore Γ locals (operands selected slot)) = some certificate
  exactOutput : adapter.reflect (certificate.result full) = output

namespace CallProgram

variable {registry environment external full supplier adapter}
  {head : Nat} {labels : List Nat} {operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry}
  {output : Value Γ} (checked : CallProgram registry environment external full supplier adapter locals head labels operands output)

def expression : Expr (ResultName.outputName (checked.certificate.result full)) :=
  (environment.result Γ checked.selected.val).expression (records.output (checked.certificate.row full).val)

theorem expression_is_cut :
    ∃ headMap : Map (ResultName.cubeContext Γ (signature.lower.head checked.selected.val).cube)
        (ResultName.outputContext (checked.certificate.result full)),
      checked.expression.compile.code = .cut (.read headMap)
        (.read (ResultName.parameters (environment.result Γ checked.selected.val).parameterMap)) :=
  ResultName.expression_is_cut _ _

theorem core_equal {value : Synthesized Γ} (coreRead : adapter.eraseCore output = some value)
    (reflects : adapter.eraseCore (adapter.reflect (checked.certificate.result full)) = some (checked.certificate.result full)) :
    checked.certificate.result full = value :=
  Option.some.inj (reflects.symm.trans ((congrArg adapter.eraseCore checked.exactOutput).trans coreRead))

/-- Use the constructor cut at the exact core value read by a larger term. -/
def expression_atCore {value : Synthesized Γ} (coreRead : adapter.eraseCore output = some value)
    (reflects : adapter.eraseCore (adapter.reflect (checked.certificate.result full)) = some (checked.certificate.result full)) :
    Expr (ResultName.outputName value) :=
  cast (congrArg (fun core : Synthesized Γ => Expr (ResultName.outputName core)) (checked.core_equal coreRead reflects)) checked.expression

theorem expression_atCore_is_cut {value : Synthesized Γ} (coreRead : adapter.eraseCore output = some value)
    (reflects : adapter.eraseCore (adapter.reflect (checked.certificate.result full)) = some (checked.certificate.result full)) :
    ∃ headMap : Map (ResultName.cubeContext Γ (signature.lower.head checked.selected.val).cube) (ResultName.outputContext value),
      (checked.expression_atCore coreRead reflects).compile.code = .cut (.read headMap)
        (.read (ResultName.parameters (environment.result Γ checked.selected.val).parameterMap)) :=
  ResultName.expression_cut_transport _ _ (checked.core_equal coreRead reflects)

theorem operand_read (slot : Slot checked.selected.val) :
    ∃ core, checkCore Γ locals (operands checked.selected slot) = some core ∧
      (environment.host Γ).operand core (checked.certificate.inputs slot) :=
  checked.certificate.typed slot

include checked in
theorem replays : checkTerm Γ locals (.call head labels operands) = some output := by
  rw [elaborate_call, checked.headRead, Option.bind_some]
  dsimp only
  rw [checked.supplied]
  exact congrArg some checked.exactOutput

end CallProgram

/-- Extraction and replay retain the actual supplied constructor
    certificate and its explicit result cut, including arbitrary slot types. -/
theorem call_program_exact {head : Nat} {labels : List Nat}
    {operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry} {output : Value Γ} :
    checkTerm Γ locals (.call head labels operands) = some output ↔
      Nonempty (CallProgram registry environment external full supplier adapter locals head labels operands output) := by
  constructor
  · intro found
    rw [elaborate_call] at found
    obtain ⟨selected, headRead, continued⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨certificate, supplied, exactOutput⟩ := Option.map_eq_some_iff.mp continued
    exact ⟨⟨selected, headRead, certificate, supplied, exactOutput⟩⟩
  · rintro ⟨checked⟩
    exact checked.replays

section FiniteCall

variable (finite : Environment.{u,m} domains records)

/-- Finite calls preserve the checked layout as well as the actual row. -/
structure FiniteCallProgram (locals : List (Value Γ)) (head : Nat) (labels : List Nat) (count : Nat)
    (operands : Fin count → Raw registry) (output : Value Γ) where
  cores : Fin count → Synthesized Γ
  childRead : ∀ slot, checkCore Γ locals (operands slot) = some (cores slot)
  checked : Kernel.Checked registry domains records (finite.operands Γ) ⟨head, labels, count, cores⟩
  selected : Kernel.check registry domains records (finite.operands Γ) full ⟨head, labels, count, cores⟩ = some checked
  exactOutput : adapter.reflect ((finite.result Γ checked.operation).read (records.output checked.row)) = output

namespace FiniteCallProgram

variable {registry environment external full supplier adapter finite}
  {head count : Nat} {labels : List Nat} {operands : Fin count → Raw registry} {output : Value Γ}
  (accepted : FiniteCallProgram registry environment external full supplier adapter finite locals head labels count operands output)

abbrev nativeResult : Synthesized Γ :=
  (finite.result Γ accepted.checked.operation).read (records.output accepted.checked.row)

def expression : Expr (ResultName.outputName accepted.nativeResult) :=
  (finite.result Γ accepted.checked.operation).expression (records.output accepted.checked.row)

theorem expression_is_cut :
    ∃ headMap : Map (ResultName.cubeContext Γ (signature.lower.head accepted.checked.operation).cube)
        (ResultName.outputContext accepted.nativeResult),
      accepted.expression.compile.code = .cut (.read headMap)
        (.read (ResultName.parameters (finite.result Γ accepted.checked.operation).parameterMap)) :=
  ResultName.expression_is_cut _ _

end FiniteCallProgram

/-- The finite specialization uses precisely the constructor callback built
    from the finite kernel, which can be installed in the lexical host. -/
theorem finite_call_program_exact
    (compiler : environment.localCompiler.constructor Γ = SignatureUnifiedSurface.Environment.constructor registry domains records full finite)
    {head count : Nat} {labels : List Nat} {operands : Fin count → Raw registry} {output : Value Γ} :
    checkTerm Γ locals (.finiteCall head labels count operands) = some output ↔
      Nonempty (FiniteCallProgram registry environment external full supplier adapter finite locals head labels count operands output) := by
  rw [elaborate_finiteCall, compiler]
  unfold SignatureUnifiedSurface.Environment.constructor
  constructor
  · intro found
    obtain ⟨cores, children, continued⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨result, selection, outputRead⟩ := Option.map_eq_some_iff.mp continued
    obtain ⟨checked, selected, rfl⟩ := Option.map_eq_some_iff.mp selection
    exact ⟨⟨cores, (Finite.tables_eq_some _ _ _).mp children, checked, selected, outputRead⟩⟩
  · rintro ⟨accepted⟩
    exact Option.bind_eq_some_iff.mpr ⟨accepted.cores, (Finite.tables_eq_some _ _ _).mpr accepted.childRead,
      Option.map_eq_some_iff.mpr ⟨_, Option.map_eq_some_iff.mpr ⟨accepted.checked, accepted.selected, rfl⟩,
        accepted.exactOutput⟩⟩

end FiniteCall

end NatCubical.Glue.Sections.SignatureCompleteTerms
