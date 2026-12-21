import CubicalSignatureConstructorProgramReadback
import CubicalSignatureBasedProgramReplacement

namespace NatCubical.Glue.Sections.SignatureBasedJReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context Expr MotiveJudgement)
open SignatureSurface
open SignatureUnifiedSurface (InfinitaryEnvironment ResultName)
open SignatureNestedInfinitary (Resolved)
open SignatureCompleteTerms (Raw Adapter Supplier CallProgram call_program_exact)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : LedgerIteration.FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : Supplier registry environment Value} {adapter : Adapter Value}
  {Γ : Context.{u}} {locals : List (Value Γ)}

theorem InputsWithOutput.prepared_code {reader : SignatureCompleteTerms.OutputReader environment Value}
    {point motive method : Raw registry}
    (inputs : InputsWithOutput registry environment external full supplier adapter reader Γ locals point motive method) :
    inputs.motiveJudgement.code = inputs.type.name := by
  have prepared := inputs.preparedRead
  unfold Binding.motive at prepared
  cases kind : inputs.methodValue with
  | code _ => simp only [kind] at prepared; cases prepared
  | codePath _ _ => simp only [kind] at prepared; cases prepared
  | member code member =>
    simp only [kind, Option.bind_eq_bind] at prepared
    obtain ⟨method, _, exact⟩ := Option.bind_eq_some_iff.mp prepared
    exact (congrArg (fun selected : (data : MotiveJudgement inputs.binder) × (Expr data.code × Expr data.method) =>
      selected.1.code) (Option.some.inj exact)).symm

theorem Inputs.prepared_code {point motive method : Raw registry}
    (inputs : Inputs registry environment external full supplier adapter Γ locals point motive method) :
    inputs.motiveJudgement.code = inputs.type.name :=
  InputsWithOutput.prepared_code inputs

namespace CheckedJ

variable {point method endpoint proof : Raw registry} {head : Nat} {labels : List Nat}
  {operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry} {output : Value Γ}
  (accepted : CheckedJ registry environment external full supplier adapter locals point
    (.call head labels operands) method endpoint proof output)

/-- A constructor in the actual opened motive contributes its own
    contextual cut. The motive annotation and retained row come from
    the same checked source call. -/
theorem constructor_motive_program
    (reflects : ∀ {Λ : Context.{u}} (value : Synthesized Λ), adapter.eraseCore (adapter.reflect value) = some value) :
    ∃ (localValue : Value accepted.inputs.binder.scope)
      (source : CallProgram registry environment external full supplier adapter
        (adapter.extendBinder accepted.inputs.binder locals) head labels operands localValue)
      (program : Expr accepted.inputs.motiveJudgement.code)
      (headMap : Map (ResultName.cubeContext accepted.inputs.binder.scope
        (signature.lower.head source.selected.val).cube) russellUniverse.{u}),
      program.compile.code = .cut (.read headMap)
        (.read (ResultName.parameters (environment.result accepted.inputs.binder.scope source.selected.val).parameterMap)) := by
  obtain ⟨localValue, elaborated, erased⟩ := Option.bind_eq_some_iff.mp accepted.inputs.motiveRead
  obtain ⟨source⟩ := (call_program_exact registry environment external full supplier adapter).mp elaborated
  have reflected := reflects (source.certificate.result full)
  let program : Expr accepted.inputs.type.name := source.expression_atCore erased reflected
  obtain ⟨headMap, shape⟩ := source.expression_atCore_is_cut erased reflected
  have convert {Λ : Context.{u}} {given expected : Map Λ russellUniverse.{u}}
      (equal : given = expected) (body : Expr given) :
      (cast (congrArg (fun name : Map Λ russellUniverse.{u} => Expr name) equal) body).compile.code = body.compile.code := by
    cases equal
    rfl
  let aligned := accepted.inputs.prepared_code.symm
  exact ⟨localValue, source, cast (congrArg (fun name : Map accepted.inputs.binder.scope russellUniverse.{u} => Expr name)
    aligned) program, headMap, (convert aligned program).trans shape⟩

end CheckedJ
end NatCubical.Glue.Sections.SignatureBasedJReplay
