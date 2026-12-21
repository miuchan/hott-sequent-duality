import CubicalSignatureFormedCodeArgumentsReplay
import CubicalSignatureFormedMemberArgumentsReplay

namespace NatCubical.Glue.Sections.SignatureFormedJKernelReplay

open SignatureIdentityCompiler (Binder Context Expr MotiveJudgement)
open SignatureSurface
open SignatureBasedJReplay (KernelResult kernelCheck)
open SignatureBasedSourceReindex (binderOf pointed)
open SignatureFormedValueReplay (CoreChart)
open SignatureNativeOccurrenceChecks (kernel_accepts_iff)
open SignatureMemberConversionReplay (ConversionReplay)
open ConstructorIdentityIntegration (NamedLine)
open BasedIdentity (PointedMap)
open SignatureFormedCodeArgumentsReplay
  (kernel_code_reads kernel_code_success kernel_code_arguments_along codePointed codePointed_cube codePointed_native)
open SignatureFormedMemberArgumentsReplay (kernel_member_recheck pointMap member_binder)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

private theorem at_selected_target {old : Binder Γ} {actual intended : Binder Δ}
    {change : Map Δ Γ} (base : PointedMap intended.pointed old.pointed change)
    (same : intended = actual) (expected : Map Δ old.scope)
    (host : Host.{u}) (start endpoint proof : Synthesized Δ)
    (native : Binding.fromPoint start = some actual) (selected : Binding.fromPoint start = some intended)
    (motive : MotiveJudgement intended) (body : Expr motive.code) (method : Expr motive.method)
    (recheck : ∀ (current : MotiveJudgement actual) (expression : Expr current.code) (branch : Expr current.method),
      ∃ result, kernelCheck host start native current expression branch endpoint proof = some result ∧
        result.arguments.identity.thenMap ((same ▸ base : PointedMap actual.pointed old.pointed change).basedMap) = expected) :
    ∃ result, kernelCheck host start selected motive body method endpoint proof = some result ∧
      result.arguments.identity.thenMap base.basedMap = expected := by
  cases same
  exact recheck motive body method

set_option maxHeartbeats 1000000 in
/-- Recheck either native J kernel using the three actual typed child
    comparisons. The simultaneous substitution agrees on the same
    canonical binder map used for the opened motive. -/
theorem kernel_recheck
    (source target : Host.{u}) (converts : ConversionReplay source target) (change : Map Δ Γ)
    {start endpoint proof : Synthesized Γ} {nextStart nextEndpoint nextProof : Synthesized Δ}
    (starts : CoreChart change start nextStart) (ends : CoreChart change endpoint nextEndpoint)
    (proofs : CoreChart change proof nextProof)
    {binder : Binder Γ} (bound : Binding.fromPoint start = some binder)
    (nextBound : Binding.fromPoint nextStart = some (binderOf change binder))
    (motive : MotiveJudgement binder) (body : Expr motive.code) (method : Expr motive.method)
    (nextMotive : MotiveJudgement (binderOf change binder))
    (nextBody : Expr nextMotive.code) (nextMethod : Expr nextMotive.method)
    {kernel : KernelResult motive}
    (checked : kernelCheck source start bound motive body method endpoint proof = some kernel) :
    ∃ result, kernelCheck target nextStart nextBound nextMotive nextBody nextMethod nextEndpoint nextProof = some result ∧
      result.arguments.identity.thenMap (pointed change binder).basedMap = change.thenMap kernel.arguments.identity := by
  have allowed := (kernel_accepts_iff source start bound motive body method endpoint proof).mp
    (Option.isSome_of_eq_some checked)
  cases starts with
  | @code point nextPoint namedStart =>
    have actualOld : Binder.codes point.name = binder := Option.some.inj bound
    subst binder
    cases ends with
    | @code endPoint shiftedEndpoint namedEnd =>
      cases proofs with
      | @line written shifted path nextPath lines =>
        let canonical := pointed change (Binder.codes point.name)
        have same : binderOf change (Binder.codes point.name) = Binder.codes nextPoint.name :=
          (Option.some.inj nextBound).symm
        apply at_selected_target canonical same (change.thenMap kernel.arguments.identity) target
          (.code nextPoint) (.code shiftedEndpoint) (.codePath shifted nextPath) rfl nextBound nextMotive nextBody nextMethod
        intro actualMotive actualBody actualMethod
        obtain ⟨lower, upper, lowerRead, upperRead, _, _⟩ :=
          kernel_code_reads source point endPoint motive body method path checked
        have nextLower : shifted.first = change.thenMap written.first :=
          congrArg (fun line : NamedLine Δ russellUniverse.{u} => line.endpoint false) lines
        have nextUpper : shifted.next = change.thenMap written.next :=
          congrArg (fun line : NamedLine Δ russellUniverse.{u} => line.endpoint true) lines
        have lowerValid := converts change nextLower namedStart
          ((source.conversion_exists _ _).mp ⟨lower, lowerRead⟩)
        have upperValid := converts change nextUpper namedEnd
          ((source.conversion_exists _ _).mp ⟨upper, upperRead⟩)
        obtain ⟨result, found⟩ := kernel_code_success target nextPoint shiftedEndpoint actualMotive actualBody actualMethod
          nextPath lowerValid upperValid
        refine ⟨result, found, ?_⟩
        have mapped : codePointed change namedStart =
            (same ▸ canonical : PointedMap (Binder.codes nextPoint.name).pointed (Binder.codes point.name).pointed change) :=
          codePointed_native change namedStart
        rw [← mapped]
        exact kernel_code_arguments_along change source target point endPoint nextPoint shiftedEndpoint
          motive body method actualMotive actualBody actualMethod path nextPath checked found lines
          (codePointed change namedStart) (codePointed_cube change namedStart)
      | code | member => cases allowed
    | member | line => cases allowed
  | @member oldCode nextCode point nextPoint startChart =>
    have actualOld : Binder.members oldCode point.term.name point.atParameter = binder := Option.some.inj bound
    subst binder
    cases ends with
    | @member endCode shiftedEndCode endPoint shiftedEndpoint endChart =>
      cases proofs with
      | @member proofCode shiftedProofCode path nextPath pathChart =>
        let canonical := pointed change (Binder.members oldCode point.term.name point.atParameter)
        have same : binderOf change (Binder.members oldCode point.term.name point.atParameter) =
            Binder.members nextCode nextPoint.term.name nextPoint.atParameter :=
          member_binder change startChart
        apply at_selected_target canonical same (change.thenMap kernel.arguments.identity) target
          (.member nextCode nextPoint) (.member shiftedEndCode shiftedEndpoint) (.member shiftedProofCode nextPath)
          rfl nextBound nextMotive nextBody nextMethod
        intro actualMotive actualBody actualMethod
        exact kernel_member_recheck change source target converts startChart endChart pathChart
          body method actualBody actualMethod checked
      | code | line => cases allowed
    | code | line => cases allowed
  | line _ => cases bound

end

end NatCubical.Glue.Sections.SignatureFormedJKernelReplay
