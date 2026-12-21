import CubicalSignatureNativePrefixMemberJSource
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJ

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeJSource

open SignatureIdentityCompiler (Context Binder Arguments CodeIdentity MotiveJudgement Expr)
open SignatureSurface (Term LargePathAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readJ codeJ_replay)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (retaggedPath codePathArguments kernel_code_arguments)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact)
open SignatureBasedSourceReindex (memberCoordinates universeRead kernel_output kernel_member_chart)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {start motive method endpoint proof : RawTerm}

/-- Actual written universe elimination, with a native read of each
    proper child and the actual selected whole-code kernel call. -/
structure Elimination (host : Host.{u}) (scope : Scope.{u}) (start motive method endpoint proof : RawTerm) where
  first : Term scope.total russellUniverse.{u}
  startAt : RawTerm.code host scope start = some first
  call : JRead host scope (.code first) motive method endpoint proof

def readCodeJ (host : Host.{u}) (scope : Scope.{u}) (start motive method endpoint proof : RawTerm) :
    Option (Elimination host scope start motive method endpoint proof) := do
  let first ← (RawTerm.code host scope start).attach
  let call ← readJ host scope (.code first.val) motive method endpoint proof
  return ⟨first.val, first.property, call⟩

variable (found : Elimination host scope start motive method endpoint proof)

abbrev Elimination.output := Value.core found.call.result.output

theorem Elimination.checks :
    RawTerm.elaborate host scope (.codeJ start motive method endpoint proof) = some found.output :=
  codeJ_replay found.startAt found.call

theorem Elimination.replays : readCodeJ host scope start motive method endpoint proof = some found := by
  unfold readCodeJ
  rw [Option.attach_eq_some _ ⟨found.first, found.startAt⟩]
  change (readJ host scope (.code found.first) motive method endpoint proof).bind _ = _
  rw [found.call.replay]
  exact congrArg some (by cases found; rfl)

private theorem read_of_check (first : Term scope.total russellUniverse.{u}) {startAt : RawTerm.code host scope start = some first}
    {output : Synthesized scope.total}
    (checked : host.checkedJ (.code first) (fun binder => RawTerm.code host (scope.underMotive binder) motive)
      ((RawTerm.elaborate host scope method).bind Value.eraseCore)
      ((RawTerm.elaborate host scope endpoint).bind Value.eraseCore)
      ((RawTerm.elaborate host scope proof).bind Value.eraseCore) = some output) :
    ∃ found : Elimination host scope start motive method endpoint proof, found.call.result.output = output := by
  unfold Host.checkedJ at checked
  obtain ⟨⟨binder, inferred⟩, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨code, codeAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨methodValue, methodAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨⟨data, body, term⟩, prepared, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨reached, reachedAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨path, pathAt, applied⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨kernel, kernelAt, exactResult⟩ := Option.map_eq_some_iff.mp
    ((kernel_check_exact host.identity (.code first) inferred data body term reached path).trans applied)
  exact ⟨⟨first, startAt, ⟨binder, inferred, ⟨code, codeAt, methodValue, methodAt, data, body, term, prepared⟩,
    reached, reachedAt, path, pathAt, kernel, kernelAt⟩⟩, exactResult⟩

/-- Acceptance of the original universe-code J is precisely successful
    reconstruction of the genuine kernel read. -/
theorem codeJ_exact {value : Value scope.total} :
    RawTerm.elaborate host scope (.codeJ start motive method endpoint proof) = some value ↔
      ∃ found : Elimination host scope start motive method endpoint proof,
        readCodeJ host scope start motive method endpoint proof = some found ∧ found.output = value := by
  constructor
  · intro accepted
    rw [RawTerm.elaborate] at accepted
    obtain ⟨first, atFirst, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨result, atResult, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨actual, resultEq⟩ := read_of_check first (startAt := atFirst) atResult
    exact ⟨actual, actual.replays, congrArg Value.core resultEq⟩
  · rintro ⟨actual, _, rfl⟩
    exact actual.checks

namespace Elimination

abbrev binder := Binder.codes found.first.name

/-- The kernel read is indexed by the actual code binder inferred from the
    written start. -/
structure Fixed where
  premises : BasedRead host scope found.binder motive method
  result : KernelResult premises.data
  read : kernelCheck host.identity (.code found.first) rfl premises.data premises.body premises.converted
    found.call.endpoint found.call.proof = some result
  same : result.output = found.call.result.output

def fixed : Fixed found := by
  rcases found with ⟨first, atFirst, ⟨inferredBinder, inferred, premises, reached, atReached, path, atPath, result, read⟩⟩
  have same : Binder.codes first.name = inferredBinder := Option.some.inj inferred
  subst inferredBinder
  exact ⟨premises, result, read, rfl⟩

end Elimination

section Conversions

variable {Γ : Context.{u}} (host : SignatureSurface.Host.{u})
  (first : Term Γ russellUniverse.{u}) (endValue proofValue : Synthesized Γ)

/-- The large path keeps its original named line and both successful
    conversions at the actual source endpoints. -/
structure Selected where
  reached : Term Γ russellUniverse.{u}
  endExact : endValue = .code reached
  type : CodeIdentity Γ
  path : LargePathAt type
  proofExact : proofValue = .codePath type path
  lower : SignatureSurface.Host.RealizedConversion type.first first.name
  lowerRead : host.conversion type.first first.name = some lower
  upper : SignatureSurface.Host.RealizedConversion type.next reached.name
  upperRead : host.conversion type.next reached.name = some upper

namespace Selected

variable {host first endValue proofValue} (value : Selected host first endValue proofValue)

abbrev arguments := codePathArguments first value.reached value.type value.path value.lower.equal value.upper.equal

abbrev line := SignatureLexical.largeLine value.type value.path

theorem arguments_exact {data : MotiveJudgement (.codes first.name)} {body : Expr data.code} {method : Expr data.method}
    {result : KernelResult data}
    (read : kernelCheck host (.code first) rfl data body method endValue proofValue = some result) :
    result.arguments = value.arguments := by
  have operands : (endValue, proofValue) = (.code value.reached, .codePath value.type value.path) :=
    Prod.ext value.endExact value.proofExact
  have selected := congrArg (fun (operands : Synthesized Γ × Synthesized Γ) =>
    kernelCheck host (.code first) rfl data body method operands.1 operands.2) operands
  exact kernel_code_arguments host first value.reached value.type value.path data body method
    value.lowerRead value.upperRead (selected.symm.trans read)

private theorem whole_retag {type : CodeIdentity Γ} (path : LargePathAt type)
    {low high : Map Γ russellUniverse.{u}} (lowEq : type.first = low) (highEq : type.next = high) (point : Γ.At d) :
    ((codePathArguments (Term.named low) (Term.named high) type path lowEq highEq).identity.apply point).path.2 =
      (SignatureLexical.largeLine type path).value point := by
  cases type with
  | mk first next =>
    cases lowEq
    cases highEq
    rfl

/-- The converted simultaneous argument retains the original complete
    path read. Only the declared endpoints are retagged by conversion. -/
theorem arguments_whole {d : Nat} (point : Γ.At d) :
    (value.arguments.identity.apply point).path.2 = value.line.value point :=
  whole_retag value.path value.lower.equal value.upper.equal point

theorem left_face : value.line.endpoint false = first.name := value.lower.equal

theorem right_face : value.line.endpoint true = value.reached.name := value.upper.equal

end Selected

private theorem selected_of_kernel {data : MotiveJudgement (.codes first.name)} {body : Expr data.code} {method : Expr data.method}
    {result : KernelResult data}
    (read : kernelCheck host (.code first) rfl data body method endValue proofValue = some result) :
    Nonempty (Selected host first endValue proofValue) := by
  have applied : SignatureSurface.Binding.applyCode host first data body method endValue proofValue = some result.output :=
    (kernel_check_exact host (.code first) rfl data body method endValue proofValue).symm.trans
      (congrArg (Option.map KernelResult.output) read)
  cases endValue with
  | member _ _ | codePath _ _ => cases applied
  | code reached =>
    cases proofValue with
    | member _ _ | code _ => cases applied
    | codePath type path =>
      change ((host.conversion type.first first.name).bind fun low =>
        (host.conversion type.next reached.name).bind fun high => _) = some result.output at applied
      obtain ⟨low, lowAt, tail⟩ := Option.bind_eq_some_iff.mp applied
      obtain ⟨high, highAt, _⟩ := Option.bind_eq_some_iff.mp tail
      exact ⟨⟨reached, rfl, type, path, rfl, low, lowAt, high, highAt⟩⟩

end Conversions

namespace Elimination

def selected : Selected host.identity found.first found.call.endpoint found.call.proof :=
  Classical.choice (selected_of_kernel host.identity found.first found.call.endpoint found.call.proof found.fixed.read)

theorem selected_arguments : found.fixed.result.arguments = found.selected.arguments :=
  found.selected.arguments_exact found.fixed.read

theorem selected_path_checked :
    (RawTerm.elaborate host scope proof).bind Value.eraseCore = some (.codePath found.selected.type found.selected.path) :=
  found.call.proofAt.trans (congrArg some found.selected.proofExact)

theorem selected_endpoint_checked :
    (RawTerm.elaborate host scope endpoint).bind Value.eraseCore = some (.code found.selected.reached) :=
  found.call.endpointAt.trans (congrArg some found.selected.endExact)

theorem result_code : found.fixed.premises.data.atArguments found.fixed.result.arguments.identity =
    found.selected.arguments.identity.thenMap found.fixed.premises.code.name := by
  unfold MotiveJudgement.atArguments
  rw [found.selected_arguments, found.fixed.premises.code_exact]
  rfl

theorem result_observation : memberCoordinates found.call.result.output =
    some (found.fixed.premises.data.elimination found.selected.arguments |>.thenMap
      (universeRead found.fixed.premises.data.code)) := by
  rw [← found.fixed.same, kernel_output]
  have executes := congrArg (fun named => named.thenMap (universeRead found.fixed.premises.data.code))
    found.fixed.result.expression.compile.exactName
  have arguments := congrArg (fun args => (found.fixed.premises.data.elimination args).thenMap
    (universeRead found.fixed.premises.data.code)) found.selected_arguments
  exact congrArg some ((kernel_member_chart found.fixed.result).trans (executes.trans arguments))

end Elimination

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeJSource
