import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeJOperandReplay

open SignatureIdentityCompiler (Binder CodeIdentity MotiveJudgement Expr)
open SignatureSurface (LargePathAt Synthesized Term)
open SignatureSurface.Binding (binderView)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readJ readBased)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

/-- A prior reader has checked the original proof expression and kept
    its exact universe path, with both signed code names. -/
structure PathRead (host : Host.{u}) (scope : Scope.{u}) (proof : RawTerm) where
  type : CodeIdentity scope.total
  path : LargePathAt type
  checked : (RawTerm.elaborate host scope proof).bind Value.eraseCore = some (.codePath type path)

variable {host : Host.{u}} {scope : Scope.{u}} {proof : RawTerm} (path : PathRead host scope proof)

abbrev PathRead.value : Synthesized scope.total := .codePath path.type path.path

abbrev PathRead.line : NamedLine scope.total russellUniverse.{u} := SignatureLexical.largeLine path.type path.path

private def readWith {point : Synthesized scope.total} (motive method endpoint : RawTerm) :
    Option (JRead host scope point motive method endpoint proof) := do
  let binder ← binderView point
  let premises ← readBased host scope binder.val motive method
  let reached ← ((RawTerm.elaborate host scope endpoint).bind Value.eraseCore).attach
  let chosen ← (kernelCheck host.identity point binder.property premises.data premises.body premises.converted
    reached.val path.value).attach
  return ⟨binder.val, binder.property, premises, reached.val, reached.property, path.value, path.checked,
    chosen.val, chosen.property⟩

private theorem readWith_eq_readJ {point : Synthesized scope.total} (motive method endpoint : RawTerm) :
    readWith path (point := point) motive method endpoint = readJ host scope point motive method endpoint proof := by
  have attached := Option.attach_eq_some _ ⟨path.value, path.checked⟩
  simp only [readWith, readJ, Option.bind_eq_bind, attached, Option.bind_some]

/-- Supply the already checked proof to the real kernel, while reading
    the start, motive, method, and endpoint at their original scopes. -/
def readOnProof (start motive method endpoint : RawTerm) :
    Option (Elimination host scope start motive method endpoint proof) := do
  let first ← (RawTerm.code host scope start).attach
  let call ← readWith path (point := .code first.val) motive method endpoint
  return ⟨first.val, first.property, call⟩

theorem readOnProof_eq_readCodeJ (start motive method endpoint : RawTerm) :
    readOnProof path start motive method endpoint = readCodeJ host scope start motive method endpoint proof := by
  simp only [readOnProof, readCodeJ, readWith_eq_readJ]

set_option backward.isDefEq.respectTransparency false in
private theorem codeKernelAvailable (start endpoint : Term scope.total russellUniverse.{u})
    (motive : MotiveJudgement (.codes start.name)) (body : Expr motive.code) (method : Expr motive.method)
    (lower : host.identity.converts path.type.first start.name) (upper : host.identity.converts path.type.next endpoint.name) :
    (kernelCheck host.identity (.code start) rfl motive body method (.code endpoint) path.value).isSome := by
  obtain ⟨_, lowerRead⟩ := (host.identity.conversion_exists path.type.first start.name).mpr lower
  obtain ⟨_, upperRead⟩ := (host.identity.conversion_exists path.type.next endpoint.name).mpr upper
  have plain : ((kernelCheck host.identity (.code start) rfl motive body method (.code endpoint) path.value).map
      KernelResult.output).isSome := by
    rw [kernel_check_exact host.identity (.code start) rfl motive body method (.code endpoint) path.value]
    simp only [SignatureSurface.Binding.eliminate, SignatureSurface.Binding.applyCode,
      lowerRead, upperRead, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
  simpa only [Option.isSome_map] using plain

set_option backward.isDefEq.respectTransparency false in
/-- Proper-subterm readings and both signed conversions suffice to use
    the supplied whole code path in the original kernel. -/
theorem readOnProof_available {start motive method endpoint : RawTerm} {first last : Term scope.total russellUniverse.{u}}
    (checkedStart : RawTerm.code host scope start = some first)
    (checkedEnd : (RawTerm.elaborate host scope endpoint).bind Value.eraseCore = some (.code last))
    (based : BasedRead host scope (Binder.codes first.name) motive method)
    (lower : host.identity.converts path.type.first first.name) (upper : host.identity.converts path.type.next last.name) :
    (readOnProof path start motive method endpoint).isSome := by
  have kernel := codeKernelAvailable path first last based.data based.body based.converted lower upper
  obtain ⟨call, accepted⟩ := Option.isSome_iff_exists.mp kernel
  let read : JRead host scope (.code first) motive method endpoint proof :=
    ⟨Binder.codes first.name, rfl, based, .code last, checkedEnd, path.value, path.checked, call, accepted⟩
  simp only [readOnProof_eq_readCodeJ, readCodeJ, Option.attach_eq_some _ ⟨first, checkedStart⟩,
    Option.bind_eq_bind, Option.bind_some, read.replay, Option.pure_def, Option.isSome_some]

theorem proof_exact {start motive method endpoint : RawTerm}
    (found : Elimination host scope start motive method endpoint proof) : found.call.proof = path.value :=
  Option.some.inj (found.call.proofAt.symm.trans path.checked)

private def lineOf : Synthesized scope.total → Option (NamedLine scope.total russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

/-- The very same whole path enters the converted simultaneous
    argument of the ordinary kernel. -/
theorem selected_line {start motive method endpoint : RawTerm}
    (found : Elimination host scope start motive method endpoint proof) : found.selected.line = path.line := by
  have same := found.selected.proofExact.symm.trans (proof_exact path found)
  exact Option.some.inj (congrArg lineOf same)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeJOperandReplay
