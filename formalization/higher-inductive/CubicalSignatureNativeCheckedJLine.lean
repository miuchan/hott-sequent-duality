import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativeCheckedJLine

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder MotiveJudgement)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureBasedJReplay (KernelResult)
open SignatureBasedSourceReindex (universeRead kernelMember kernel_output kernel_member_chart)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

namespace Kernel

variable {Γ : SignatureIdentityCompiler.Context.{u}} {binder : Binder Γ}
  {data : MotiveJudgement binder} (result : KernelResult data)

private abbrev decoder (_ : KernelResult data) := Russell.decoded.reindexFamilyMap data.code

private theorem decoder_preserves :
    (decoder result).Preserves data.family.kan Russell.decodedKan :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_preserves data.code

/-- The original motive at the simultaneous endpoint and proof selected by the kernel. -/
abbrev emittedCode := data.atArguments result.arguments.identity

abbrev emitted := kernelMember result

abbrev methodName (_ : KernelResult data) : Map Γ Russell.decoded.total := data.method.thenMap (universeRead data.code)

private abbrev nativeBox {d : Nat} (parameter : Γ.At d) :=
  data.decoded.motive.box (result.arguments.identity.apply parameter)

/-- The actual native box in the universal decoding, with all outer dimensions. -/
def box {d : Nat} (parameter : Γ.At d) := (decoder result).mapBox (nativeBox result parameter)

def fill {d : Nat} (parameter : Γ.At d) : Russell.decoded.total.At (d+1) :=
  (decoder result).value.apply (data.decoded.motive.filler (result.arguments.identity.apply parameter))

theorem fill_exact {d : Nat} (parameter : Γ.At d) :
    fill result parameter = Russell.decodedKan.cchmFilling.fill (box result parameter) (Extent.empty_allowed d) :=
  FamilyMap.Preserves.filling (decoder result) (decoder_preserves result)
    (fun _ => ⟨.literal 0 false, rfl⟩) (nativeBox result parameter) (Extent.empty_allowed d)

theorem fill_natural {d e : Nat} (parameter : Γ.At d) (sub : CubeSub d e) :
    Russell.decoded.total.restrict (fill result parameter) sub.lift = fill result (Γ.restrict parameter sub) :=
  ((decoder result).value.natural _ sub.lift).trans
    (congrArg (decoder result).value.apply
      ((data.decoded.motive.filler_natural (result.arguments.identity.apply parameter) sub).trans
        (congrArg data.decoded.motive.filler (result.arguments.identity.natural parameter sub))))

theorem fill_code {d : Nat} (parameter : Γ.At d) :
    Russell.decoded.projection.apply (fill result parameter) =
      data.code.apply (binder.pointed.contraction (result.arguments.identity.apply parameter)) :=
  ((decoder result).over _).trans (congrArg data.code.apply (data.decoded.motive.filler_at _))

theorem fill_lower {d : Nat} (parameter : Γ.At d) :
    Russell.decoded.total.restrict (fill result parameter) (CubeSub.close false) =
      (methodName result).apply parameter :=
  (congrArg (fun value => Russell.decoded.total.restrict value (CubeSub.close false))
    (fill_exact result parameter)).trans
    ((Russell.decodedKan.cchmFilling.lower _ _).trans
      (congrArg (methodName result).apply (result.arguments.parameter_at parameter)))

theorem fill_upper {d : Nat} (parameter : Γ.At d) :
    Russell.decoded.total.restrict (fill result parameter) (CubeSub.close true) =
      (observeMember (emitted result)).apply parameter := by
  refine ((decoder result).value.natural _ (CubeSub.close true)).trans ?_
  refine (congrArg (decoder result).value.apply (data.decoded.motive.kan.cchmFilling.upper _ _)).trans ?_
  exact congrArg (fun map => map.apply parameter)
    ((kernel_member_chart result).trans
      (congrArg (fun map => map.thenMap (universeRead data.code)) result.expression.compile.exactName)).symm

/-- The whole cubical filler of the checked J, with the prepared method and
    the actual ordinary member emitted by the unmodified kernel as endpoints. -/
def line : NamedLine Γ Russell.decoded.total where
  value := fill result
  natural := fill_natural result
  endpoint side := if side then observeMember (emitted result) else methodName result
  end_at parameter side := by
    cases side
    · exact fill_lower result parameter
    · exact fill_upper result parameter

/-- The complete line of motive codes in the original lexical scope. -/
abbrev codeLine : NamedLine Γ russellUniverse.{u} := (line result).map Russell.decoded.projection

theorem lower_code : (codeLine result).endpoint false = data.atArguments binder.refl := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact ((decoder result).over (data.method.apply parameter)).trans
    (congrArg data.code.apply (data.method_at parameter))

theorem upper_code : (codeLine result).endpoint true = emittedCode result := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact ((Russell.decoded.reindexFamilyMap (emittedCode result)).over
    ((emitted result).term.name.apply parameter)).trans
    (congrArg (emittedCode result).apply ((emitted result).atParameter parameter))

end Kernel

private structure Inputs (host : Host.{u}) (scope : Scope.{u}) where
  binder : Binder scope.total
  motive : RawTerm
  method : RawTerm
  prepared : BasedRead host scope binder motive method
  result : KernelResult prepared.data

/-- A trace can only come from the original checker for its written J root. -/
inductive Read (host : Host.{u}) (scope : Scope.{u}) : RawTerm → Type (u + 2) where
  | ofMember {domain point motive method endpoint proof : RawTerm} :
      SignatureNativePrefixMemberJSource.Elimination host scope domain point motive method endpoint proof →
      Read host scope (.memberJ domain point motive method endpoint proof)
  | ofCode {start motive method endpoint proof : RawTerm} :
      SignatureNativePrefixCodeJSource.Elimination host scope start motive method endpoint proof →
      Read host scope (.codeJ start motive method endpoint proof)

namespace Read

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}

private def inputs : Read host scope source → Inputs host scope
  | .ofMember found => ⟨_, _, _, found.call.premises, found.call.result⟩
  | .ofCode found => ⟨_, _, _, found.call.premises, found.call.result⟩

variable (trace : Read host scope source)

abbrev binder := trace.inputs.binder
abbrev method := trace.inputs.method
abbrev prepared := trace.inputs.prepared
abbrev result := trace.inputs.result

theorem accepted : RawTerm.elaborate host scope source = some (.core trace.result.output) := by
  cases trace with
  | ofMember found => exact found.checks
  | ofCode found => exact found.checks

abbrev line := Kernel.line trace.result
abbrev codeLine := Kernel.codeLine trace.result

theorem method_read {name : Map scope.total russellUniverse.{u}} {member : MemberAt name}
    (observed : trace.prepared.method = .member name member) :
    trace.line.endpoint false = observeMember member :=
  (SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart trace.prepared observed).symm

theorem method_checked :
    ∃ (name : Map scope.total russellUniverse.{u}) (member : MemberAt name),
      (RawTerm.elaborate host scope trace.method).bind Value.eraseCore = some (.member name member) ∧
      name = trace.binder.refl.thenMap trace.prepared.code.name ∧
      trace.line.endpoint false = observeMember member := by
  have compatible := (SignatureSurface.Binding.motive_succeeds host.identity trace.binder
    trace.prepared.code trace.prepared.method).mp ⟨_, trace.prepared.prepared⟩
  cases observed : trace.prepared.method with
  | code _ => rw [observed] at compatible; exact False.elim compatible
  | codePath _ _ => rw [observed] at compatible; exact False.elim compatible
  | member name member =>
    rw [observed] at compatible
    exact ⟨name, member, trace.prepared.methodAt.trans (congrArg some observed),
      host.identity.sound compatible, trace.method_read observed⟩

theorem whole_code {d : Nat} (parameter : scope.total.At d) : trace.codeLine.value parameter =
    trace.prepared.code.name.apply (trace.binder.pointed.contraction (trace.result.arguments.identity.apply parameter)) :=
  (Kernel.fill_code trace.result parameter).trans (congrArg
    (fun name => name.apply (trace.binder.pointed.contraction (trace.result.arguments.identity.apply parameter)))
    trace.prepared.code_exact)

theorem result_read : RawTerm.elaborate host scope source =
    some (.core (.member (Kernel.emittedCode trace.result) (Kernel.emitted trace.result))) :=
  trace.accepted.trans (congrArg (fun value => some (Value.core value)) (kernel_output trace.result))

end Read

/-- Reuse the original proper-child checkers for both forms of written J. -/
def read (host : Host.{u}) (scope : Scope.{u}) : (source : RawTerm) → Option (Read host scope source)
  | .memberJ domain point motive method endpoint proof =>
    (SignatureNativePrefixMemberJSource.readMemberJ host scope domain point motive method endpoint proof).map Read.ofMember
  | .codeJ start motive method endpoint proof =>
    (SignatureNativePrefixCodeJSource.readCodeJ host scope start motive method endpoint proof).map Read.ofCode
  | _ => none

theorem member_read_iff {host : Host.{u}} {scope : Scope.{u}} {domain point motive method endpoint proof : RawTerm}
    {value : Value scope.total} :
    RawTerm.elaborate host scope (.memberJ domain point motive method endpoint proof) = some value ↔
      ∃ trace, read host scope (.memberJ domain point motive method endpoint proof) = some trace ∧
        .core trace.result.output = value := by
  constructor
  · intro accepted
    obtain ⟨found, reads, same⟩ := SignatureNativePrefixMemberJSource.memberJ_exact.mp accepted
    exact ⟨Read.ofMember found, congrArg (Option.map Read.ofMember) reads, same⟩
  · rintro ⟨trace, _, rfl⟩
    exact trace.accepted

theorem code_read_iff {host : Host.{u}} {scope : Scope.{u}} {start motive method endpoint proof : RawTerm}
    {value : Value scope.total} :
    RawTerm.elaborate host scope (.codeJ start motive method endpoint proof) = some value ↔
      ∃ trace, read host scope (.codeJ start motive method endpoint proof) = some trace ∧
        .core trace.result.output = value := by
  constructor
  · intro accepted
    obtain ⟨found, reads, same⟩ := SignatureNativePrefixCodeJSource.codeJ_exact.mp accepted
    exact ⟨Read.ofCode found, congrArg (Option.map Read.ofCode) reads, same⟩
  · rintro ⟨trace, _, rfl⟩
    exact trace.accepted

end
end NatCubical.Glue.Sections.SignatureNativeCheckedJLine
