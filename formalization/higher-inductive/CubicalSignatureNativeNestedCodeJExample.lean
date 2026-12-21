import CubicalSignatureNativeNestedCodeJLexicalReplay
import CubicalSignatureNativeInstalledCodePathSpineExample

namespace NatCubical.Glue.Sections.SignatureNativeNestedCodeJExample

open SignatureIdentityCompiler (Context Binder MotiveJudgement)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExternalKernelExample (host)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixCodeJOperandReplay (PathRead readOnProof_available readOnProof_eq_readCodeJ selected_line)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativeNestedCodeJLexicalReplay (MethodSelection nestedMethod outputAt)
open SignatureNativeInstalledCodePathSpineExample (writtenJ shiftedProof compiled_j)

noncomputable section

def written : RawTerm := .codeJ (.variable 2) (.variable 4) writtenJ (.variable 2) shiftedProof

variable {scope : Scope.{0}}
  (inner : Elimination host scope (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof)

private abbrev binder := Binder.codes inner.first.name

private abbrev premises := inner.fixed.premises

private theorem motive_name : (premises inner).data.code = (binder inner).forget.thenMap inner.first.name := by
  obtain ⟨found, atMotive, names⟩ := (ScopeWeakening.motive scope (binder inner)).variable_code inner.startAt
  have same : (premises inner).code = found := Option.some.inj
    ((premises inner).codeAt.symm.trans atMotive)
  exact (premises inner).code_exact.trans ((congrArg Term.name same).trans names)

private theorem method_type : jCode inner = (premises inner).data.atArguments (binder inner).refl := by
  let current := binder inner
  let chosen := inner.fixed.result.arguments
  have result : (chosen.identity.thenMap current.forget) = Map.identityMap scope.total :=
    Map.equal_of_apply_eq chosen.parameter_at
  have reflexive : (current.refl.thenMap current.forget) = Map.identityMap scope.total :=
    Map.equal_of_apply_eq current.refl_over
  change (chosen.identity.thenMap (premises inner).data.code) = current.refl.thenMap (premises inner).data.code
  rw [motive_name]
  exact congrArg (fun map => map.thenMap inner.first.name) (result.trans reflexive.symm)

private theorem prepares : Nonempty (BasedRead host scope (binder inner) (.variable 4) writtenJ) := by
  let data := premises inner
  have names : host.identity.converts (jCode inner) ((binder inner).refl.thenMap data.code.name) := by
    have same := method_type inner
    change jCode inner = (binder inner).refl.thenMap data.data.code at same
    exact same.trans (congrArg (binder inner).refl.thenMap data.code_exact)
  have prepares : ∃ ready, SignatureSurface.Binding.motive host.identity (binder inner) data.code
      (.member (jCode inner) (jMember inner)) = some ready :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder inner) data.code _).mpr names
  obtain ⟨⟨motive, body, method⟩, selected⟩ := prepares
  exact ⟨⟨data.code, data.codeAt, _, outputAt inner, motive, body, method, selected⟩⟩

private def proofRead : PathRead host scope shiftedProof :=
  ⟨inner.selected.type, inner.selected.path, inner.selected_path_checked⟩

/-- The later raw elimination uses the earlier J as its actual method.
    The original kernel prepares that member and accepts the same whole proof. -/
theorem outer_available : ∃ outer : Elimination host scope (.variable 2) (.variable 4) writtenJ (.variable 2) shiftedProof,
    readCodeJ host scope (.variable 2) (.variable 4) writtenJ (.variable 2) shiftedProof = some outer ∧
    RawTerm.elaborate host scope written = some outer.output ∧
    MethodSelection outer.fixed.premises (jMember inner) ∧ outer.selected.line = inner.selected.line := by
  let path := proofRead inner
  obtain ⟨based⟩ := prepares inner
  have checked := readOnProof_available path inner.startAt inner.selected_endpoint_checked based
    inner.selected.lower.equal inner.selected.upper.equal
  rw [readOnProof_eq_readCodeJ] at checked
  obtain ⟨outer, atOuter⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨outer, atOuter, outer.checks, nestedMethod inner outer, selected_line path outer⟩

/-- The nested check has a concrete witness from the ordinary compiled
    function and method point in the installed-code-path example. -/
theorem compiled_nested (converts : ConversionReplay host.identity host.identity)
    (applications : ApplicationReads host host (fun {_ _} _ => True)) :
    ∃ (scope : Scope.{0})
      (inner : Elimination host scope (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof)
      (outer : Elimination host scope (.variable 2) (.variable 4) writtenJ (.variable 2) shiftedProof),
      RawTerm.elaborate host scope written = some outer.output ∧
        MethodSelection outer.fixed.premises (jMember inner) ∧ outer.selected.line = inner.selected.line := by
  obtain ⟨_, inner, _, _, _, _⟩ := compiled_j converts applications
  obtain ⟨outer, _, checked, selected, proof⟩ := outer_available inner
  exact ⟨_, inner, outer, checked, selected, proof⟩

end
end NatCubical.Glue.Sections.SignatureNativeNestedCodeJExample
