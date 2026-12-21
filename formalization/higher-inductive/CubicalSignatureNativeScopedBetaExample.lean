import CubicalSignatureNativeScopedBetaReader

namespace NatCubical.Glue.Sections.SignatureNativeScopedBetaExample

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeRecursiveReplayExample (host finish result resultCode sourceResult motive method based)
open SignatureNativePrefixRawCodeElimination (fixedSite fixedChart)
open SignatureNativeScopedBetaReader
  (ProofRead fixedProof fixedCode fixedMember fixedProof_code_replays fixedProof_member_replays read_replays)
open SignatureNativeInstalledDecodedSpines (ResultName nameAt nameAt_replays)

noncomputable section

private abbrev nativePrefix := Prefix.native finish.base
private abbrev site := fixedSite nativePrefix finish
private abbrev chart := fixedChart nativePrefix finish

private def codeCall : SignatureNativePrefixRawCodeElimination.Computation host finish result motive method :=
  ⟨resultCode, sourceResult, based⟩

/-- The accepted recursive example's literal beta syntax selects its
    checked compact proof at the evaluated native site. -/
theorem codeBeta_reads : fixedProof (host := host) site (.codeBeta result motive method) =
    some (fixedCode chart codeCall) :=
  fixedProof_code_replays chart codeCall

private theorem priorMethod : ∃ value : MemberAt resultCode.name,
    (RawTerm.elaborate host finish method).bind Value.eraseCore = some (.member resultCode.name value) :=
  ⟨_, rfl⟩

private theorem memberCall_exists : Nonempty
    (SignatureNativePrefixMemberJSource.Computation host finish result method (.variable 4) method) := by
  obtain ⟨methodValue, methodAt⟩ := priorMethod
  have converts : host.identity.converts resultCode.name resultCode.name := rfl
  obtain ⟨point, chosen⟩ := (SignatureSurface.Host.member_exists (expected := resultCode.name) host.identity methodValue).mpr converts
  have pointAt : (RawTerm.elaborate host finish method).bind (host.atMember resultCode) = some point := by
    change ((RawTerm.elaborate host finish method).bind fun value => value.eraseCore.bind fun
      | .member _ sectionValue => host.identity.member (expected := resultCode.name) sectionValue
      | _ => none) = some point
    rw [← Option.bind_assoc, methodAt, Option.bind_some]
    exact chosen
  let center : SignatureNativePrefixMemberJSource.Center host finish result method := ⟨resultCode, sourceResult, point, pointAt⟩
  let binder := center.binder
  obtain ⟨body, checked, name⟩ := (ScopeWeakening.motive finish binder).variable_code sourceResult
  have sourceAt : RawTerm.code host (finish.underMotive binder) (.variable 4) = some body := checked
  have reflexive : binder.refl.thenMap body.name = resultCode.name :=
    (congrArg binder.refl.thenMap name).trans (Map.equal_of_apply_eq fun _ => rfl)
  obtain ⟨⟨data, formed, converted⟩, selected⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder body (.member resultCode.name methodValue)).mpr reflexive.symm
  let based : BasedRead host finish binder (.variable 4) method :=
    ⟨body, sourceAt, .member resultCode.name methodValue, methodAt, data, formed, converted, selected⟩
  exact ⟨⟨center, based⟩⟩

private def memberCall := Classical.choice memberCall_exists

/-- The fixed reader also checks a genuine member beta with the original
    reached endpoint, the shifted motive code and the original method. -/
theorem memberBeta_reads : fixedProof (host := host) site (.memberBeta result method (.variable 4) method) =
    some (fixedMember chart memberCall) :=
  fixedProof_member_replays chart memberCall

/-- Supply the actual kernel classifier as an available earlier code
    in the seeded caller. Its lookup leaves the written beta operands at
    their original literal addresses. -/
private def namedScope : Scope.{0} :=
  { finish with locals := finish.locals ++ [.core (.code (Term.named codeCall.code))] }

private def namedBased : BasedRead host namedScope (Binder.codes resultCode.name) motive method :=
  ⟨based.code, based.codeAt, based.method, based.methodAt, based.data, based.body, based.converted, based.prepared⟩

private def namedCall : SignatureNativePrefixRawCodeElimination.Computation host namedScope result motive method :=
  ⟨resultCode, sourceResult, namedBased⟩

private def betaName : ResultName host namedScope namedCall.code :=
  ⟨.variable 3, Term.named codeCall.code, rfl, rfl⟩

/-- The scoped beta reader returns a named member at its original raw
    source, after the caller's stored result code is checked by address. -/
theorem named_beta_reads :
    SignatureNativeScopedBetaReader.read (site := fixedSite nativePrefix namedScope)
      (nameAt host namedScope (.variable 3)) (.codeBeta result motive method) =
      some ((fixedCode (fixedChart nativePrefix namedScope) namedCall).named betaName) :=
  read_replays _ _ (fixedProof_code_replays (fixedChart nativePrefix namedScope) namedCall) betaName (nameAt_replays betaName)

end
end NatCubical.Glue.Sections.SignatureNativeScopedBetaExample
