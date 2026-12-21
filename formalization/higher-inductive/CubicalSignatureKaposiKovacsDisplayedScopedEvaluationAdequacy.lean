import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback evaluateWith)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)

universe u

noncomputable section

private abbrev sameScopeAt {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} (reader : Reader host over) (depth : Nat) (source : RawTerm) :=
  let readBody : BodyReader host := fun opened raw => (evaluate depth opened raw).bind Readback.asCode
  evaluateWith reader.roots reader.codes reader.members (memberBetas reader readBody) source
    (memberCalls reader readBody) (scopedRules reader readBody)

private theorem source_size_pos (source : RawTerm) : 0 < sizeOf source := by
  cases source <;> simp only [RawTerm.variable.sizeOf_spec, RawTerm.positiveApply.sizeOf_spec, RawTerm.memberIdentity.sizeOf_spec,
      RawTerm.memberRefl.sizeOf_spec, RawTerm.memberJ.sizeOf_spec, RawTerm.memberBeta.sizeOf_spec,
      RawTerm.codeRefl.sizeOf_spec, RawTerm.codeJ.sizeOf_spec, RawTerm.codeBeta.sizeOf_spec,
      RawTerm.externalApply.sizeOf_spec, RawTerm.infinitaryApply.sizeOf_spec, RawTerm.infinitaryProduct.sizeOf_spec] <;> omega

section HookCongruence

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over) (lower upper : Nat) (motive : RawTerm)
  (bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
    (opened : Reader host openedOver),
    (evaluate lower opened motive).bind Readback.asCode = (evaluate upper opened motive).bind Readback.asCode)

include bodySame in
private theorem memberCalls_depth_congr {type point method endpoint proof : RawTerm}
    (domain : CheckedCode host over type) (selected : Reading host over point) (atRefl : Reading host over method)
    (atEndpoint : Unit → Option (Reading host over endpoint)) (atProof : Unit → Option (Reading host over proof)) :
    memberCalls reader (fun opened source => (evaluate lower opened source).bind Readback.asCode)
      domain selected atRefl motive atEndpoint atProof =
    memberCalls reader (fun opened source => (evaluate upper opened source).bind Readback.asCode)
      domain selected atRefl motive atEndpoint atProof := by
  unfold memberCalls
  simp only [Option.bind_eq_bind]
  apply Option.bind_congr
  intro point _
  rw [bodySame (reader.openMember domain point)]

include bodySame in
private theorem memberBetas_depth_congr {type point method : RawTerm}
    (domain : CheckedCode host over type) (selected : Reading host over point) (atRefl : Reading host over method) :
    memberBetas reader (fun opened source => (evaluate lower opened source).bind Readback.asCode)
      domain selected atRefl motive =
    memberBetas reader (fun opened source => (evaluate upper opened source).bind Readback.asCode)
      domain selected atRefl motive := by
  unfold memberBetas
  simp only [Option.bind_eq_bind]
  apply Option.bind_congr
  intro point _
  rw [bodySame (reader.openMember domain point)]

end HookCongruence

/-- Once the depth covers the written term, additional depth does not change
    any checked result. Ordinary operands keep the parent depth, while a
    motive or external product body at its opened scope uses the preceding depth. -/
theorem evaluate_adequate {host : Host.{u}} (source : RawTerm) :
    ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
      (reader : Reader host over) (low high : Nat), sizeOf source ≤ low → sizeOf source ≤ high →
      evaluate low reader source = evaluate high reader source := by
  induction source <;> intro scope P over reader low high adequateLow adequateHigh
  all_goals
    cases low <;> cases high <;>
      try first | exact (Nat.not_le_of_lt (source_size_pos _) adequateLow).elim
                | exact (Nat.not_le_of_lt (source_size_pos _) adequateHigh).elim
  all_goals simp only [RawTerm.variable.sizeOf_spec, RawTerm.positiveApply.sizeOf_spec, RawTerm.memberIdentity.sizeOf_spec,
      RawTerm.memberRefl.sizeOf_spec, RawTerm.memberJ.sizeOf_spec, RawTerm.memberBeta.sizeOf_spec,
      RawTerm.codeRefl.sizeOf_spec, RawTerm.codeJ.sizeOf_spec, RawTerm.codeBeta.sizeOf_spec,
      RawTerm.externalApply.sizeOf_spec, RawTerm.infinitaryApply.sizeOf_spec, RawTerm.infinitaryProduct.sizeOf_spec] at adequateLow adequateHigh
  all_goals simp only [evaluate, evaluateWith]
  all_goals try rfl
  case positiveApply.succ.succ =>
    rename_i function argument functionIH argumentIH lower upper
    have functionSame : sameScopeAt reader lower function = sameScopeAt reader upper function :=
      functionIH reader (lower+1) (upper+1) (by omega) (by omega)
    have argumentSame : sameScopeAt reader lower argument = sameScopeAt reader upper argument :=
      argumentIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at functionSame argumentSame
    rw [functionSame, argumentSame]
  case memberIdentity.succ.succ =>
    rename_i code first last codeIH firstIH lastIH lower upper
    have codeSame : sameScopeAt reader lower code = sameScopeAt reader upper code :=
      codeIH reader (lower+1) (upper+1) (by omega) (by omega)
    have firstSame : sameScopeAt reader lower first = sameScopeAt reader upper first :=
      firstIH reader (lower+1) (upper+1) (by omega) (by omega)
    have lastSame : sameScopeAt reader lower last = sameScopeAt reader upper last :=
      lastIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at codeSame firstSame lastSame
    rw [codeSame, firstSame, lastSame]
  case memberRefl.succ.succ =>
    rename_i code point codeIH pointIH lower upper
    have codeSame : sameScopeAt reader lower code = sameScopeAt reader upper code :=
      codeIH reader (lower+1) (upper+1) (by omega) (by omega)
    have pointSame : sameScopeAt reader lower point = sameScopeAt reader upper point :=
      pointIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at codeSame pointSame
    rw [codeSame, pointSame]
  case memberJ.succ.succ =>
    rename_i code point motive method endpoint proof codeIH pointIH motiveIH methodIH endpointIH proofIH lower upper
    have codeSame : sameScopeAt reader lower code = sameScopeAt reader upper code :=
      codeIH reader (lower+1) (upper+1) (by omega) (by omega)
    have pointSame : sameScopeAt reader lower point = sameScopeAt reader upper point :=
      pointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have methodSame : sameScopeAt reader lower method = sameScopeAt reader upper method :=
      methodIH reader (lower+1) (upper+1) (by omega) (by omega)
    have endpointSame : sameScopeAt reader lower endpoint = sameScopeAt reader upper endpoint :=
      endpointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have proofSame : sameScopeAt reader lower proof = sameScopeAt reader upper proof :=
      proofIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at codeSame pointSame methodSame endpointSame proofSame
    rw [codeSame, pointSame, methodSame, endpointSame, proofSame]
    have bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
        (opened : Reader host openedOver),
        (evaluate lower opened motive).bind Readback.asCode = (evaluate upper opened motive).bind Readback.asCode := by
      intro _ _ _ opened
      exact congrArg (fun outcome => outcome.bind Readback.asCode)
        (motiveIH opened lower upper (by omega) (by omega))
    simp only [memberCalls_depth_congr reader lower upper motive bodySame]
  case memberBeta.succ.succ =>
    rename_i code point motive method codeIH pointIH motiveIH methodIH lower upper
    have codeSame : sameScopeAt reader lower code = sameScopeAt reader upper code :=
      codeIH reader (lower+1) (upper+1) (by omega) (by omega)
    have pointSame : sameScopeAt reader lower point = sameScopeAt reader upper point :=
      pointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have methodSame : sameScopeAt reader lower method = sameScopeAt reader upper method :=
      methodIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at codeSame pointSame methodSame
    rw [codeSame, pointSame, methodSame]
    have bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
        (opened : Reader host openedOver),
        (evaluate lower opened motive).bind Readback.asCode = (evaluate upper opened motive).bind Readback.asCode := by
      intro _ _ _ opened
      exact congrArg (fun outcome => outcome.bind Readback.asCode)
        (motiveIH opened lower upper (by omega) (by omega))
    simp only [memberBetas_depth_congr reader lower upper motive bodySame]
  case codeJ.succ.succ =>
    rename_i point motive method endpoint proof pointIH motiveIH methodIH endpointIH proofIH lower upper
    have pointSame : sameScopeAt reader lower point = sameScopeAt reader upper point :=
      pointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have methodSame : sameScopeAt reader lower method = sameScopeAt reader upper method :=
      methodIH reader (lower+1) (upper+1) (by omega) (by omega)
    have endpointSame : sameScopeAt reader lower endpoint = sameScopeAt reader upper endpoint :=
      endpointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have proofSame : sameScopeAt reader lower proof = sameScopeAt reader upper proof :=
      proofIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at pointSame methodSame endpointSame proofSame
    rw [pointSame, methodSame, endpointSame, proofSame]
    have bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
        (opened : Reader host openedOver),
        (evaluate lower opened motive).bind Readback.asCode = (evaluate upper opened motive).bind Readback.asCode := by
      intro _ _ _ opened
      exact congrArg (fun outcome => outcome.bind Readback.asCode)
        (motiveIH opened lower upper (by omega) (by omega))
    simp only [scopedRules, universeRules, bodySame]
  case codeBeta.succ.succ =>
    rename_i point motive method pointIH motiveIH methodIH lower upper
    have pointSame : sameScopeAt reader lower point = sameScopeAt reader upper point :=
      pointIH reader (lower+1) (upper+1) (by omega) (by omega)
    have methodSame : sameScopeAt reader lower method = sameScopeAt reader upper method :=
      methodIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at pointSame methodSame
    rw [pointSame, methodSame]
    have bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
        (opened : Reader host openedOver),
        (evaluate lower opened motive).bind Readback.asCode = (evaluate upper opened motive).bind Readback.asCode := by
      intro _ _ _ opened
      exact congrArg (fun outcome => outcome.bind Readback.asCode)
        (motiveIH opened lower upper (by omega) (by omega))
    simp only [scopedRules, universeRules, bodySame]
  case externalApply.succ.succ =>
    rename_i function token functionIH lower upper
    have functionSame : sameScopeAt reader lower function = sameScopeAt reader upper function :=
      functionIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at functionSame
    rw [functionSame]
  case infinitaryProduct.succ.succ =>
    rename_i token body bodyIH lower upper
    have bodySame : ∀ {openedScope : Scope.{u}} {Q : Context.{u}} {openedOver : Map Q openedScope.total}
        (opened : Reader host openedOver),
        (evaluate lower opened body).bind Readback.asCode = (evaluate upper opened body).bind Readback.asCode := by
      intro _ _ _ opened
      exact congrArg (fun outcome => outcome.bind Readback.asCode)
        (bodyIH opened lower upper (by omega) (by omega))
    simp only [scopedRules, universeRules, readInfinitaryProduct]
    split
    · rfl
    · rename_i domain _
      rw [bodySame (reader.openExternal domain)]
  case infinitaryApply.succ.succ =>
    rename_i function token functionIH lower upper
    have functionSame : sameScopeAt reader lower function = sameScopeAt reader upper function :=
      functionIH reader (lower+1) (upper+1) (by omega) (by omega)
    simp only [sameScopeAt] at functionSame
    rw [functionSame]
    rfl

section Observations

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over) {source : RawTerm} {depth : Nat}
  (adequate : sizeOf source ≤ depth)

include adequate in
theorem readCode_at_size : readCode depth reader source = readCode (sizeOf source) reader source :=
  congrArg (fun data => data.bind Readback.asCode) (evaluate_adequate source reader depth (sizeOf source) adequate (Nat.le_refl _))

include adequate in
theorem readMember_at_size : readMember depth reader source = readMember (sizeOf source) reader source :=
  congrArg (fun data => data.bind Readback.asMember) (evaluate_adequate source reader depth (sizeOf source) adequate (Nat.le_refl _))

include adequate in
theorem readCodePath_at_size : readCodePath depth reader source = readCodePath (sizeOf source) reader source :=
  congrArg (fun data => (data.bind Readback.asCodePath).orElse (fun _ => reader.paths source))
    (evaluate_adequate source reader depth (sizeOf source) adequate (Nat.le_refl _))

end Observations

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation
