import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeTorusCompositeSource.PrefixRead

open SignatureIdentityCompiler (Arguments MemberIdentity)
open SignatureSurface (SectionAt Synthesized)
open SignatureSurface.Binding (memberMeaning)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixMemberJSource (Elimination)
open SignatureBasedSourceReindex (memberCoordinates universeRead)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)
variable (converts : Reflexive host) (side : Bool)

abbrev loopIdentity := memberMeaning prefixRead.point prefixRead.point

/-- The simultaneous substitution for the chosen eliminating loop is
    formed directly from the original stored proof and its fixed point. -/
def writtenArguments : Arguments prefixRead.binder :=
  let meaning := prefixRead.loopIdentity
  let proof := cast (congrArg SectionAt meaning.code_decodes) (prefixRead.loop (!side))
  meaning.arguments proof.term.name proof.atParameter

variable (call : JRead host scope (prefixRead.center converts).start motive
  (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))))

abbrev original : Elimination host scope (.variable 3) (.variable 2) motive
    (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))) :=
  ⟨prefixRead.center converts, call⟩

/-- The selected native kernel argument is the full actual second
    loop, including its original complete cubical proof. -/
theorem original_arguments :
    (prefixRead.original converts side call).fixed.result.arguments = prefixRead.writtenArguments side := by
  let exactCall := prefixRead.original converts side call
  have endAt : call.endpoint = .member prefixRead.domain.name prefixRead.point :=
    Option.some.inj (call.endpointAt.symm.trans prefixRead.pointAt)
  have proofAt : call.proof = .member prefixRead.loopCode (prefixRead.loop (!side)) :=
    Option.some.inj (call.proofAt.symm.trans (prefixRead.loopAt (!side)))
  have found := exactCall.fixed.read
  change SignatureBasedJReplay.kernelCheck host.identity (prefixRead.center converts).start rfl
    exactCall.fixed.premises.data exactCall.fixed.premises.body exactCall.fixed.premises.converted
      call.endpoint call.proof = some exactCall.fixed.result at found
  rw [endAt, proofAt] at found
  exact SignatureBasedJReplay.kernel_member_arguments host.identity prefixRead.point exactCall.fixed.premises.data
    exactCall.fixed.premises.body exactCall.fixed.premises.converted prefixRead.point (prefixRead.loop (!side))
    prefixRead.point (member_reflexive converts prefixRead.point) (prefixRead.loop (!side))
    (member_reflexive converts (prefixRead.loop (!side))) found

theorem original_path {d : Nat} (parameter : scope.total.At d) :
    ((prefixRead.original converts side call).fixed.result.arguments.identity.apply parameter).path =
      (prefixRead.loopIdentity.proofDecode.apply ((prefixRead.loop (!side)).term.name.apply parameter)).2.value := by
  rw [prefixRead.original_arguments converts side call]
  exact (congrArg (fun map => (map.apply parameter).2.value)
    (prefixRead.loopIdentity.proof_decode_eq_member (prefixRead.loop (!side)))).symm

/-- The prepared reflexive method has exactly the observation of the
    original first loop at the same lexical parameter. -/
theorem original_method :
    let checked := (prefixRead.original converts side call).fixed.premises
    observeMember (prefixRead.loop side) = checked.data.method.thenMap (universeRead checked.data.code) := by
  let checked := (prefixRead.original converts side call).fixed.premises
  have same : checked.method = Synthesized.member prefixRead.loopCode (prefixRead.loop side) :=
    Option.some.inj (checked.methodAt.symm.trans (prefixRead.loopAt side))
  exact SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart checked same

theorem original_result :
    let checked := (prefixRead.original converts side call).fixed
    memberCoordinates call.result.output = some ((checked.premises.data.elimination (prefixRead.writtenArguments side)).thenMap
      (universeRead checked.premises.data.code)) := by
  let read := prefixRead.original converts side call
  exact read.result_observation.trans (congrArg (fun arguments =>
      some ((read.fixed.premises.data.elimination arguments).thenMap (universeRead read.fixed.premises.data.code)))
    (read.selected_arguments.symm.trans (prefixRead.original_arguments converts side call)))

end
end NatCubical.Glue.Sections.SignatureNativeTorusCompositeSource.PrefixRead
