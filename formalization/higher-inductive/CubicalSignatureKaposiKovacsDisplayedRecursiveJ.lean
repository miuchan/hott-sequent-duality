import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedDecodedSpineCore
import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity
import CubicalSignatureKaposiKovacsDisplayedSmallIdentityReflexivity
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ

open SignatureIdentityCompiler (Arguments Context)
open SignatureSurface (MemberAt Synthesized Term)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_reflexivity)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity (meaning nativeProof native_reads)
open SignatureKaposiKovacsDisplayedDerivedJ
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument (nativeIdentityArgument predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open BasedIdentity

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {rawCode rawPoint rawMethod : RawTerm} {index : Nat}
  (domain : CheckedCode host over rawCode)
  (point : LiftedMember over domain.code domain.witness host rawPoint)
  (resultCode : CheckedCode host over (.variable index))
  (method : LiftedMember over resultCode.code resultCode.witness host rawMethod)

abbrev selected := native domain point resultCode method

abbrev sourcePoint : Synthesized scope.total := .member domain.code.name point.member

abbrev originalArguments : Map (displayedPointed domain point).based (binder domain point).scope :=
  (displayedPointedMap domain point).basedMap.thenMap (relativePointedMap domain point).basedMap

abbrev parameterMap : Map (displayedPointed domain point).based P :=
  ⟨fun entry => entry.parameter, fun _ _ => rfl⟩

/-- A native kernel call and a displayed interpretation of its actual
argument substitution. The method is recovered from the accepted
field at the old code. -/
structure ConstantCall (rawEndpoint rawProof : RawTerm) where
  endpoint : Synthesized scope.total
  endpointRead : (RawTerm.elaborate host scope rawEndpoint).bind Value.eraseCore = some endpoint
  proof : Synthesized scope.total
  proofRead : (RawTerm.elaborate host scope rawProof).bind Value.eraseCore = some proof
  result : KernelResult (selected domain point resultCode method).reading.data
  accepted : kernelCheck host.identity (sourcePoint domain point) rfl
    (selected domain point resultCode method).reading.data (selected domain point resultCode method).reading.body
    (selected domain point resultCode method).reading.converted endpoint proof = some result
  argument : Map P (displayedPointed domain point).based
  parameter : argument.thenMap (parameterMap domain point) = Map.identityMap P
  reads : argument.thenMap (originalArguments domain point) = over.thenMap result.arguments.identity

namespace ConstantCall

variable {domain point resultCode method} {rawEndpoint rawProof : RawTerm}
  (call : ConstantCall domain point resultCode method rawEndpoint rawProof)

def jRead : JRead host scope (sourcePoint domain point) (.variable (index+2)) rawMethod rawEndpoint rawProof :=
  ⟨binder domain point, rfl, (selected domain point resultCode method).reading,
    call.endpoint, call.endpointRead, call.proof, call.proofRead, call.result, call.accepted⟩

def core : CoreRead host scope (.memberJ rawCode rawPoint (.variable (index+2)) rawMethod rawEndpoint rawProof) :=
  CoreRead.memberJ domain.checked point.reads call.jRead

theorem code_eq : call.core.code = resultCode.code.name := by
  change call.result.arguments.identity.thenMap (selected domain point resultCode method).reading.data.code = _
  rw [originalMotive_name domain point resultCode method (selected domain point resultCode method)]
  apply Map.equal_of_apply_eq
  intro d entry
  exact congrArg resultCode.code.name.apply (call.result.arguments.parameter_at entry)

def witness : CodeWitness (over.thenMap call.core.code) :=
  ⟨resultCode.witness.context, resultCode.witness.code, resultCode.witness.predicate,
    resultCode.witness.over.trans (congrArg over.thenMap call.code_eq.symm)⟩

private abbrev displayed := totalMotive domain point resultCode method (selected domain point resultCode method)

def output : Map P (displayed (domain := domain) (point := point) (resultCode := resultCode) (method := method)).total :=
  call.argument.thenMap (displayed (domain := domain) (point := point) (resultCode := resultCode) (method := method)).eliminateMap

private abbrev jointAt := call.output.thenMap
  (motivePredicate domain point resultCode method (selected domain point resultCode method)).family.projection

theorem output_native :
    (call.output.thenMap (eraseMotive domain point resultCode method (selected domain point resultCode method)).values.value).thenMap
        (relativeMotiveMap domain point resultCode method (selected domain point resultCode method)).values.value =
      over.thenMap call.result.expression.compile.code.execute := by
  let native := selected domain point resultCode method
  let relative := relativeMotiveMap domain point resultCode method native
  let erased := eraseMotive domain point resultCode method native
  apply Map.equal_of_apply_eq
  intro d entry
  have argument := congrArg (fun name => name.apply entry) call.reads
  exact (congrArg relative.values.value.apply (erased.eliminate (call.argument.apply entry))).trans
    ((relative.eliminate ((displayedPointedMap domain point).basedMap.apply (call.argument.apply entry))).trans
      ((congrArg (originalMotive domain point resultCode method native).eliminate argument).trans
        (congrArg (fun name => name.apply (over.apply entry)) call.result.expression.compile.exactName.symm)))

private theorem at_parameter : call.jointAt.thenMap
    (jointParameter domain point resultCode method (selected domain point resultCode method)) = Map.identityMap P := by
  apply Map.equal_of_apply_eq
  intro d entry
  let motive := displayed (domain := domain) (point := point) (resultCode := resultCode) (method := method)
  exact (congrArg PointedFamily.Based.parameter (motive.eliminate_at (call.argument.apply entry))).trans
    (congrArg (fun name => name.apply entry) call.parameter)

private theorem read_native_member : call.jointAt.thenMap
    (jointNativeMember domain point resultCode method (selected domain point resultCode method)) =
      (call.core.domain call.witness).universal := by
  let native := selected domain point resultCode method
  let decoded := Russell.decoded.reindexFamilyMap native.reading.data.code
  have reads : call.jointAt.thenMap (jointNativeMember domain point resultCode method native) =
      (over.thenMap call.result.expression.compile.code.execute).thenMap decoded.value :=
    congrArg (fun name => name.thenMap decoded.value) call.output_native
  have evaluates := CoreRead.j_member_evaluates call.jRead
  change call.core.member.term.name.thenMap _ = _ at evaluates
  have member : call.result.expression.compile.code.execute.thenMap decoded.value =
      call.core.member.term.name.thenMap (Russell.decoded.reindexFamilyMap call.core.code).value :=
    (congrArg (fun name => name.thenMap decoded.value) evaluates.symm).trans
      (congrArg call.core.member.term.name.thenMap (realizedMember_universal call.result.arguments.identity native.reading.data.code))
  exact reads.trans ((congrArg over.thenMap member).trans
    (congrArg (fun name => (over.thenMap name).thenMap (Russell.decoded.reindexFamilyMap call.core.code).value)
      (nativeIdentityArgument call.core.type call.core.member).symm))

private theorem predicate_code : call.jointAt.thenMap
    (motivePredicateCode domain point resultCode method (selected domain point resultCode method)) =
      (call.core.domain call.witness).codeAt := by
  let native := selected domain point resultCode method
  let parameter := jointParameter domain point resultCode method native
  let ordinary := jointNativeMember domain point resultCode method native
  let agrees := jointNativeMember_over domain point resultCode method native
  refine (resultCode.witness.apply_substitute call.jointAt parameter ordinary agrees).symm.trans ?_
  change resultCode.witness.apply (call.jointAt.thenMap parameter) (call.jointAt.thenMap ordinary) _ = _
  apply predicate_agreement _ _ _ _ _ _ _ call.read_native_member
  change PredicateAt.ofWitness resultCode.witness (call.jointAt.thenMap parameter) =
    PredicateAt.ofWitness call.witness (Map.identityMap P)
  rw [call.at_parameter]
  rfl

private def displayedSection : MemberAt (call.core.domain call.witness).codeAt :=
  call.predicate_code ▸ SignatureLexical.member call.jointAt
    (motivePredicateCode domain point resultCode method (selected domain point resultCode method)) call.output (fun _ => rfl)

/-- The original J value is a recursive decoded member at the old
chosen motive predicate, computed by displayed Kan elimination. -/
def reading : Reading host over (.memberJ rawCode rawPoint (.variable (index+2)) rawMethod rawEndpoint rawProof) :=
  call.core.withDisplay call.witness call.displayedSection.term.name
    (Map.equal_of_apply_eq fun entry => call.displayedSection.atParameter entry)

theorem reading_native : call.reading.lexical = .core (.member call.core.code call.core.member) := rfl

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (member_universe_chart transported_member_read) in
/-- The decoded displayed readback retains the value produced by the
chosen elimination in the joint motive. -/
theorem reading_displayed_value :
    call.reading.displayedMember.term.name.thenMap (Russell.decoded.reindexFamilyMap call.reading.displayedCode).value =
      call.output.thenMap
        (Russell.decoded.reindexFamilyMap (motivePredicateCode domain point resultCode method
          (selected domain point resultCode method))).value := by
  have read := member_universe_chart call.reading.parameter call.reading.domain.codeAt call.reading.displayed (fun _ => rfl)
  let motive := motivePredicateCode domain point resultCode method (selected domain point resultCode method)
  have restored := transported_member_read call.predicate_code
    (SignatureLexical.member call.jointAt motive call.output (fun _ => rfl))
  exact read.trans (restored.trans (member_universe_chart call.jointAt motive call.output (fun _ => rfl)))

theorem reading_predicate : call.reading.predicateAt = PredicateAt.ofWitness resultCode.witness (Map.identityMap P) := by
  change PredicateAt.ofWitness call.witness (call.displayedSection.term.name.thenMap
    (call.core.domain call.witness).family.projection) = _
  have projects : call.displayedSection.term.name.thenMap (call.core.domain call.witness).family.projection =
      Map.identityMap P := Map.equal_of_apply_eq fun entry => call.displayedSection.atParameter entry
  rw [projects]
  rfl

end ConstantCall

abbrev sourceReflexivity : Synthesized scope.total :=
  .member (meaning domain point).code (nativeProof domain point)

theorem sourceReflexivity_reads :
    (RawTerm.elaborate host scope (.memberRefl rawCode rawPoint)).bind Value.eraseCore =
      some (sourceReflexivity domain point) := by
  rw [native_reads domain point]
  rfl

abbrev reflexiveKernel := kernelCheck host.identity (sourcePoint domain point) rfl
    (selected domain point resultCode method).reading.data (selected domain point resultCode method).reading.body
    (selected domain point resultCode method).reading.converted (sourcePoint domain point) (sourceReflexivity domain point)

/-- Use the actual kernel substitution at a native reflexive proof.
The displayed argument is the corresponding displayed reflexivity,
while the returned eliminator still uses its chosen composition. -/
def ConstantCall.ofReflexivity
    (pointRead : (RawTerm.elaborate host scope rawPoint).bind Value.eraseCore = some (sourcePoint domain point))
    {result : KernelResult (selected domain point resultCode method).reading.data}
    (checked : reflexiveKernel domain point resultCode method = some result) :
    ConstantCall domain point resultCode method rawPoint (.memberRefl rawCode rawPoint) where
  endpoint := sourcePoint domain point
  endpointRead := pointRead
  proof := sourceReflexivity domain point
  proofRead := sourceReflexivity_reads domain point
  result := result
  accepted := checked
  argument := (displayedPointed domain point).reflexivity
  parameter := Map.equal_of_apply_eq fun _ => rfl
  reads := by
    have reflexive : result.arguments = Arguments.reflexivity (binder domain point) :=
      kernel_reflexivity host.identity (sourcePoint domain point) rfl
        (selected domain point resultCode method).reading.data (selected domain point resultCode method).reading.body
        (selected domain point resultCode method).reading.converted rfl checked
    rw [reflexive]
    apply Map.equal_of_apply_eq
    intro d entry
    exact (congrArg (relativePointedMap domain point).basedMap.apply ((displayedPointedMap domain point).refl entry)).trans
      ((relativePointedMap domain point).refl entry)

def readReflexiveCall : Option (ConstantCall domain point resultCode method rawPoint (.memberRefl rawCode rawPoint)) := by
  classical
  exact if read : (RawTerm.elaborate host scope rawPoint).bind Value.eraseCore = some (sourcePoint domain point) then
    (reflexiveKernel domain point resultCode method).attach.map fun checked =>
      ConstantCall.ofReflexivity domain point resultCode method read checked.property
  else none

theorem readReflexiveCall_ofKernel
    (pointRead : (RawTerm.elaborate host scope rawPoint).bind Value.eraseCore = some (sourcePoint domain point))
    {result : KernelResult (selected domain point resultCode method).reading.data}
    (checked : reflexiveKernel domain point resultCode method = some result) :
    readReflexiveCall domain point resultCode method =
      some (ConstantCall.ofReflexivity domain point resultCode method pointRead checked) := by
  unfold readReflexiveCall
  rw [dite_eq_left pointRead, Option.attach_eq_some _ ⟨result, checked⟩]
  rfl

def readReflexive : Option (Reading host over
    (.memberJ rawCode rawPoint (.variable (index+2)) rawMethod rawPoint (.memberRefl rawCode rawPoint))) :=
  (readReflexiveCall domain point resultCode method).map ConstantCall.reading

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ
