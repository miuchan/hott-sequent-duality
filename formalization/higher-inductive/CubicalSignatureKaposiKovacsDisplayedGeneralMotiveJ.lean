import CubicalSignatureKaposiKovacsDisplayedGeneralMotive
import CubicalSignatureKaposiKovacsDisplayedRecursiveJArguments

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_member_arguments kernel_check_exact)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal)
open SignatureKaposiKovacsDisplayedProofMotive (opened displayedOpening eraseOpening)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates universalBody apply_universal_body evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedRecursiveArgument (nativeIdentityArgument tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveJ (argumentCode liftedArgument liftedArgument_native)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource bodySource methodSource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  (body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) bodySource)
  (method : Reading host over methodSource)

namespace Checked

variable {domain point body method} (selected : Checked domain point body method)

/-- A successful kernel call at the actual written arguments, paired
with the corresponding whole displayed substitution. -/
structure JCall (endpointSource proofSource : RawTerm) where
  endpoint : Synthesized scope.total
  endpointRead : (RawTerm.elaborate host scope endpointSource).bind Value.eraseCore = some endpoint
  proof : Synthesized scope.total
  proofRead : (RawTerm.elaborate host scope proofSource).bind Value.eraseCore = some proof
  result : KernelResult selected.native.data
  accepted : kernelCheck host.identity (.member domain.code.name point.member) rfl
    selected.native.data selected.native.body selected.native.converted endpoint proof = some result
  argument : Map P (displayedOpening domain point)
  reads : argument.thenMap (eraseOpening domain point) = over.thenMap result.arguments.identity

namespace JCall

variable {selected} {endpointSource proofSource : RawTerm} (call : JCall selected endpointSource proofSource)

def kernel : JRead host scope (.member domain.code.name point.member) bodySource methodSource endpointSource proofSource :=
  ⟨binder domain point, rfl, selected.native, call.endpoint, call.endpointRead, call.proof, call.proofRead,
    call.result, call.accepted⟩

def core : CoreRead host scope (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource) :=
  CoreRead.memberJ domain.checked point.reads call.kernel

abbrev output := selected.eliminate call.argument
private abbrev jointAt := call.output.thenMap selected.displayed.family.family.projection

theorem output_native :
    (call.output.thenMap selected.displayed.motiveProjection.values.value).thenMap
      (relativeMotiveMap domain point selected.native).values.value =
      over.thenMap call.result.expression.compile.code.execute :=
  (selected.eliminate_projects call.argument).trans
    ((congrArg (fun map => map.thenMap (originalMotive domain point selected.native).eliminateMap) call.reads).trans
      (congrArg over.thenMap call.result.expression.compile.exactName.symm))

abbrev atResult := call.argument.thenMap (shownCode domain point body)

theorem result_code :
    call.atResult.thenMap (universalPredicates.{u}).family.projection = over.thenMap call.core.code :=
  (congrArg call.argument.thenMap body.witness.over).trans
    ((congrArg (fun map => map.thenMap body.code.name) call.reads).trans
      (congrArg (fun name => over.thenMap (call.result.arguments.identity.thenMap name))
        (original_code domain point body selected.native).symm))

/-- Recover the body predicate at the full simultaneous substitution.
This predicate may vary with both the endpoint and the proof. -/
def witness : CodeWitness (over.thenMap call.core.code) :=
  abstractWitness _ (universalBody _ call.atResult call.result_code)

private theorem result_predicate :
    call.jointAt.thenMap (endpointPredicate domain point body selected.native) = call.atResult :=
  Map.equal_of_apply_eq fun entry =>
    congrArg (shownCode domain point body).apply (selected.displayed.totalMotive.eliminate_at (call.argument.apply entry))

private theorem native_read :
    call.jointAt.thenMap (originalMember domain point selected.native) = (call.core.domain call.witness).universal := by
  let code := selected.native.data.code
  let decoded := (Russell.decoded.reindexFamilyMap code).value
  have output := congrArg (fun name => name.thenMap decoded) call.output_native
  have evaluates := CoreRead.j_member_evaluates call.kernel
  change call.core.member.term.name.thenMap _ = _ at evaluates
  have member : call.result.expression.compile.code.execute.thenMap decoded =
      call.core.member.term.name.thenMap (Russell.decoded.reindexFamilyMap call.core.code).value :=
    (congrArg (fun name => name.thenMap decoded) evaluates.symm).trans
      (congrArg call.core.member.term.name.thenMap (realizedMember_universal call.result.arguments.identity code))
  exact output.trans ((congrArg over.thenMap member).trans
    (congrArg (fun name => (over.thenMap name).thenMap (Russell.decoded.reindexFamilyMap call.core.code).value)
      (nativeIdentityArgument call.core.type call.core.member).symm))

private theorem display_code :
    call.jointAt.thenMap (predicateCode domain point body selected.native) = (call.core.domain call.witness).codeAt := by
  let actual := over.thenMap call.core.code
  let site := call.core.domain call.witness
  let evaluates := apply_universal_body actual call.atResult call.result_code (Map.identityMap P)
    site.universal site.universal_over
  have compares := evaluate_universal_agrees call.result_predicate call.native_read
    (congrArg call.jointAt.thenMap (evaluation_fits domain point body selected.native))
    (site.universal_over.trans call.result_code.symm)
  exact compares.trans evaluates.symm

private def resultSection : MemberAt (call.core.domain call.witness).codeAt :=
  call.display_code ▸ SignatureLexical.member call.jointAt (predicateCode domain point body selected.native)
    call.output (fun _ => rfl)

/-- Keep the actual raw J derivation and its displayed eliminated
value at an arbitrary checked opened motive. -/
def reading : Reading host over (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource) :=
  call.core.withDisplay call.witness call.resultSection.term.name
    (Map.equal_of_apply_eq fun entry => call.resultSection.atParameter entry)

theorem reading_native : call.reading.lexical = .core (.member call.core.code call.core.member) := rfl

theorem reading_displayed_code :
    call.reading.displayedCode = call.jointAt.thenMap (predicateCode domain point body selected.native) := by
  let site := call.core.domain call.witness
  have projects : call.resultSection.term.name.thenMap site.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq fun entry => call.resultSection.atParameter entry
  exact (congrArg (fun parameter => parameter.thenMap site.codeAt) projects).trans call.display_code.symm

end JCall

private theorem operand_converted {type written : RawTerm} (desired : CheckedCode host over type)
    (read : Reading host over written) (lifted : LiftedMember over desired.code desired.witness host written) :
    host.identity.member read.ordinaryMember = some lifted.member := by
  have accepted := lifted.reads
  unfold Host.atMember at accepted
  rw [read.checked, Option.bind_some, read.erases] at accepted
  exact accepted

variable {endpointSource proofSource : RawTerm}
  (endpointRead : Reading host over endpointSource) (proofRead : Reading host over proofSource)

/-- Compute the actual endpoint and proof lifts before dispatching the
ordinary kernel. Their native projection identifies the exact kernel
substitution. -/
def readJCall : Option (JCall selected endpointSource proofSource) := do
  let reached ← tryLiftAtCompatible domain endpointRead
  let annotation := argumentCode domain point reached
  let path ← tryLiftAtCompatible annotation proofRead
  let prepared := selected.native
  let endpoint := Synthesized.member endpointRead.ordinaryCode endpointRead.ordinaryMember
  let proof := Synthesized.member proofRead.ordinaryCode proofRead.ordinaryMember
  let checked ← (kernelCheck host.identity (.member domain.code.name point.member) rfl
    prepared.data prepared.body prepared.converted endpoint proof).attach
  let native := kernel_member_arguments host.identity point.member prepared.data prepared.body prepared.converted
    endpointRead.ordinaryMember proofRead.ordinaryMember reached.member (operand_converted domain endpointRead reached)
    path.member (operand_converted annotation proofRead path) checked.property
  return ⟨endpoint, Option.bind_eq_some_iff.mpr ⟨_, endpointRead.checked, endpointRead.erases⟩,
    proof, Option.bind_eq_some_iff.mpr ⟨_, proofRead.checked, proofRead.erases⟩, checked.val, checked.property,
    liftedArgument domain point reached path, (liftedArgument_native domain point reached path).trans
      (congrArg (fun substitution => over.thenMap substitution.identity) native.symm)⟩

def readJ : Option (Reading host over (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource)) :=
  (selected.readJCall endpointRead proofRead).map JCall.reading

/-- The properly lifted arguments suffice for full J acceptance,
including acceptance of its original ordinary kernel. -/
theorem read_j_accepts
    {reached : LiftedMember over domain.code domain.witness host endpointSource}
    (endpointFound : tryLiftAtCompatible domain endpointRead = some reached)
    {path : LiftedMember over (argumentCode domain point reached).code
      (argumentCode domain point reached).witness host proofSource}
    (proofFound : tryLiftAtCompatible (argumentCode domain point reached) proofRead = some path) :
    (selected.readJ endpointRead proofRead).isSome := by
  let prepared := selected.native
  let endpoint := Synthesized.member endpointRead.ordinaryCode endpointRead.ordinaryMember
  let proof := Synthesized.member proofRead.ordinaryCode proofRead.ordinaryMember
  let native := kernelCheck host.identity (.member domain.code.name point.member) rfl
    prepared.data prepared.body prepared.converted endpoint proof
  have reachedByHost := operand_converted domain endpointRead reached
  have proofByHost := operand_converted (argumentCode domain point reached) proofRead path
  have nativeAccepts : native.isSome := by
    have maps : native.map KernelResult.output =
        SignatureSurface.Binding.eliminate host.identity (.member domain.code.name point.member) (binder domain point) rfl
          prepared.data prepared.body prepared.converted endpoint proof :=
      kernel_check_exact host.identity (.member domain.code.name point.member) (binder := binder domain point) rfl
        prepared.data prepared.body prepared.converted endpoint proof
    rw [← Option.isSome_map (f := KernelResult.output), maps]
    change (SignatureSurface.Binding.applyMember host.identity point.member
      prepared.data prepared.body prepared.converted endpoint proof).isSome
    simp only [endpoint, proof, SignatureSurface.Binding.applyMember, Option.bind_eq_bind, reachedByHost, Option.bind_some]
    rw (config := { transparency := .default }) [proofByHost]
    rfl
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp nativeAccepts
  simp only [readJ, Option.isSome_map, readJCall, Option.bind_eq_bind, endpointFound, Option.bind_some, proofFound]
  rw [Option.attach_eq_some native ⟨result, found⟩]
  rfl

end Checked

variable {endpointSource proofSource : RawTerm}
  (endpointRead : Reading host over endpointSource) (proofRead : Reading host over proofSource)

/-- Use the ordinary checked body and actual method, independently
of the shape of their raw syntax. -/
def readJ : Option (Reading host over (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource)) :=
  (check domain point body method).bind fun selected => selected.readJ endpointRead proofRead

theorem read_j_replays (selected : Checked domain point body method) :
    readJ domain point body method endpointRead proofRead = selected.readJ endpointRead proofRead := by
  unfold readJ
  rw [selected.replay, Option.bind_some]

theorem read_j_checks {value : Reading host over (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource)}
    (_found : readJ domain point body method endpointRead proofRead = some value) :
    RawTerm.elaborate host scope (.memberJ domainSource pointSource bodySource methodSource endpointSource proofSource) =
      some value.lexical :=
  value.checked

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralMotive
