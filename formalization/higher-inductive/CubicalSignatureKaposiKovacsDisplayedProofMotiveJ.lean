import CubicalSignatureKaposiKovacsDisplayedProofMotiveDriver
import CubicalSignatureKaposiKovacsDisplayedUniversalWitness
import CubicalSignatureKaposiKovacsDisplayedRecursiveJArguments

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_member_arguments kernel_check_exact)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember identity)
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointedMap relativePointedMap realizedMember_universal)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedVaryingJ
  (universalPredicates evaluateUniversal universalBody apply_universal_body evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedRecursiveArgument (nativeIdentityArgument tryLiftAtCompatible)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {slot : Nat}
  (branch : Branch host (opened domain point) (firstApplication slot) code)
  (conversion : host.identity.converts (proofCode domain point) branch.target)
  (companion : Branch host scope (.positiveApply (.variable slot) pointSource) code)
  (reflexivityConversion : host.identity.converts (identity domain point point).code companion.target)
  (shown : ApplicationDisplay domain point branch conversion)
  (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion)
  {methodSource : RawTerm}
  (method : LiftedMember over (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).code
    (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).witness host methodSource)
  (verified : Native domain point branch conversion companion reflexivityConversion alignment
    (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment) method)

set_option hygiene false in
local notation "DisplayedResultMotive" =>
  totalMotive domain point branch conversion companion reflexivityConversion shown alignment method verified
set_option hygiene false in
local notation "ResultPredicate" =>
  motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method verified
set_option hygiene false in
local notation "ResultPredicateCode" =>
  motivePredicateCode domain point branch conversion companion reflexivityConversion shown alignment method verified
set_option hygiene false in
local notation "ResultEndpointPredicate" =>
  endpointPredicate domain point branch conversion companion reflexivityConversion shown alignment method verified
set_option hygiene false in
local notation "ResultNativeMember" =>
  nativeMember domain point branch conversion companion reflexivityConversion shown alignment method verified

/-- The native kernel call and the full displayed substitution for the
same endpoint and proof. The result and its displayed predicate are
computed from this substitution. -/
structure JCall (endpointSource proofSource : RawTerm) where
  endpoint : Synthesized scope.total
  endpointRead : (RawTerm.elaborate host scope endpointSource).bind Value.eraseCore = some endpoint
  proof : Synthesized scope.total
  proofRead : (RawTerm.elaborate host scope proofSource).bind Value.eraseCore = some proof
  result : KernelResult verified.reading.data
  accepted : kernelCheck host.identity (.member domain.code.name point.member) rfl
    verified.reading.data verified.reading.body verified.reading.converted endpoint proof = some result
  argument : Map P (displayedOpening domain point)
  reads : argument.thenMap (eraseOpening domain point) = over.thenMap result.arguments.identity

namespace JCall

variable {domain point branch conversion companion reflexivityConversion shown alignment method verified}
  {endpointSource proofSource : RawTerm}
  (call : JCall domain point branch conversion companion reflexivityConversion shown alignment method verified
    endpointSource proofSource)

def kernelRead : JRead host scope (.member domain.code.name point.member)
    (motiveSource slot) methodSource endpointSource proofSource :=
  ⟨binder domain point, rfl, verified.reading, call.endpoint, call.endpointRead, call.proof, call.proofRead,
    call.result, call.accepted⟩

def core : CoreRead host scope (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource) :=
  CoreRead.memberJ domain.checked point.reads call.kernelRead

/-- The normal displayed eliminator, applied at the checked full
substitution. Its output is obtained from the chosen Kan operations. -/
def output : Map P (DisplayedResultMotive).total :=
  call.argument.thenMap (DisplayedResultMotive).eliminateMap

private abbrev atJoint := call.output.thenMap (ResultPredicate).family.projection

theorem output_native :
    (call.output.thenMap (eraseMotive domain point branch conversion companion reflexivityConversion
      shown alignment method verified).values.value).thenMap
        (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method verified).values.value =
      over.thenMap call.result.expression.compile.code.execute := by
  let relative := relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method verified
  let displayed := eraseMotive domain point branch conversion companion reflexivityConversion shown alignment method verified
  let original := originalMotive domain point branch conversion companion reflexivityConversion shown alignment method verified
  apply Map.equal_of_apply_eq
  intro d entry
  have argument := congrArg (fun name => name.apply entry) call.reads
  exact (congrArg relative.values.value.apply (displayed.eliminate (call.argument.apply entry))).trans
    ((relative.eliminate ((displayedPointedMap domain point).basedMap.apply (call.argument.apply entry))).trans
      ((congrArg original.eliminate argument).trans
        (congrArg (fun name => name.apply (over.apply entry)) call.result.expression.compile.exactName.symm)))

abbrev resultPredicate := call.argument.thenMap shown.application

theorem result_predicate_name :
    call.resultPredicate.thenMap (universalPredicates.{u}).family.projection = over.thenMap call.core.code := by
  let native := (branch.app (checkedProof domain point branch conversion)).name
  have codeSeen : verified.reading.data.code = native :=
    verified.reading.code_exact.trans (congrArg Term.name verified.motive_exact)
  exact (congrArg call.argument.thenMap shown.projects).trans
    ((congrArg (fun map => map.thenMap native) call.reads).trans
      (congrArg (fun name => over.thenMap (call.result.arguments.identity.thenMap name)) codeSeen.symm))

/-- Retain the actual predicate at the full opened substitution as a
small witness that can be evaluated at any member of the result. -/
def witness : CodeWitness (over.thenMap call.core.code) :=
  abstractWitness _ (universalBody _ call.resultPredicate call.result_predicate_name)

private theorem selected_predicate :
    call.atJoint.thenMap ResultEndpointPredicate = call.resultPredicate := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact congrArg shown.application.apply ((DisplayedResultMotive).eliminate_at (call.argument.apply entry))

private theorem selected_native_member :
    call.atJoint.thenMap ResultNativeMember = (call.core.domain call.witness).universal := by
  let decoded := (Russell.decoded.reindexFamilyMap verified.reading.data.code).value
  have computes : call.atJoint.thenMap ResultNativeMember =
      (over.thenMap call.result.expression.compile.code.execute).thenMap decoded :=
    congrArg (fun name => name.thenMap decoded) call.output_native
  have evaluates := CoreRead.j_member_evaluates call.kernelRead
  change call.core.member.term.name.thenMap _ = _ at evaluates
  have member : call.result.expression.compile.code.execute.thenMap decoded =
      call.core.member.term.name.thenMap (Russell.decoded.reindexFamilyMap call.core.code).value :=
    (congrArg (fun name => name.thenMap decoded) evaluates.symm).trans
      (congrArg call.core.member.term.name.thenMap (realizedMember_universal call.result.arguments.identity verified.reading.data.code))
  exact computes.trans ((congrArg over.thenMap member).trans
    (congrArg (fun name => (over.thenMap name).thenMap (Russell.decoded.reindexFamilyMap call.core.code).value)
      (nativeIdentityArgument call.core.type call.core.member).symm))

private theorem computed_code :
    call.atJoint.thenMap ResultPredicateCode = (call.core.domain call.witness).codeAt := by
  let actual := over.thenMap call.core.code
  let member := (call.core.domain call.witness).universal
  let fits := (call.core.domain call.witness).universal_over
  let evaluates := apply_universal_body actual call.resultPredicate call.result_predicate_name (Map.identityMap P) member fits
  have prepared := evaluate_universal_agrees call.selected_predicate call.selected_native_member
    (congrArg call.atJoint.thenMap (endpoint_member_agrees domain point branch conversion companion reflexivityConversion shown alignment method verified))
    (fits.trans call.result_predicate_name.symm)
  exact prepared.trans evaluates.symm

private def displayedSection : MemberAt (call.core.domain call.witness).codeAt :=
  call.computed_code ▸ SignatureLexical.member call.atJoint ResultPredicateCode call.output (fun _ => rfl)

/-- A proof-dependent J is a checked native member with the displayed
value computed at the actual lifted endpoint and proof. -/
def reading : Reading host over (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource) :=
  call.core.withDisplay call.witness call.displayedSection.term.name
    (Map.equal_of_apply_eq fun entry => call.displayedSection.atParameter entry)

theorem reading_native : call.reading.lexical = .core (.member call.core.code call.core.member) := rfl

theorem reading_displayed_code :
    call.reading.displayedCode = call.output.thenMap ((ResultPredicate).family.projection.thenMap ResultPredicateCode) := by
  let target := call.core.domain call.witness
  have projects : call.displayedSection.term.name.thenMap target.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq fun entry => call.displayedSection.atParameter entry
  exact (congrArg (fun site => site.thenMap target.codeAt) projects).trans call.computed_code.symm

theorem reading_checks :
    RawTerm.elaborate host scope (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource) =
      some call.reading.lexical :=
  call.reading.checked

end JCall

section ReadArguments

open SignatureKaposiKovacsDisplayedRecursiveJ
  (argumentCode liftedArgument liftedArgument_native)

private theorem operand_converted {type written : RawTerm} (desired : CheckedCode host over type)
    (read : Reading host over written) (lifted : LiftedMember over desired.code desired.witness host written) :
    host.identity.member read.ordinaryMember = some lifted.member := by
  have accepted := lifted.reads
  unfold Host.atMember at accepted
  rw [read.checked, Option.bind_some, read.erases] at accepted
  exact accepted

variable {endpointSource proofSource : RawTerm}
  (endpointRead : Reading host over endpointSource) (proofRead : Reading host over proofSource)

/-- Compute the displayed based argument from two recursively checked
operands. The whole path sent to the displayed eliminator is the
one selected by the actual native kernel. -/
def readLiftedJCall : Option (JCall domain point branch conversion companion reflexivityConversion
    shown alignment method verified endpointSource proofSource) := do
  let reached ← tryLiftAtCompatible domain endpointRead
  let annotation := argumentCode domain point reached
  let path ← tryLiftAtCompatible annotation proofRead
  let prepared := verified.reading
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

/-- Retain the original native result together with the calculated
displayed value for the proof-dependent member elimination. -/
def readLiftedJ : Option (Reading host over
    (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource)) :=
  (readLiftedJCall domain point branch conversion companion reflexivityConversion shown alignment method verified
    endpointRead proofRead).map JCall.reading

theorem read_lifted_j_checks {result : Reading host over
    (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource)}
    (_found : readLiftedJ domain point branch conversion companion reflexivityConversion shown alignment method verified
      endpointRead proofRead = some result) :
    RawTerm.elaborate host scope (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource) =
      some result.lexical :=
  result.checked

/-- Successful displayed lifts of the two proper operands also
suffice for native kernel acceptance and the complete displayed read. -/
theorem read_lifted_j_accepts
    {reached : LiftedMember over domain.code domain.witness host endpointSource}
    (endpointFound : tryLiftAtCompatible domain endpointRead = some reached)
    {path : LiftedMember over (argumentCode domain point reached).code
      (argumentCode domain point reached).witness host proofSource}
    (proofFound : tryLiftAtCompatible (argumentCode domain point reached) proofRead = some path) :
    (readLiftedJ domain point branch conversion companion reflexivityConversion shown alignment method verified
      endpointRead proofRead).isSome := by
  let prepared := verified.reading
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
  simp only [readLiftedJ, Option.isSome_map, readLiftedJCall, Option.bind_eq_bind,
    endpointFound, Option.bind_some, proofFound]
  rw [Option.attach_eq_some native ⟨result, found⟩]
  rfl

end ReadArguments

section Driver

open SignatureKaposiKovacsDisplayedProofMotiveNative (openedBranch reflexiveBranch reflexive_operands)

variable {methodSource endpointSource proofSource : RawTerm}
  (methodRead : Reading host over methodSource)

/-- The ordinary proof-dependent J driver recognises the two native
cuts, checks the displayed method at reflexivity, and calculates the
eliminator at the independent checked endpoint and whole proof. -/
def readProofJWith (openedBody : Option
    (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)))
    (endpointRead : Reading host over endpointSource) (proofRead : Reading host over proofSource) :
    Option (Reading host over (.memberJ domainSource pointSource (motiveSource slot) methodSource endpointSource proofSource)) :=
  withNativeMotive domain point (slot := slot) fun family endpointAt conversion reflexiveAt => do
    let branch := openedBranch domain point family endpointAt
    let companion := reflexiveBranch domain point family
    let body ← openedBody
    let shown := ApplicationDisplay.ofCode domain point branch conversion body
    let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
    let result := reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment
    let method ← tryLiftAtCompatible result methodRead
    let verified := native domain point branch conversion companion reflexiveAt alignment result method
    readLiftedJ domain point branch conversion companion reflexiveAt shown alignment method verified endpointRead proofRead

end Driver

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
