import CubicalSignatureNativePrefixTermExpressions
import CubicalSignatureKaposiKovacsDisplayedTermIdentity
import CubicalSignatureBasedSourceReindex
import CubicalSignatureMemberIdentityProofSubstitution
import CubicalSignatureFormedMemberArgumentsReplay

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberJSource

open SignatureIdentityCompiler (Context Binder Arguments MemberIdentity MotiveJudgement)
open SignatureSurface (Term MemberAt Synthesized SectionAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readBased readJ memberJ_replay memberBeta_replay)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact kernel_member_arguments)
open SignatureBasedSourceReindex (memberCoordinates prepared_method_chart universeRead kernel_member_chart
  kernel_output beta_mixed_along values)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift)
open SignatureFormedIdentityReplay (memberMeaning_along memberMeaning_code_along)
open SignatureFormedMemberArgumentsReplay (pointMap based_eq_pointMap output_chart)
open SignaturePositiveApplicationRecheck (observed_conversion)
open ConstructorIdentityIntegration (betaBoundary)
open SignatureFormedValueReplay (CoreChart)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}}

private theorem readJ_of_checked {start : Synthesized scope.total} {motive method endpoint proof : RawTerm}
    {result : Synthesized scope.total}
    (checked : host.checkedJ start (fun binder => RawTerm.code host (scope.underMotive binder) motive)
      ((RawTerm.elaborate host scope method).bind Value.eraseCore)
      ((RawTerm.elaborate host scope endpoint).bind Value.eraseCore)
      ((RawTerm.elaborate host scope proof).bind Value.eraseCore) = some result) :
    ∃ chosen, readJ host scope start motive method endpoint proof = some chosen ∧ chosen.result.output = result := by
  unfold Host.checkedJ at checked
  obtain ⟨⟨binder, inferred⟩, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨code, codeAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨methodValue, methodAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨⟨data, body, term⟩, prepared, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨reached, reachedAt, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨path, pathAt, applied⟩ := Option.bind_eq_some_iff.mp checked
  have exactKernel := (kernel_check_exact host.identity start inferred data body term reached path).trans applied
  obtain ⟨kernel, kernelAt, exactResult⟩ := Option.map_eq_some_iff.mp exactKernel
  let found : JRead host scope start motive method endpoint proof :=
    ⟨binder, inferred, ⟨code, codeAt, methodValue, methodAt, data, body, term, prepared⟩,
      reached, reachedAt, path, pathAt, kernel, kernelAt⟩
  exact ⟨found, found.replay, exactResult⟩

/-- The two proper children that determine the actual native member binder. -/
structure Center (host : Host.{u}) (scope : Scope.{u}) (domain point : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  codeAt : RawTerm.code host scope domain = some code
  member : MemberAt code.name
  memberAt : (RawTerm.elaborate host scope point).bind (host.atMember code) = some member

namespace Center

variable {domain point : RawTerm} (center : Center host scope domain point)

abbrev start := Synthesized.member center.code.name center.member

abbrev binder := Binder.members center.code.name center.member.term.name center.member.atParameter

/-- The raw scope includes the actual endpoint and proof, ahead of older locals. -/
abbrev opened := scope.underMotive center.binder

def openEndpoint : MemberAt (center.binder.forget.thenMap center.code.name) :=
  SignatureLexical.member center.binder.forget center.code.name center.binder.endpoint center.binder.endpoint_over

theorem endpoint_slot : (RawTerm.elaborate host center.opened (.variable 1)).bind Value.eraseCore =
    some (.member (center.binder.forget.thenMap center.code.name) center.openEndpoint) := rfl

theorem proof_slot : (RawTerm.elaborate host center.opened (.variable 0)).bind Value.eraseCore =
    some (SignatureLexical.bound center.binder).1 := rfl

theorem older (index : Nat) : center.opened.locals[index+2]? =
    scope.locals[index]?.map (Value.weaken center.binder.forget) :=
  scope.underMotive_local center.binder index

end Center

variable (host scope)

def readCenter (domain point : RawTerm) : Option (Center host scope domain point) := do
  let code ← (RawTerm.code host scope domain).attach
  let member ← ((RawTerm.elaborate host scope point).bind (host.atMember code.val)).attach
  return ⟨code.val, code.property, member.val, member.property⟩

variable {host scope}

theorem readCenter_replays {domain point : RawTerm} (center : Center host scope domain point) :
    readCenter host scope domain point = some center := by
  unfold readCenter
  rw [Option.attach_eq_some _ ⟨center.code, center.codeAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨center.member, center.memberAt⟩]
  exact congrArg some (by cases center; rfl)

/-- A successful raw J is read from its actual proper-child checks and the
    original kernel result. -/
structure Elimination (host : Host.{u}) (scope : Scope.{u}) (domain point motive method endpoint proof : RawTerm) where
  center : Center host scope domain point
  call : JRead host scope center.start motive method endpoint proof

structure Computation (host : Host.{u}) (scope : Scope.{u}) (domain point motive method : RawTerm) where
  center : Center host scope domain point
  data : BasedRead host scope center.binder motive method

variable (host scope)

def readMemberJ (domain point motive method endpoint proof : RawTerm) :
    Option (Elimination host scope domain point motive method endpoint proof) := do
  let center ← readCenter host scope domain point
  let call ← readJ host scope center.start motive method endpoint proof
  return ⟨center, call⟩

def readMemberBeta (domain point motive method : RawTerm) : Option (Computation host scope domain point motive method) := do
  let center ← readCenter host scope domain point
  let data ← readBased host scope center.binder motive method
  return ⟨center, data⟩

variable {host scope} {domain point motive method endpoint proof : RawTerm}

def Elimination.output (found : Elimination host scope domain point motive method endpoint proof) : Value scope.total :=
  .core found.call.result.output

def Computation.output (found : Computation host scope domain point motive method) : Value scope.total :=
  .core (SignatureSurface.Binding.beta found.data.data found.data.body found.data.converted)

theorem Elimination.checks (found : Elimination host scope domain point motive method endpoint proof) :
    RawTerm.elaborate host scope (.memberJ domain point motive method endpoint proof) = some found.output :=
  memberJ_replay found.center.codeAt found.center.memberAt found.call

theorem Computation.checks (found : Computation host scope domain point motive method) :
    RawTerm.elaborate host scope (.memberBeta domain point motive method) = some found.output :=
  memberBeta_replay found.center.codeAt found.center.memberAt found.data

theorem Elimination.replays (found : Elimination host scope domain point motive method endpoint proof) :
    readMemberJ host scope domain point motive method endpoint proof = some found := by
  unfold readMemberJ
  rw [readCenter_replays found.center]
  change (readJ host scope found.center.start motive method endpoint proof).bind _ = _
  rw [found.call.replay]
  exact congrArg some (by cases found; rfl)

theorem Computation.replays (found : Computation host scope domain point motive method) :
    readMemberBeta host scope domain point motive method = some found := by
  unfold readMemberBeta
  rw [readCenter_replays found.center]
  change (readBased host scope found.center.binder motive method).bind _ = _
  rw [found.data.replay]
  exact congrArg some (by cases found; rfl)

theorem memberJ_exact {value : Value scope.total} :
    RawTerm.elaborate host scope (.memberJ domain point motive method endpoint proof) = some value ↔
    ∃ found, readMemberJ host scope domain point motive method endpoint proof = some found ∧ found.output = value := by
  constructor
  · intro accepted
    obtain ⟨code, pointValue, codeAt, pointAt, result, checked, rfl⟩ :=
      (RawTerm.member_j_iff host scope domain point motive method endpoint proof value).mp accepted
    obtain ⟨call, _, rfl⟩ := readJ_of_checked checked
    let found : Elimination host scope domain point motive method endpoint proof := ⟨⟨code, codeAt, pointValue, pointAt⟩, call⟩
    exact ⟨found, found.replays, rfl⟩
  · rintro ⟨found, _, rfl⟩
    exact found.checks

theorem memberBeta_exact {value : Value scope.total} :
    RawTerm.elaborate host scope (.memberBeta domain point motive method) = some value ↔
    ∃ found, readMemberBeta host scope domain point motive method = some found ∧ found.output = value := by
  constructor
  · intro accepted
    rw [RawTerm.elaborate] at accepted
    obtain ⟨code, codeAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨center, centerAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨result, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨binder, inferred, code, codeAtMotive, supplied, suppliedAt, ⟨data, body, term⟩, prepared, rfl⟩ :=
      (host.checkedBeta_iff _ _ _ _).mp checked
    have same : binder = Binder.members _ center.term.name center.atParameter := (Option.some.inj inferred).symm
    subst binder
    let found : Computation host scope domain point motive method :=
      ⟨⟨_, codeAt, center, centerAt⟩, ⟨code, codeAtMotive, supplied, suppliedAt, data, body, term, prepared⟩⟩
    exact ⟨found, found.replays, rfl⟩
  · rintro ⟨found, _, rfl⟩
    exact found.checks

namespace BasedRead

variable {binder : Binder scope.total} (found : BasedRead host scope binder motive method)

/-- The actual method is observed in the same chart as its preparation at
    the simultaneous substitution of the center and reflexivity. -/
theorem method_chart : memberCoordinates found.method = some (found.data.method.thenMap (universeRead found.data.code)) :=
  prepared_method_chart host.identity found.code found.prepared

theorem lexical_method_chart {code : Map scope.total russellUniverse.{u}} {methodValue : MemberAt code}
    (same : found.method = .member code methodValue) :
    observeMember methodValue = found.data.method.thenMap (universeRead found.data.code) :=
  Option.some.inj ((congrArg memberCoordinates same).symm.trans (method_chart found))

end BasedRead

namespace Elimination

variable (found : Elimination host scope domain point motive method endpoint proof)

/-- Regard the actual kernel data at the member binder inferred from the
    actual starting term. This only transports the output of the reader. -/
structure Fixed where
  premises : BasedRead host scope found.center.binder motive method
  result : KernelResult premises.data
  read : kernelCheck host.identity found.center.start rfl premises.data premises.body premises.converted
    found.call.endpoint found.call.proof = some result
  same : result.output = found.call.result.output

def fixed : Fixed found := by
  rcases found with ⟨center, ⟨inferredBinder, inferred, premises, reached, reachedAt, path, pathAt, result, read⟩⟩
  have same : inferredBinder = center.binder := (Option.some.inj inferred).symm
  subst inferredBinder
  exact ⟨premises, result, read, rfl⟩

end Elimination

section PreparedMethod

variable {earlier : Scope.{u}} {firstHost : Host.{u}} {firstBinder : Binder earlier.total}
  {nextBinder : Binder scope.total} (change : Map scope.total earlier.total)
  {firstMotive firstMethod : RawTerm} (first : BasedRead firstHost earlier firstBinder firstMotive firstMethod)
  (next : BasedRead host scope nextBinder motive method)

theorem BasedRead.method_along (reads : memberCoordinates next.method =
    (memberCoordinates first.method).map change.thenMap) :
    next.data.method.thenMap (universeRead next.data.code) =
      change.thenMap (first.data.method.thenMap (universeRead first.data.code)) :=
  Option.some.inj ((method_chart next).symm.trans
    (reads.trans (congrArg (Option.map change.thenMap) (method_chart first))))

end PreparedMethod

section NativeReaders

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member nativeObservation)

variable {B : Context.{u}} {P : Prefix B} {site : Site P.paths scope}

/-- A compiled original point expression determines the native center by
    the same member conversion as the raw `J` reader. -/
def Center.ofExpression (type : CodeRead host site domain) (source : Member host site point)
    {member : MemberAt type.code.name} (conversion : host.atMember type.code source.lexical = some member) :
    Center host scope domain point where
  code := type.code
  codeAt := type.checked
  member := member
  memberAt := by rw [source.checked]; exact conversion

theorem BasedRead.native_method {binder : Binder scope.total} (found : BasedRead host scope binder motive method)
    (source : Member host site method) (X : P.models.Obj) :
    (site.chart X).thenMap (found.data.method.thenMap (universeRead found.data.code)) =
      (source.native.map X).thenMap (nativeObservation X) := by
  have erased : (RawTerm.elaborate host scope method).bind Value.eraseCore = some (.member source.code source.member) := by
    rw [source.checked]
    exact source.erased
  have actual := Option.some.inj (found.methodAt.symm.trans erased)
  exact (congrArg (site.chart X).thenMap (lexical_method_chart found actual).symm).trans (source.reads X)

end NativeReaders

section Kernel

variable {Γ : Context.{u}} {type : Map Γ russellUniverse.{u}} (center : MemberAt type)

/-- The exact original kernel conversion reads for both operand names. -/
structure Selected (host : SignatureSurface.Host.{u}) (endpoint proof : Synthesized Γ) where
  rawEndpointCode : Map Γ russellUniverse.{u}
  rawEndpoint : MemberAt rawEndpointCode
  endpointView : endpoint = .member rawEndpointCode rawEndpoint
  reached : MemberAt type
  endpointRead : host.member rawEndpoint = some reached
  rawProofCode : Map Γ russellUniverse.{u}
  rawProof : MemberAt rawProofCode
  proofView : proof = .member rawProofCode rawProof
  path : MemberAt (SignatureSurface.Binding.memberMeaning center reached).code
  proofRead : host.member rawProof = some path

private theorem selected_of_native (host : SignatureSurface.Host.{u})
    {body : MotiveJudgement (.members type center.term.name center.atParameter)}
    {code : SignatureIdentityCompiler.Expr body.code} {method : SignatureIdentityCompiler.Expr body.method}
    {endpoint proof result : Synthesized Γ}
    (accepted : SignatureSurface.Binding.applyMember host center body code method endpoint proof = some result) :
    Nonempty (Selected center host endpoint proof) := by
  cases endpoint with
  | code _ => cases accepted
  | codePath _ _ => cases accepted
  | member rawEndpointCode rawEndpoint =>
    unfold SignatureSurface.Binding.applyMember at accepted
    obtain ⟨reached, endpointRead, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases proof with
    | code _ => cases accepted
    | codePath _ _ => cases accepted
    | member rawProofCode rawProof =>
      obtain ⟨path, proofRead, _⟩ := Option.bind_eq_some_iff.mp accepted
      exact ⟨⟨rawEndpointCode, rawEndpoint, rfl, reached, endpointRead, rawProofCode, rawProof, rfl, path, proofRead⟩⟩

private theorem selected_of_kernel (host : SignatureSurface.Host.{u})
    {body : MotiveJudgement (.members type center.term.name center.atParameter)}
    {code : SignatureIdentityCompiler.Expr body.code} {method : SignatureIdentityCompiler.Expr body.method}
    {endpoint proof : Synthesized Γ} {result : KernelResult body}
    (checked : kernelCheck host (.member type center) rfl body code method endpoint proof = some result) :
    Nonempty (Selected center host endpoint proof) := by
  apply selected_of_native center host (code := code) (method := method) (result := result.output)
  exact (kernel_check_exact host (.member type center) rfl body code method endpoint proof).symm.trans
    (congrArg (Option.map KernelResult.output) checked)

namespace Selected

variable {center} {host : SignatureSurface.Host.{u}} {endpoint proof : Synthesized Γ}
  (selection : Selected center host endpoint proof)

abbrev meaning := SignatureSurface.Binding.memberMeaning center selection.reached

def arguments : Arguments selection.meaning.binder :=
  let decoded : SectionAt selection.meaning.family := cast (congrArg SectionAt selection.meaning.code_decodes) selection.path
  selection.meaning.arguments decoded.term.name decoded.atParameter

theorem arguments_exact {body : MotiveJudgement (.members type center.term.name center.atParameter)}
    {code : SignatureIdentityCompiler.Expr body.code} {method : SignatureIdentityCompiler.Expr body.method}
    {result : KernelResult body}
    (checked : kernelCheck host (.member type center) rfl body code method endpoint proof = some result) :
    result.arguments = selection.arguments := by
  have pair : (endpoint, proof) = (Synthesized.member selection.rawEndpointCode selection.rawEndpoint,
      Synthesized.member selection.rawProofCode selection.rawProof) :=
    Prod.ext selection.endpointView selection.proofView
  have exactOperands := congrArg (fun operands : Synthesized Γ × Synthesized Γ =>
    kernelCheck host (.member type center) rfl body code method operands.1 operands.2) pair
  exact kernel_member_arguments host center body code method selection.rawEndpoint selection.rawProof
    selection.reached selection.endpointRead selection.path selection.proofRead (exactOperands.symm.trans checked)

theorem path_cube {d : Nat} (parameter : Γ.At d) :
    (selection.arguments.identity.apply parameter).path =
      ((selection.meaning.proofDecode.apply (selection.path.term.name.apply parameter)).2.value) :=
  (congrArg (fun map => (map.apply parameter).2.value) (selection.meaning.proof_decode_eq_member selection.path)).symm

theorem path_face {d : Nat} (parameter : Γ.At d) (side : Bool) :
    selection.meaning.ambient.family.total.restrict (selection.arguments.identity.apply parameter).path
      (BoundSides.CubeSub.close side) =
      (if side then selection.reached.term.name else center.term.name).apply parameter := by
  cases side
  · exact ((selection.arguments.identity.apply parameter).starts).trans
      (congrArg center.term.name.apply (selection.arguments.parameter_at parameter))
  · exact selection.arguments.endpoint_at parameter

end Selected

end Kernel

namespace Elimination

variable (found : Elimination host scope domain point motive method endpoint proof)

/-- Read the original selected arguments from successful kernel evaluation. -/
def selected : Selected found.center.member host.identity found.call.endpoint found.call.proof :=
  Classical.choice (selected_of_kernel found.center.member host.identity found.fixed.read)

theorem selected_arguments : found.fixed.result.arguments = found.selected.arguments :=
  found.selected.arguments_exact found.fixed.read

theorem opened_endpoint_observes : found.selected.arguments.identity.thenMap (observeMember found.center.openEndpoint) =
    observeMember found.selected.reached := by
  apply Map.equal_of_apply_eq
  intro d parameter
  have native := observe_lift found.center.binder.forget found.center.code.name found.center.binder.endpoint
    found.center.binder.endpoint_over
  exact (congrArg (fun map => map.apply (found.selected.arguments.identity.apply parameter)) native).trans
    (congrArg (universeRead found.center.code.name).apply (found.selected.arguments.endpoint_at parameter))

theorem opened_path_observes {d : Nat} (parameter : scope.total.At d) :
    (SignatureLexical.boundMemberLine found.center.code.name found.center.member).value
      (found.selected.arguments.identity.apply parameter) =
    (found.selected.meaning.proofDecode.apply (found.selected.path.term.name.apply parameter)).2.value :=
  found.selected.path_cube parameter

/-- The result code is the original opened code evaluated at precisely the
    two arguments supplied by the converted actual path. -/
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

namespace Computation

variable (found : Computation host scope domain point motive method)

/-- The original β produces the actual whole computation line. -/
def line := betaBoundary found.data.data found.data.body found.data.converted

theorem line_face (side : Bool) : found.line.endpoint side =
    if side then found.data.data.method else found.data.data.elimination (Arguments.reflexivity found.center.binder) := rfl

theorem reflexive_code : found.data.data.atArguments (Arguments.reflexivity found.center.binder).identity =
    found.center.binder.refl.thenMap found.data.code.name := by
  unfold MotiveJudgement.atArguments
  rw [found.data.code_exact]
  rfl

end Computation

section Replay

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) {type : Map Γ russellUniverse.{u}}
  {nextType : Map Δ russellUniverse.{u}} {center : MemberAt type} {nextCenter : MemberAt nextType}
  {beforeHost nextHost : SignatureSurface.Host.{u}} {firstEndpoint firstProof : Synthesized Γ}
  {nextEndpoint nextProof : Synthesized Δ}
  (first : Selected center beforeHost firstEndpoint firstProof) (next : Selected nextCenter nextHost nextEndpoint nextProof)

private theorem converted_along {oldCode oldExpected : Map Γ russellUniverse.{u}}
    {nextCode nextExpected : Map Δ russellUniverse.{u}}
    {old : MemberAt oldCode} {shifted : MemberAt nextCode}
    {oldMember : MemberAt oldExpected} {nextMember : MemberAt nextExpected}
    (oldRead : beforeHost.member old = some oldMember) (nextRead : nextHost.member shifted = some nextMember)
    (types : nextExpected = change.thenMap oldExpected) (raw : MemberChart change old shifted) :
    MemberChart change oldMember nextMember :=
  ⟨types, (observed_conversion nextHost nextRead).trans (raw.observed.trans
    (congrArg change.thenMap (observed_conversion beforeHost oldRead).symm))⟩

/-- Reindex the original erased children; their actual host conversions
    then determine the transported simultaneous substitution. -/
theorem Selected.along (starts : MemberChart change center nextCenter)
    (ends : MemberChart change first.rawEndpoint next.rawEndpoint)
    (proofs : MemberChart change first.rawProof next.rawProof) :
    next.arguments.identity.thenMap (pointMap change starts).basedMap = change.thenMap first.arguments.identity := by
  have reached := converted_along change first.endpointRead next.endpointRead starts.code_exact ends
  have path := converted_along change first.proofRead next.proofRead (memberMeaning_code_along starts reached) proofs
  rw [← based_eq_pointMap change starts reached]
  exact SignatureFormedMemberArgumentsReplay.arguments_along change first.meaning next.meaning
    (memberMeaning_along starts reached) first.path next.path path

end Replay

section ReindexedValues

variable {earlier : Scope.{u}} {oldHost : Host.{u}} (change : Map scope.total earlier.total)
  {oldDomain oldPoint oldMotive oldMethod oldEndpoint oldProof : RawTerm}

/-- Compare actual emitted J terms. All four premises are names of
    their independently checked children, rather than an equality of results. -/
theorem Elimination.result_along
    (first : Elimination oldHost earlier oldDomain oldPoint oldMotive oldMethod oldEndpoint oldProof)
    (next : Elimination host scope domain point motive method endpoint proof)
    (starts : MemberChart change first.center.member next.center.member)
    (ends : MemberChart change first.selected.rawEndpoint next.selected.rawEndpoint)
    (proofs : MemberChart change first.selected.rawProof next.selected.rawProof)
    (motiveNames : (pointMap change starts).basedMap.thenMap first.fixed.premises.code.name = next.fixed.premises.code.name)
    (methods : memberCoordinates next.fixed.premises.method =
      (memberCoordinates first.fixed.premises.method).map change.thenMap) :
    CoreChart change first.call.result.output next.call.result.output := by
  have codes := (congrArg ((pointMap change starts).basedMap).thenMap first.fixed.premises.code_exact).trans
    (motiveNames.trans next.fixed.premises.code_exact.symm)
  have arguments := Selected.along change first.selected next.selected starts ends proofs
  rw [← first.fixed.same, ← next.fixed.same]
  exact output_chart (pointMap change starts) codes
    (BasedRead.method_along change first.fixed.premises next.fixed.premises methods) first.fixed.result next.fixed.result
    (by rw [first.selected_arguments, next.selected_arguments]; exact arguments)

/-- Read the whole β line after arbitrary exterior restriction in the
    same prepared motive chart as the checked source method. -/
theorem Computation.line_along
    (first : Computation oldHost earlier oldDomain oldPoint oldMotive oldMethod)
    (next : Computation host scope domain point motive method)
    (starts : MemberChart change first.center.member next.center.member)
    (codes : (pointMap change starts).basedMap.thenMap first.data.data.code = next.data.data.code)
    (methods : memberCoordinates next.data.method = (memberCoordinates first.data.method).map change.thenMap)
    {degree target : Nat} (parameter : scope.total.At degree) (sub : CubeSub (degree+1) target) :
    (values (pointMap change starts) _ _ codes).value.apply
      (next.data.data.family.family.total.restrict (next.line.value parameter) sub) =
    first.data.data.family.family.total.restrict (first.line.value (change.apply parameter)) sub :=
  beta_mixed_along (pointMap change starts) codes (BasedRead.method_along change first.data next.data methods)
    first.data.body first.data.converted next.data.body next.data.converted parameter sub

end ReindexedValues

end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberJSource
