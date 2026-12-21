import CubicalSignatureNativePrefixResolvedMemberJCall

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedCallSubstitution

open SignatureIdentityCompiler (Context Arguments)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt Synthesized)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism pathMorphism)
open SignatureNativePrefixBasedMotiveSite (arity prior chart chart_old chart_proof chart_equal_of_read opened start_index)
open SignatureNativePrefixResolvedMemberJCall (RepresentedProof accepted center name)
open SignatureNativePrefixTermExpressions (Substitution nativeObservation)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead BasedRead)
open SignatureNativePrefixMemberJSource (Selected readMemberJ)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (KernelResult kernelCheck)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureFormedIdentityReplay (memberMeaning_along)
open SignatureFormedMemberArgumentsReplay (pointMap based_eq_pointMap ambient_projection kernel_member_recheck)
open SignatureNativeDependentSortDisplays (fibrant pack unpack pack_projection unpack_pack)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host nextHost : Host.{u}} {scope nextScope : Scope.{u}}
  {site : Site P.paths scope} {nextSite : Site P.paths nextScope}
  {source term nextSource nextTerm : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (nextRead : CodeRead nextHost nextSite nextSource) (nextStart : Endpoint nextRead nextTerm)
  (sub : Substitution nextSite site)

private theorem native_fibre_ext (X : P.models.Obj) {d : Nat}
    {first next : (P.carrier.obj X).total.family.total.At d}
    (sameIndex : (P.carrier.obj X).projection.value.apply first = (P.carrier.obj X).projection.value.apply next)
    (sameValue : (nativeObservation (P := P) X).apply first = (nativeObservation X).apply next) : first = next := by
  let model := P.carrier.obj X
  have packed := (Russell.classifyLift (fibrant model)).ext
    ((congrArg (fun map => map.apply first) (pack_projection model)).trans
      (sameIndex.trans (congrArg (fun map => map.apply next) (pack_projection model)).symm)) sameValue
  exact (unpack_pack model first).symm.trans ((congrArg (unpack model).apply packed).trans (unpack_pack model next))

/-- The common child retains its declared native index. Its starting
    member is already compared by the original lexical chart. -/
structure HeadAlong where
  index : sub.arity.thenMap read.index = nextRead.index
  starts : MemberChart sub.lexical start.member nextStart.member

variable {read start nextRead nextStart sub} (aligned : HeadAlong read start nextRead nextStart sub)

include aligned in
theorem HeadAlong.center : sub.arity.thenMap start.value = nextStart.value := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  have first := congrArg (fun map => map.apply ((sub.arity.map X).apply point)) (start.typed X)
  have next := congrArg (fun map => map.apply point) (nextStart.typed X)
  have parameter := congrArg (fun move => (move.map X).apply point) aligned.index
  apply native_fibre_ext X (first.trans (parameter.trans next.symm))
  have seen := (congrArg (sub.arity.map X).thenMap (start.payload X)).symm.trans
    ((congrArg (fun move => move.thenMap (observeMember start.member)) (sub.chart X)).symm.trans
      ((congrArg (nextSite.chart X).thenMap aligned.starts.observed).symm.trans (nextStart.payload X)))
  exact congrArg (fun map => map.apply point) seen

private abbrev nativeWhole (read : CodeRead host site source) (start : Endpoint read term) :=
  SignatureNativePrefixBasedContext.whole (projection P.paths) read.index start.value (start_index read start)

include aligned in
private theorem restricted_lower : (nativeWhole nextRead nextStart).thenMap (endpointMorphism (totals P.paths) false) =
    ((prior nextRead nextStart).thenMap sub.arity).thenMap start.value :=
  (SignatureNativePrefixBasedContext.whole_lower (projection P.paths) nextRead.index nextStart.value
    (start_index nextRead nextStart)).trans (congrArg (prior nextRead nextStart).thenMap aligned.center).symm

include aligned in
private theorem restricted_index : (nativeWhole nextRead nextStart).thenMap (pathMorphism (projection P.paths)) =
    ((prior nextRead nextStart).thenMap sub.arity).thenMap (read.index.thenMap (constantMorphism (indices P.paths))) :=
  (SignatureNativePrefixBasedContext.whole_index (projection P.paths) nextRead.index nextStart.value
    (start_index nextRead nextStart)).trans
    (congrArg (fun index => ((prior nextRead nextStart).thenMap index).thenMap (constantMorphism (indices P.paths))) aligned.index).symm

/-- Reindex the actual based arity by changing its old parameter and
    retaining its complete native proof cube. -/
def liftBased : Morphism (arity nextRead nextStart) (arity read start) :=
  SignatureNativePrefixBasedContext.name (projection P.paths) read.index start.value (start_index read start)
    ((prior nextRead nextStart).thenMap sub.arity) (nativeWhole nextRead nextStart)
    (restricted_lower aligned) (restricted_index aligned)

theorem liftBased_coordinates (X : P.models.Obj) {d : Nat} (sample : ((arity nextRead nextStart).space X).At d) :
    (((liftBased aligned).map X).apply sample).val = ((sub.arity.map X).apply sample.val.1, sample.val.2) := rfl

private theorem point_observation :
    (pointMap sub.lexical aligned.starts).values.value.thenMap (universeRead read.code.name) =
      universeRead nextRead.code.name := by
  rw [← based_eq_pointMap sub.lexical aligned.starts aligned.starts, ambient_projection]
  exact (SignatureSurface.Binding.memberMeaning start.member start.member).named_ambient_projection_read
    sub.lexical (SignatureSurface.Binding.memberMeaning nextStart.member nextStart.member)
    (memberMeaning_along aligned.starts aligned.starts)

/-- The complete opened lexical chart commutes, including the bound
    proof and its old parameter at every generalized probe. -/
theorem opened_chart (X : P.models.Obj) :
    (chart nextRead nextStart X).thenMap (pointMap sub.lexical aligned.starts).basedMap =
      ((liftBased aligned).map X).thenMap (chart read start X) := by
  apply Map.equal_of_apply_eq
  intro d sample
  symm
  refine chart_equal_of_read read start X ((liftBased aligned).map X |>.apply sample)
    ((pointMap sub.lexical aligned.starts).basedMap.apply ((chart nextRead nextStart X).apply sample)) ?_ ?_
  · have named := congrArg (fun move => move.apply sample) (chart_old nextRead nextStart X)
    exact (congrArg sub.lexical.apply named).trans (congrArg (fun move => move.apply sample.val.1) (sub.chart X))
  · have seen := congrArg (fun move => move.apply ((chart nextRead nextStart X).apply sample).path) (point_observation aligned)
    exact seen.trans (chart_proof nextRead nextStart X sample)

def openedSubstitution : Substitution (opened nextRead nextStart) (opened read start) :=
  ⟨liftBased aligned, (pointMap sub.lexical aligned.starts).basedMap, opened_chart aligned⟩

section Call

variable {motive method endpoint path nextMotive nextMethod nextEndpoint nextPath : RawTerm}
  (call : JRead host scope (center read start).start motive method endpoint path)
  (nextCall : JRead nextHost nextScope (center nextRead nextStart).start nextMotive nextMethod nextEndpoint nextPath)

private abbrev earlier := accepted read start call
private abbrev later := accepted nextRead nextStart nextCall

/-- Each new raw child uses the actual old child after substitution in
    the universal decoded chart, before either host conversion. -/
structure ChildrenAlong where
  endpoint : MemberChart sub.lexical (earlier call).selected.rawEndpoint (later nextCall).selected.rawEndpoint
  path : MemberChart sub.lexical (earlier call).selected.rawProof (later nextCall).selected.rawProof

variable {call nextCall} (children : ChildrenAlong (sub := sub) call nextCall)

include children in
theorem selected_arguments_along :
    (later nextCall).selected.arguments.identity.thenMap (pointMap sub.lexical aligned.starts).basedMap =
      sub.lexical.thenMap (earlier call).selected.arguments.identity :=
  Selected.along sub.lexical (earlier call).selected (later nextCall).selected aligned.starts children.endpoint children.path

include aligned children in
private theorem original_path_reads (X : P.models.Obj) {d : Nat} (sample : (nextSite.input.space X).At d) :
    (universeRead read.code.name).apply
      (((earlier call).selected.arguments.identity.apply ((site.chart X).apply ((sub.arity.map X).apply sample))).path) =
    (universeRead nextRead.code.name).apply
      (((later nextCall).selected.arguments.identity.apply ((nextSite.chart X).apply sample)).path) := by
  let lexical := (nextSite.chart X).apply sample
  let input := (later nextCall).selected.arguments.identity.apply lexical
  have argument := congrArg (fun map => map.apply lexical) (selected_arguments_along aligned children)
  have prior := congrArg (fun map => map.apply sample) (sub.chart X)
  have chosen := congrArg (earlier call).selected.arguments.identity.apply prior
  exact (congrArg (fun value => (universeRead read.code.name).apply value.path) (argument.trans chosen)).symm.trans
    (congrArg (fun map => map.apply input.path) (point_observation aligned))

variable (represented : RepresentedProof read start call)

/-- No new proof morphism is supplied after substitution. Its full
    lexical observation follows from the actual rechecked operands. -/
def restrictProof : RepresentedProof nextRead nextStart nextCall where
  native := sub.arity.thenMap represented.native
  lower := (congrArg sub.arity.thenMap represented.lower).trans aligned.center
  index := (congrArg sub.arity.thenMap represented.index).trans
    (congrArg (fun index => index.thenMap (constantMorphism (indices P.paths))) aligned.index)
  reads X {_} sample := (represented.reads X ((sub.arity.map X).apply sample)).trans
    (original_path_reads aligned children X sample)

theorem name_square :
    (name nextRead nextStart nextCall (restrictProof aligned children represented)).thenMap (liftBased aligned) =
      sub.arity.thenMap (name read start call represented) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d sample
  exact Subtype.ext rfl

end Call

section Recheck

variable {motive method endpoint path nextMotive nextMethod nextEndpoint nextPath : RawTerm}
  (call : JRead host scope (center read start).start motive method endpoint path)

private abbrev oldCall := accepted read start call

/-- Only the genuinely opened motive/method and the rechecked proper
    operand children are needed to re-run the target kernel. -/
structure TargetChildren (nextMotive nextMethod nextEndpoint nextPath : RawTerm) where
  premises : BasedRead nextHost nextScope (center nextRead nextStart).binder nextMotive nextMethod
  endpointCode : Map nextScope.total russellUniverse.{u}
  endpoint : MemberAt endpointCode
  endpointAt : (RawTerm.elaborate nextHost nextScope nextEndpoint).bind Value.eraseCore =
    some (.member endpointCode endpoint)
  endpoints : MemberChart sub.lexical (oldCall call).selected.rawEndpoint endpoint
  proofCode : Map nextScope.total russellUniverse.{u}
  proof : MemberAt proofCode
  proofAt : (RawTerm.elaborate nextHost nextScope nextPath).bind Value.eraseCore = some (.member proofCode proof)
  proofs : MemberChart sub.lexical (oldCall call).selected.rawProof proof

variable {call} (input : TargetChildren (nextRead := nextRead) (nextStart := nextStart) (sub := sub) call
  nextMotive nextMethod nextEndpoint nextPath)

structure Rechecked where
  result : KernelResult input.premises.data
  found : kernelCheck nextHost.identity (center nextRead nextStart).start rfl
    input.premises.data input.premises.body input.premises.converted
    (.member input.endpointCode input.endpoint) (.member input.proofCode input.proof) = some result
  exactArgs : result.arguments.identity.thenMap (pointMap sub.lexical aligned.starts).basedMap =
    sub.lexical.thenMap (oldCall call).fixed.result.arguments.identity

private theorem old_kernel : kernelCheck host.identity (center read start).start rfl
    (oldCall call).fixed.premises.data (oldCall call).fixed.premises.body (oldCall call).fixed.premises.converted
    (.member (oldCall call).selected.rawEndpointCode (oldCall call).selected.rawEndpoint)
    (.member (oldCall call).selected.rawProofCode (oldCall call).selected.rawProof) = some (oldCall call).fixed.result := by
  have pair : (call.endpoint, call.proof) =
      (Synthesized.member (oldCall call).selected.rawEndpointCode (oldCall call).selected.rawEndpoint,
       Synthesized.member (oldCall call).selected.rawProofCode (oldCall call).selected.rawProof) :=
    Prod.ext (oldCall call).selected.endpointView (oldCall call).selected.proofView
  have compare := congrArg (fun operands : Synthesized scope.total × Synthesized scope.total =>
    kernelCheck host.identity (center read start).start rfl (oldCall call).fixed.premises.data
      (oldCall call).fixed.premises.body (oldCall call).fixed.premises.converted operands.1 operands.2) pair
  exact compare.symm.trans (oldCall call).fixed.read

def recheck (conversions : ConversionReplay host.identity nextHost.identity) : Rechecked aligned input :=
  Classical.choice (show Nonempty (Rechecked aligned input) from by
    obtain ⟨result, found, square⟩ := kernel_member_recheck sub.lexical host.identity nextHost.identity conversions
      aligned.starts input.endpoints input.proofs (oldCall call).fixed.premises.body
      (oldCall call).fixed.premises.converted input.premises.body input.premises.converted (old_kernel (call := call))
    exact ⟨⟨result, found, square⟩⟩)

namespace Rechecked

variable {aligned input} (checked : Rechecked aligned input)

def targetCall : JRead nextHost nextScope (center nextRead nextStart).start nextMotive nextMethod nextEndpoint nextPath :=
  ⟨_, rfl, input.premises, _, input.endpointAt, _, input.proofAt, checked.result, checked.found⟩

theorem original_reader : readMemberJ nextHost nextScope nextSource nextTerm nextMotive nextMethod nextEndpoint nextPath =
    some (accepted nextRead nextStart checked.targetCall) :=
  (accepted nextRead nextStart checked.targetCall).replays

theorem raw_checks : RawTerm.elaborate nextHost nextScope
    (.memberJ nextSource nextTerm nextMotive nextMethod nextEndpoint nextPath) = some (.core checked.result.output) :=
  (accepted nextRead nextStart checked.targetCall).checks

private theorem chart_congr {Γ Δ : Context.{u}} (map : Map Δ Γ) {before : Map Γ russellUniverse.{u}}
    {first : MemberAt before} {nextCode otherCode : Map Δ russellUniverse.{u}}
    {after : MemberAt nextCode} {other : MemberAt otherCode}
    (same : Synthesized.member nextCode after = .member otherCode other)
    (original : MemberChart map first other) : MemberChart map first after := by
  cases same
  exact original

theorem children_along : ChildrenAlong (sub := sub) call checked.targetCall := by
  refine ⟨?_, ?_⟩
  · exact chart_congr sub.lexical (accepted nextRead nextStart checked.targetCall).selected.endpointView.symm input.endpoints
  · exact chart_congr sub.lexical (accepted nextRead nextStart checked.targetCall).selected.proofView.symm input.proofs

def proof (represented : RepresentedProof read start call) : RepresentedProof nextRead nextStart checked.targetCall :=
  restrictProof aligned checked.children_along represented

theorem name_exact (represented : RepresentedProof read start call) :
    (name nextRead nextStart checked.targetCall (checked.proof represented)).thenMap (liftBased aligned) =
      sub.arity.thenMap (name read start call represented) :=
  name_square aligned checked.children_along represented

end Rechecked

end Recheck

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedCallSubstitution
