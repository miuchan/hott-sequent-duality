import CubicalSignatureNativeExternalProductAlongStrict
import CubicalSignatureNativeSupportedLiteralCodeJ

namespace NatCubical.Glue.Sections.SignatureNativeResolvedInfinitaryCodeJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureExternalProducts (Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center opened)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeSupportedExternalMotive (externalProduct)
open SignatureNativeCommonArgumentSpine (LocalPayload checkMorphism checkMorphism_map)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureNativeExternalProductAlong (Graph strictGraph)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
    {U : Universe P} {start method reached bodySource proof : RawTerm} {typeToken token : Nat}
    (found : Elimination host scope start (.infinitaryProduct typeToken bodySource) method reached proof)
    (center : Center site U found.first)
    {domain : Fibrant.{u+1,u} scope.base}
    (body : Body host (SignatureNativeSupportedExternalMotive.opened (opened center) domain) bodySource)
    (domainAt : host.external.type scope.base typeToken = some domain)

private abbrev parent := externalProduct (opened center) domain body domainAt

variable (prepared : Prepared found center (parent found center body domainAt))

private def productValue :=
  prepared.roof.read.thenMap (includeTotal (parent found center body domainAt).endpoint
    (parent found center body domainAt).motion prepared.called)

private theorem productValue_over :
    (productValue found center body domainAt prepared).thenMap
      (projection (parent found center body domainAt).endpoint (parent found center body domainAt).motion) =
        prepared.resolution.toArgument.thenMap prepared.called := by
  exact (congrArg prepared.roof.read.thenMap (includeTotal_over _ _ _)).trans
    (congrArg (fun move => move.thenMap prepared.called) prepared.roof_over)

variable (argument : Argument domain)

private abbrev index := prepared.called.thenMap (SignatureNativeSupportedInfinitaryMember.enter (opened center) argument)
private abbrev named := prepared.resolution.toArgument.thenMap (index found center body domainAt prepared argument)

private theorem named_over : (named found center body domainAt prepared argument).thenMap
      (SignatureNativeSupportedExternalMotive.prior (opened center) domain) =
    (productValue found center body domainAt prepared).thenMap
      (projection (parent found center body domainAt).endpoint (parent found center body domainAt).motion) := by
  exact (congrArg (prepared.resolution.toArgument.thenMap prepared.called).thenMap
    (SignatureNativeSupportedInfinitaryMember.enter_prior (opened center) argument)).trans
      (productValue_over found center body domainAt prepared).symm

variable (selected : Selected host scope
  (.codeJ start (.infinitaryProduct typeToken bodySource) method reached proof) token)

private abbrev Observes (graph : Graph (opened center) body (named found center body domainAt prepared argument)) :=
  ∀ X, (prepared.select X).thenMap ((graph.val.map X).thenMap
    (Russell.classifyTotal (body.endpoint.family X)).value) =
      (site.chart X).thenMap (observeMember selected.member)

/-- The actual application is a section on the entire resolution of J.
    The original checker is observed at each selected point of that resolution. -/
structure Resolved where
  graph : Graph (opened center) body (named found center body domainAt prepared argument)
  observes : Observes found center body domainAt prepared argument selected graph

private abbrev graph := strictGraph (opened center) body (productValue found center body domainAt prepared)
  (named found center body domainAt prepared argument) (named_over found center body domainAt prepared argument)

def read : Option (Resolved found center body domainAt prepared argument selected) := by
  classical
  let value := graph found center body domainAt prepared argument
  exact if observes : Observes found center body domainAt prepared argument selected value then
    some ⟨value, observes⟩
  else none

theorem read_available_iff : (read found center body domainAt prepared argument selected).isSome ↔
    Observes found center body domainAt prepared argument selected (graph found center body domainAt prepared argument) := by
  classical
  unfold read
  dsimp only
  split
  · rename_i agrees
    exact ⟨fun _ => agrees, fun _ => rfl⟩
  · rename_i disagrees
    simp [disagrees]

theorem read_evaluation {result : Resolved found center body domainAt prepared argument selected}
    (accepted : read found center body domainAt prepared argument selected = some result) :
    result.graph.val.map = SignatureNativeExternalProductAlong.evaluateAt (opened center) body
      (productValue found center body domainAt prepared) (named found center body domainAt prepared argument)
      (named_over found center body domainAt prepared argument) := by
  unfold read at accepted
  dsimp only at accepted
  split at accepted
  · cases Option.some.inj accepted
    rfl
  · cases accepted

namespace Resolved

variable {found center body domainAt prepared argument selected}
    (outcome : Resolved found center body domainAt prepared argument selected)

def payload : LocalPayload prepared.resolution.arity :=
  LocalPayload.ofResolved body.endpoint body.motion (named found center body domainAt prepared argument)
    outcome.graph.val outcome.graph.property

theorem payload_observes (X : P.models.Obj) :
    (prepared.select X).thenMap ((outcome.payload.value.map X).thenMap
      (Russell.classifyTotal (outcome.payload.family.family X)).value) =
      (site.chart X).thenMap (observeMember selected.member) :=
  (congrArg (prepared.select X).thenMap (LocalPayload.ofResolved_observes _ _ _ _ _ X)).trans (outcome.observes X)

private abbrev valueAt (X : P.models.Obj) := (prepared.select X).thenMap (outcome.graph.val.map X)

private theorem valueAt_over (X : P.models.Obj) :
    (outcome.valueAt X).thenMap ((projection body.endpoint body.motion).map X) =
      (index found center body domainAt prepared argument).map X := by
  have lands := congrArg
    (fun (map : Morphism prepared.resolution.arity (SignatureNativeSupportedExternalMotive.opened
      (opened center) domain).input) => map.map X) outcome.graph.property
  exact (congrArg (prepared.select X).thenMap lands).trans
    (congrArg (fun map => map.thenMap ((index found center body domainAt prepared argument).map X)) (prepared.select_over X))

include outcome in
theorem indexed_name (X : P.models.Obj) :
    ((index found center body domainAt prepared argument).map X).thenMap (body.endpoint.family X).classify =
      (site.chart X).thenMap selected.code := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := (outcome.valueAt X).apply point
  let lexical := (site.chart X).apply point
  have lands := congrArg (fun map => map.apply point) (outcome.valueAt_over X)
  have observed := congrArg (fun map => Russell.decoded.projection.apply (map.apply point)) (outcome.observes X)
  exact (congrArg (body.endpoint.family X).classify.apply lands.symm).trans
    (((Russell.classifyTotal (body.endpoint.family X)).over value).symm.trans
      (observed.trans (congrArg selected.code.apply (selected.member.atParameter lexical))))

/-- The type is named on the entire refinement. This is stronger than
    agreement at the chosen occurrence and lets a later binder retain it. -/
theorem payload_name (X : P.models.Obj) :
    (outcome.payload.family.family X).classify =
      ((prepared.resolution.toArgument.map X).thenMap (site.chart X)).thenMap selected.code :=
  (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
    (congrArg (prepared.resolution.toArgument.map X).thenMap (outcome.indexed_name X))

/-- Specialization can admit a strict section even when the chosen
    function itself is not strict. Test the evaluated maps on the caller. -/
def strict : Option (LocalPayload site.input) :=
  (checkMorphism outcome.valueAt).attach.map fun represented =>
    LocalPayload.ofResolved body.endpoint body.motion (index found center body domainAt prepared argument) represented.val (by
      apply Morphism.ext
      funext X
      refine (congrArg (fun maps => (maps X).thenMap ((projection body.endpoint body.motion).map X))
        (checkMorphism_map represented.property)).trans (outcome.valueAt_over X))

theorem strict_observes {result : LocalPayload site.input} (foundResult : outcome.strict = some result) (X : P.models.Obj) :
    (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
      (site.chart X).thenMap (observeMember selected.member) := by
  unfold strict at foundResult
  obtain ⟨represented, _, resultAt⟩ := Option.map_eq_some_iff.mp foundResult
  cases resultAt
  refine (LocalPayload.ofResolved_observes _ _ _ _ _ X).trans ?_
  exact (congrArg (fun maps => (maps X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value)
    (checkMorphism_map represented.property)).trans (outcome.observes X)

end Resolved

structure Actual where
  domain_exact : selected.external = domain
  outcome : Resolved found center body domainAt prepared (domain_exact ▸ selected.argument) selected

/-- Use the external argument taken from the original ordered cut. -/
def readActual : Option (Actual found center body domainAt prepared selected) := by
  classical
  exact if same : selected.external = domain then
    (read found center body domainAt prepared (same ▸ selected.argument) selected).map (Actual.mk same)
  else none

theorem readActual_available_iff : (readActual found center body domainAt prepared selected).isSome ↔
    ∃ same : selected.external = domain,
      Observes found center body domainAt prepared (same ▸ selected.argument) selected
        (graph found center body domainAt prepared (same ▸ selected.argument)) := by
  classical
  unfold readActual
  split
  · rename_i same
    simp only [Option.isSome_map, read_available_iff]
    exact ⟨fun observed => ⟨same, observed⟩, fun ⟨_, observed⟩ => observed⟩
  · rename_i different
    simp [different]

section Literal

variable {start method reached bodySource : RawTerm} {typeToken token : Nat} (code : Body host site start)
    (found : Elimination host scope start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start))
    {domain : Fibrant.{u+1,u} scope.base}
    (body : Body host (SignatureNativeSupportedExternalMotive.opened
      (opened (SignatureNativeSupportedLiteralCodeJ.center code found)) domain) bodySource)
    (domainAt : host.external.type scope.base typeToken = some domain)
    (selected : Selected host scope
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)) token)

/-- Prepare the original J on its written product and specialize the
    native output before attempting a strict result on the caller. -/
def readSection (stored : LocalPayload site.input) : Option (LocalPayload site.input) :=
  (SignatureNativeSupportedLiteralCodeJ.prepare code found (parent found (SignatureNativeSupportedLiteralCodeJ.center code found) body domainAt) stored).bind fun prepared =>
    (readActual found (SignatureNativeSupportedLiteralCodeJ.center code found) body domainAt prepared.native selected).bind (·.outcome.strict)

theorem readSection_observes (stored : LocalPayload site.input) {result : LocalPayload site.input}
    (accepted : readSection code found body domainAt selected stored = some result) (X : P.models.Obj) :
    (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
      (site.chart X).thenMap (observeMember selected.member) := by
  unfold readSection at accepted
  obtain ⟨prepared, _, continuation⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨actual, _, exactSection⟩ := Option.bind_eq_some_iff.mp continuation
  exact actual.outcome.strict_observes exactSection X

end Literal
end
end NatCubical.Glue.Sections.SignatureNativeResolvedInfinitaryCodeJ
