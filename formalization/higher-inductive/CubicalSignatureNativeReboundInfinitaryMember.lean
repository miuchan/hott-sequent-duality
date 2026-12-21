import CubicalSignatureNativeSupportedInfinitaryMember
import CubicalSignatureNativeLocalLexicalFrame
import CubicalSignatureNativeScopedCodeJClosure
import CubicalSignatureNativeExternalProductAlongStrict

namespace NatCubical.Glue.Sections.SignatureNativeReboundInfinitaryMember

open SignatureExternalProducts (Argument)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeExternalProductAlong (strictGraph)
open SignatureNativeLocalLexicalFrame (Frame LocalMember)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixArityLimits (hom_ext lift lift_left lift_right)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixEndpointTotals (projection total)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixExternalBindings (bind binding_square externalProjection newParameter oldInput)
open SignatureNativePrefixExternalPiMotions.Native (Compact piMotions)
open SignatureNativePrefixExpressions (Morphism Shape external)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureNativeSupportedBasedCodeMotive (Site Center Universe actualAt_prior)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeSupportedExternalMotive (chart_old externalProduct opened prior)
open SignatureNativeSupportedInfinitaryMember (enter enter_parameter enter_prior openCompact openCompact_display)

universe u

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P scope)

/-- A generic value holds the whole opened native function section and
    the matching of its actual codomain, before choosing an argument. -/
structure Generic where
  domain : Fibrant.{u+1,u} scope.base
  value : LocalPayload (opened site domain).input
  matching : EndpointSupport P value.family

variable {site}

private def moveOpening {base nextBase : Context.{u}} {A D : Shape P.paths}
    (parameter : Morphism A (external P.paths base)) (nextParameter : Morphism D (external P.paths nextBase))
    (sameBase : nextBase = base) (along : Morphism D A)
    (agrees : sameBase ▸ nextParameter = along.thenMap parameter) (domain : Fibrant.{u+1,u} base) :
    Morphism (bind nextParameter (sameBase.symm ▸ domain)) (bind parameter domain) := by
  subst nextBase
  refine lift parameter (externalProjection domain) ((oldInput nextParameter domain).thenMap along)
    (newParameter nextParameter domain) fun X => ?_
  apply Map.equal_of_apply_eq
  intro d point
  let oldPoint := ((oldInput nextParameter domain).map X).apply point
  exact (congrArg (fun (move : Morphism D (external P.paths base)) => (move.map X).apply oldPoint) agrees.symm).trans
    (congrArg (fun map => map.apply point) (binding_square nextParameter domain X))

private theorem moveOpening_prior {base nextBase : Context.{u}} {A D : Shape P.paths}
    (parameter : Morphism A (external P.paths base)) (nextParameter : Morphism D (external P.paths nextBase))
    (sameBase : nextBase = base) (along : Morphism D A)
    (agrees : sameBase ▸ nextParameter = along.thenMap parameter) (domain : Fibrant.{u+1,u} base) :
    (moveOpening parameter nextParameter sameBase along agrees domain).thenMap (oldInput parameter domain) =
      (oldInput nextParameter (sameBase.symm ▸ domain)).thenMap along := by
  subst nextBase
  exact Morphism.ext (funext (lift_left parameter (externalProjection domain) _ _ _))

private theorem moveOpening_external {base nextBase : Context.{u}} {A D : Shape P.paths}
    (parameter : Morphism A (external P.paths base)) (nextParameter : Morphism D (external P.paths nextBase))
    (sameBase : nextBase = base) (along : Morphism D A)
    (agrees : sameBase ▸ nextParameter = along.thenMap parameter) (domain : Fibrant.{u+1,u} base) :
    HEq ((moveOpening parameter nextParameter sameBase along agrees domain).thenMap (newParameter parameter domain))
      (newParameter nextParameter (sameBase.symm ▸ domain)) := by
  subst nextBase
  exact heq_of_eq (Morphism.ext (funext (lift_right parameter (externalProjection domain) _ _ _)))

/-- Lift a strict native map through the same external binder even when
    the two lexical scopes differ. -/
def openedBetween {nextScope : Scope.{u}} (next : Site P nextScope) (sameBase : nextScope.base = scope.base)
    (along : Morphism next.input site.input) (agrees : sameBase ▸ next.parameter = along.thenMap site.parameter)
    (domain : Fibrant.{u+1,u} scope.base) :
    Morphism (opened next (sameBase.symm ▸ domain)).input (opened site domain).input :=
  moveOpening site.parameter next.parameter sameBase along agrees domain

theorem openedBetween_prior {nextScope : Scope.{u}} (next : Site P nextScope) (sameBase : nextScope.base = scope.base)
    (along : Morphism next.input site.input) (agrees : sameBase ▸ next.parameter = along.thenMap site.parameter)
    (domain : Fibrant.{u+1,u} scope.base) :
    (openedBetween next sameBase along agrees domain).thenMap (prior site domain) =
      (prior next (sameBase.symm ▸ domain)).thenMap along :=
  moveOpening_prior site.parameter next.parameter sameBase along agrees domain

theorem openedBetween_external {nextScope : Scope.{u}} (next : Site P nextScope) (sameBase : nextScope.base = scope.base)
    (along : Morphism next.input site.input) (agrees : sameBase ▸ next.parameter = along.thenMap site.parameter)
    (domain : Fibrant.{u+1,u} scope.base) :
    HEq ((openedBetween next sameBase along agrees domain).thenMap (opened site domain).parameter)
      (opened next (sameBase.symm ▸ domain)).parameter :=
  moveOpening_external site.parameter next.parameter sameBase along agrees domain

/-- Move the actual external opening along a change of resolution,
    retaining the same external slot and both whole motions. -/
def openedAlong {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    (domain : Fibrant.{u+1,u} scope.base) : Morphism (opened (site.reindex supported along) domain).input
      (opened site domain).input :=
  openedBetween (site.reindex supported along) rfl along rfl domain

theorem openedAlong_prior {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    (domain : Fibrant.{u+1,u} scope.base) :
    (openedAlong supported along domain).thenMap (prior site domain) =
      (prior (site.reindex supported along) domain).thenMap along :=
  Morphism.ext (funext (lift_left site.parameter (externalProjection domain) _ _ _))

theorem openedAlong_external {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    (domain : Fibrant.{u+1,u} scope.base) :
    (openedAlong supported along domain).thenMap (opened site domain).parameter =
      (opened (site.reindex supported along) domain).parameter :=
  Morphism.ext (funext (lift_right site.parameter (externalProjection domain) _ _ _))

theorem openedAlong_chart {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    (domain : Fibrant.{u+1,u} scope.base) (X : P.models.Obj) :
    ((openedAlong supported along domain).map X).thenMap ((opened site domain).chart X) =
      (opened (site.reindex supported along) domain).chart X := by
  let moved := site.reindex supported along
  let over := (openedAlong supported along domain).map X
  apply Map.equal_of_apply_eq
  intro d point
  apply (domain.family.reindexLift scope.parameters).ext
  · calc
      _ = (site.chart X).apply (((prior site domain).map X).apply (over.apply point)) :=
        congrArg (fun f => f.apply (over.apply point)) (chart_old site domain X)
      _ = (moved.chart X).apply (((prior moved domain).map X).apply point) :=
        congrArg (fun f => (site.chart X).apply ((f.map X).apply point)) (openedAlong_prior supported along domain)
      _ = _ := (congrArg (fun f => f.apply point) (chart_old moved domain X)).symm
  · exact (congrArg (fun f => f.apply (over.apply point)) ((opened site domain).over X)).trans
      ((congrArg (fun f => (f.map X).apply point) (openedAlong_external supported along domain)).trans
        (congrArg (fun f => f.apply point) ((opened moved domain).over X)).symm)

theorem openedAlong_enter {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain) :
    (enter (site.reindex supported along) argument).thenMap (openedAlong supported along domain) =
      along.thenMap (enter site argument) := by
  let moved := site.reindex supported along
  apply hom_ext site.parameter (externalProjection domain)
  · intro X
    apply Map.equal_of_apply_eq
    intro d point
    let newPoint := ((enter moved argument).map X).apply point
    let oldPoint := (along.map X).apply point
    exact (congrArg (fun f => (f.map X).apply newPoint) (openedAlong_prior supported along domain)).trans
      ((congrArg (fun f => (along.map X).apply ((f.map X).apply point)) (enter_prior moved argument)).trans
        (congrArg (fun f => (f.map X).apply oldPoint) (enter_prior site argument)).symm)
  · intro X
    apply Map.equal_of_apply_eq
    intro d point
    let newPoint := ((enter moved argument).map X).apply point
    let oldPoint := (along.map X).apply point
    exact (congrArg (fun f => (f.map X).apply newPoint) (openedAlong_external supported along domain)).trans
      ((congrArg (fun f => f.apply point) (enter_parameter moved argument X)).trans
        (congrArg (fun f => f.apply oldPoint) (enter_parameter site argument X)).symm)

/-- Carry the checked generic codomain itself to the later resolution
    without changing its written lexical code. -/
def pullBody {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    {host : Host.{u}} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
    (body : Body host (opened site domain) source) : Body host (opened (site.reindex supported along) domain) source where
  code := body.code
  checked := body.checked
  endpoint := reindex body.endpoint (openedAlong supported along domain)
  motion := reindexMotions body.endpoint (openedAlong supported along domain) body.motion
  matching := reindexSupport (openedAlong supported along domain) body.endpoint
    (opened (site.reindex supported along) domain).supported (opened site domain).supported body.matching
  names X := (classify_reindex _ _).trans
    ((congrArg ((openedAlong supported along domain).map X).thenMap (body.names X)).trans
      (congrArg (fun chart => chart.thenMap body.code.name) (openedAlong_chart supported along domain X)))

namespace Generic

variable (packet : Generic site)

/-- Pull a generic value along an actual common external parameter into
    a chart with a different lexical scope. -/
def move {nextScope : Scope.{u}} (next : Site P nextScope) (sameBase : nextScope.base = scope.base)
    (along : Morphism next.input site.input) (agrees : sameBase ▸ next.parameter = along.thenMap site.parameter) :
    Generic next where
  domain := sameBase.symm ▸ packet.domain
  value := packet.value.pull (moveOpening site.parameter next.parameter sameBase along agrees packet.domain)
  matching := reindexSupport (moveOpening site.parameter next.parameter sameBase along agrees packet.domain) packet.value.family
    (opened next (sameBase.symm ▸ packet.domain)).supported (opened site packet.domain).supported packet.matching

def reindex {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input) :
    Generic (site.reindex supported along) where
  domain := packet.domain
  value := packet.value.pull (openedAlong supported along packet.domain)
  matching := reindexSupport (openedAlong supported along packet.domain) packet.value.family
    (opened (site.reindex supported along) packet.domain).supported (opened site packet.domain).supported packet.matching

def atArgument (argument : Argument packet.domain) : LocalPayload site.input :=
  packet.value.pull (enter site argument)

theorem reindex_observes {A : Shape P.paths} (supported : P.Supported A) (along : Morphism A site.input)
    (argument : Argument packet.domain) (X : P.models.Obj) :
    let moved := (packet.reindex supported along).atArgument argument
    let original := packet.atArgument argument
    (moved.value.map X).thenMap (Russell.classifyTotal (moved.family.family X)).value =
      (along.map X).thenMap ((original.value.map X).thenMap (Russell.classifyTotal (original.family.family X)).value) := by
  dsimp only [atArgument, reindex]
  let newSlot := enter (site.reindex supported along) argument
  let oldSlot := enter site argument
  let over := openedAlong supported along packet.domain
  let observed := (packet.value.value.map X).thenMap (Russell.classifyTotal (packet.value.family.family X)).value
  exact ((packet.value.pull over).pull_observes newSlot X).trans
    ((congrArg (newSlot.map X).thenMap (packet.value.pull_observes over X)).trans
      ((congrArg (fun f => (f.map X).thenMap observed) (openedAlong_enter supported along argument)).trans
        (congrArg (along.map X).thenMap (packet.value.pull_observes oldSlot X)).symm))

def check {host : Host.{u}} {function : RawTerm} {token : Nat} (selected : Selected host scope function token) :
    Option (LocalPayload site.input) := by
  classical
  exact if same : selected.external = packet.domain then
    let value := packet.atArgument (same ▸ selected.argument)
    if ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
      (site.chart X).thenMap (observeMember selected.member) then some value else none
  else none

theorem check_replays {host : Host.{u}} {function : RawTerm} {token : Nat}
    (selected : Selected host scope function token) (same : selected.external = packet.domain)
    (observed : let value := packet.atArgument (same ▸ selected.argument)
      ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member)) :
    packet.check selected = some (packet.atArgument (same ▸ selected.argument)) := by
  classical
  simp only [check, dite_eq_left same, ite_eq_left observed]

/-- Recheck the selected small cut at the actual retained lexical address. -/
def read (host : Host.{u}) (address token : Nat) : Option (LocalPayload site.input) :=
  (SignatureNativeRawSmallApplicationRead.read host scope (.variable address) token).bind packet.check

theorem read_replays {host : Host.{u}} {address token : Nat}
    {selected : Selected host scope (.variable address) token}
    (readAt : SignatureNativeRawSmallApplicationRead.read host scope (.variable address) token = some selected)
    (same : selected.external = packet.domain)
    (observed : let value := packet.atArgument (same ▸ selected.argument)
      ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member)) :
    packet.read host address token = some (packet.atArgument (same ▸ selected.argument)) := by
  rw [read, readAt, Option.bind_some, packet.check_replays selected same observed]

theorem read_exact {host : Host.{u}} {address token : Nat} {value : LocalPayload site.input}
    (accepted : packet.read host address token = some value) :
    ∃ (selected : Selected host scope (.variable address) token) (same : selected.external = packet.domain),
      SignatureNativeRawSmallApplicationRead.read host scope (.variable address) token = some selected ∧
      value = packet.atArgument (same ▸ selected.argument) ∧
      ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member) := by
  classical
  obtain ⟨selected, atCut, checked⟩ := Option.bind_eq_some_iff.mp accepted
  unfold check at checked
  split at checked
  · rename_i same
    dsimp only at checked
    split at checked
    · rename_i observed
      cases Option.some.inj checked
      exact ⟨selected, same, atCut, rfl, observed⟩
    · cases checked
  · cases checked

end Generic

/-- Evaluate the original compact function at the generic binder. Its
    family and matching come directly from the checked codomain. -/
def openValue {host : Host.{u}} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
    (body : Body host (opened site domain) source) (fn : LocalPayload site.input) : Option (Generic site) :=
  (openCompact site body fn).attach.map fun result =>
    have display := (openCompact_display site body fn result.property).1
    ⟨domain, result.val, display.symm ▸ body.matching⟩

theorem openValue_replays {host : Host.{u}} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
    (body : Body host (opened site domain) source) (fn : LocalPayload site.input)
    {value : LocalPayload (opened site domain).input} (checked : openCompact site body fn = some value) :
    ∃ packet, openValue body fn = some packet ∧ ∃ same : packet.domain = domain, same ▸ packet.value = value := by
  unfold openValue
  rw [Option.attach_eq_some _ ⟨value, checked⟩, Option.map_some]
  exact ⟨_, rfl, rfl, rfl⟩

section StrictValue

variable {host : Host.{u}} {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm}
  (body : Body host (opened site domain) source) {nextScope : Scope.{u}} (next : Site P nextScope)
  (sameBase : nextScope.base = scope.base) (along : Morphism next.input site.input)
  (agrees : sameBase ▸ next.parameter = along.thenMap site.parameter)

private abbrev frameOf := SignatureNativeSupportedExternalMotive.frame site
private abbrev productDisplay := Compact frameOf domain body.endpoint
private abbrev productMotion := piMotions frameOf domain body.endpoint body.motion

variable (value : Morphism next.input (total (productDisplay body) (productMotion body)))
  (over : value.thenMap (projection (productDisplay body) (productMotion body)) = along)

/-- Evaluate a strict compact function at every generic external
    argument on the reached resolution. The section and matching come
    from the original generic body and its exact opening map. -/
def fromEvaluation : Generic next :=
  let argument := openedBetween next sameBase along agrees domain
  let forget := prior next (sameBase.symm ▸ domain)
  let graph := strictGraph site body (forget.thenMap value) argument
    ((openedBetween_prior next sameBase along agrees domain).trans (congrArg forget.thenMap over.symm))
  ⟨sameBase.symm ▸ domain,
    LocalPayload.ofResolved body.endpoint body.motion argument graph.val graph.property,
    reindexSupport argument body.endpoint (opened next (sameBase.symm ▸ domain)).supported
      (opened site domain).supported body.matching⟩

end StrictValue

section Binding

variable {origin : SignatureNativePrefixLexicalSites.Site P.paths scope}
  {chosen : Selection origin} (member : LocalMember chosen)

/-- A function being bound came from an actual checked small product.
    Its original written generic body carries the whole codomain action. -/
structure Origin (host : Host.{u}) where
  token : Nat
  domain : Fibrant.{u+1,u} member.frame.scope.base
  domainAt : host.external.type member.frame.scope.base token = some domain
  source : RawTerm
  body : Body host (opened member.frame.supportedSite domain) source
  formed : member.code.name = (externalProduct member.frame.supportedSite domain body domainAt).code.name

variable {member}
variable {host : Host.{u}}

def Origin.prepare (original : Origin member host) : Option (Generic member.frame.supportedSite) :=
  openValue original.body member.value

theorem Origin.prepare_replays (original : Origin member host)
    {value : LocalPayload (opened member.frame.supportedSite original.domain).input}
    (checked : openCompact member.frame.supportedSite original.body member.value = some value) :
    ∃ packet, original.prepare = some packet ∧ ∃ same : packet.domain = original.domain, same ▸ packet.value = value :=
  openValue_replays original.body member.value checked

/-- The decoded binder changes the lexical chart while leaving the native
    parameter and its external pullback literally the same. -/
def Generic.bind (packet : Generic member.frame.supportedSite) (source : RawTerm) (translate : RawTerm → RawTerm) :
    Generic (member.bind source translate).supportedSite :=
  ⟨packet.domain, packet.value, packet.matching⟩

theorem Generic.bind_value (packet : Generic member.frame.supportedSite) (source : RawTerm) (translate : RawTerm → RawTerm) :
    (packet.bind source translate).value = packet.value := rfl

end Binding

section Eliminator

open SignatureNativeScopedCodeJClosure (next)

variable {origin : SignatureNativePrefixLexicalSites.Site P.paths scope} {chosen : Selection origin} (frame : Frame chosen)
  {host : Host.{u}} {start method reached proof source : RawTerm} {typeToken : Nat}
  (found : Elimination host frame.scope start (.infinitaryProduct typeToken source) method reached proof)
  {U : Universe P} (center : Center frame.supportedSite U found.first)
  {domain : Fibrant.{u+1,u} frame.scope.base}
  (inner : Body host (opened (SignatureNativeSupportedBasedCodeMotive.opened center) domain) source)
  (domainAt : host.external.type frame.scope.base typeToken = some domain)

private abbrev parent := externalProduct (SignatureNativeSupportedBasedCodeMotive.opened center) domain inner domainAt

variable (prepared : Prepared found center (parent frame found center inner domainAt))

local notation "based" => SignatureNativeSupportedBasedCodeMotive.opened center
local notation "basedPrior" => SignatureNativeSupportedBasedCodeMotive.prior center

private abbrev resolvedFrame : Frame (next frame prepared).selection :=
  frame.reindex (next frame prepared).selection prepared.resolution.toArgument

private abbrev resultIndex := prepared.resolution.toArgument.thenMap prepared.called

private theorem resultParameter : (resolvedFrame frame found center inner domainAt prepared).parameter =
    (resultIndex frame found center inner domainAt prepared).thenMap ((based).parameter) := by
  change prepared.resolution.toArgument.thenMap frame.parameter =
    (resultIndex frame found center inner domainAt prepared).thenMap ((basedPrior).thenMap frame.parameter)
  exact (congrArg (fun map => prepared.resolution.toArgument.thenMap (map.thenMap frame.parameter))
    (actualAt_prior center prepared.path)).symm

/-- Retain the generic codomain of a checked product-valued J on its
    actual filler resolution, ready for the next decoded lexical bind. -/
def ofPrepared : Generic (resolvedFrame frame found center inner domainAt prepared).supportedSite :=
  let product := parent frame found center inner domainAt
  let value := prepared.roof.read.thenMap (includeTotal product.endpoint product.motion prepared.called)
  have over : value.thenMap (projection product.endpoint product.motion) = resultIndex frame found center inner domainAt prepared :=
    (congrArg prepared.roof.read.thenMap (includeTotal_over _ _ _)).trans
      (congrArg (fun move => move.thenMap prepared.called) prepared.roof_over)
  fromEvaluation inner (resolvedFrame frame found center inner domainAt prepared).supportedSite rfl
    (resultIndex frame found center inner domainAt prepared) (resultParameter frame found center inner domainAt prepared) value over

end Eliminator

end
end NatCubical.Glue.Sections.SignatureNativeReboundInfinitaryMember
