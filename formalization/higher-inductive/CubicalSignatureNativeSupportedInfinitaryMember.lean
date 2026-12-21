import CubicalSignatureNativeSupportedExternalMotive
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeRawSmallApplicationRead
import CubicalSignatureNativeInstalledDecodedSpines

namespace NatCubical.Glue.Sections.SignatureNativeSupportedInfinitaryMember

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)
open SignatureExternalProducts (Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixExternalBindings (externalMap externalProjection atModel)
open SignatureNativePrefixArityLimits (lift lift_left lift_right)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixExternalEndpointArguments.Native (lower readOpened)
open SignatureNativePrefixExternalPiMotions.Native (Compact piMotions)
open SignatureNativeSupportedBasedCodeMotive (Site)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedExternalMotive (opened prior chart_old frame)
open SignatureNativeRawSmallApplicationRead (Selected read read_complete)
open SignatureNativeInstalledDecodedSpines (LexicalMember)
open SignatureNativeCommonArgumentSpine (LocalPayload checkMorphism checkMorphism_map rechartLocal rechartLocal_section)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} (site : Site P scope)
  {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)

private abbrev named := site.parameter.thenMap (externalMap (P := P.paths) argument.term.name)

private theorem named_over (X : P.models.Obj) :
    site.parameter.map X = ((named site argument).map X).thenMap domain.family.projection :=
  Map.equal_of_apply_eq fun parameter => (argument.over ((site.parameter.map X).apply parameter)).symm

/-- The selected external argument supplies a strict section of the
    actual supported opening. -/
def enter : Morphism site.input (opened site domain).input :=
  lift site.parameter (externalProjection domain) (Morphism.id _) (named site argument) (named_over site argument)

theorem enter_prior : (enter site argument).thenMap (prior site domain) = Morphism.id _ :=
  Morphism.ext (funext (lift_left site.parameter (externalProjection domain) (Morphism.id _) (named site argument)
    (named_over site argument)))

theorem enter_parameter (X : P.models.Obj) :
    ((enter site argument).map X).thenMap ((opened site domain).parameter.map X) =
      (site.parameter.map X).thenMap argument.term.name :=
  lift_right site.parameter (externalProjection domain) (Morphism.id _) (named site argument)
    (named_over site argument) X

theorem enter_chart (X : P.models.Obj) :
    ((enter site argument).map X).thenMap ((opened site domain).chart X) =
      (site.chart X).thenMap (pullArgument scope.parameters argument).term.name := by
  let evaluated := (enter site argument).map X
  have left := (congrArg evaluated.thenMap (chart_old site domain X)).trans
    (congrArg (fun move => (move.map X).thenMap (site.chart X)) (enter_prior site argument))
  have right := (congrArg evaluated.thenMap ((opened site domain).over X)).trans (enter_parameter site argument X)
  apply Map.equal_of_apply_eq
  intro d point
  let here := (site.chart X).apply point
  apply (domain.family.reindexLift scope.parameters).ext
  · exact (congrArg (fun map => map.apply point) left).trans ((pullArgument scope.parameters argument).over here).symm
  · exact (congrArg (fun map => map.apply point) right).trans
      ((congrArg (fun move => argument.term.name.apply (move.apply point)) (site.over X)).symm.trans
        (congrArg (fun map => map.apply here) (pulledArgument_over scope.parameters argument)).symm)

variable {argument} {function : RawTerm} {token : Nat} (selected : Selected host scope function token)

/-- The actual original dependent body over the very external domain
    returned by the ordinary ordered cut. -/
structure Retained where
  source : RawTerm
  lexical : LexicalMember host (scope.underExternal selected.external) source
  value : LocalPayload (opened site selected.external).input
  observes : ∀ X, (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value =
    ((opened site selected.external).chart X).thenMap (observeMember lexical.member)

namespace Retained

variable {site selected} (body : Retained site selected)

def specialize : LocalPayload site.input := body.value.pull (enter site selected.argument)

theorem specialize_observes (X : P.models.Obj) :
    (body.specialize.value.map X).thenMap (Russell.classifyTotal (body.specialize.family.family X)).value =
      (site.chart X).thenMap ((pullArgument scope.parameters selected.argument).term.name.thenMap
        (observeMember body.lexical.member)) :=
  (body.value.pull_observes (enter site selected.argument) X).trans
    ((congrArg ((enter site selected.argument).map X).thenMap (body.observes X)).trans
      (congrArg (fun map => map.thenMap (observeMember body.lexical.member)) (enter_chart site selected.argument X)))

abbrev Observes := ∀ X, (body.specialize.value.map X).thenMap (Russell.classifyTotal (body.specialize.family.family X)).value =
  (site.chart X).thenMap (observeMember selected.member)

def check : Option (LocalPayload site.input) := by
  classical
  exact if body.Observes then some body.specialize else none

theorem check_replays (observed : body.Observes) : body.check = some body.specialize := by
  classical
  exact ite_eq_left observed

theorem check_of_lexical (observed : observeMember selected.member =
    (pullArgument scope.parameters selected.argument).term.name.thenMap (observeMember body.lexical.member)) :
    body.check = some body.specialize :=
  body.check_replays fun X => (body.specialize_observes X).trans (congrArg (site.chart X).thenMap observed.symm)

end Retained

abbrev Bodies := ∀ {function token}, (selected : Selected host scope function token) → Option (Retained site selected)

variable (bodies : Bodies (host := host) site)

/-- Read the actual current, historical, or computed small cut, then
    specialize its original represented member body. -/
def readWith (function : RawTerm) (token : Nat) : Option (LocalPayload site.input) :=
  (read host scope function token).bind fun selected => (bodies selected).bind Retained.check

theorem readWith_replays {selected : Selected host scope function token} {body : Retained site selected}
    (cut : read host scope function token = some selected) (retained : bodies selected = some body)
    (observed : body.Observes) : readWith site bodies function token = some body.specialize := by
  rw [readWith, cut, Option.bind_some, retained, Option.bind_some, body.check_replays observed]

theorem readWith_exact {outcome : SignatureLexicalTypeClosure.Value scope.total}
    (checked : RawTerm.elaborate host scope (.infinitaryApply function token) = some outcome) :
    ∃ selected, read host scope function token = some selected ∧ selected.value = outcome ∧
      readWith site bodies function token = (bodies selected).bind Retained.check := by
  obtain ⟨selected, cut, exactValue⟩ := read_complete checked
  refine ⟨selected, cut, exactValue, ?_⟩
  rw [readWith, cut, Option.bind_some]

section Compact

variable {source : RawTerm} (code : Body host (opened site domain) source)

private abbrev functionEndpoint := Compact (frame site) domain code.endpoint
private abbrev functionMotion := piMotions (frame site) domain code.endpoint code.motion

variable (value : Morphism site.input (total (functionEndpoint site code) (functionMotion site code)))
  (over : value.thenMap (projection (functionEndpoint site code) (functionMotion site code)) = Morphism.id _)

private abbrev arguments (X : P.models.Obj) := ((lower (frame site) domain).family X).family
private abbrev readArguments (X : P.models.Obj) := readOpened (frame site) domain X
private abbrev resultFamily (X : P.models.Obj) := (code.endpoint.family X).reindex (readArguments site X)

include over in
private theorem function_over (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    ((value.map X).apply point).1 = point :=
  congrArg (fun (move : Morphism site.input site.input) => (move.map X).apply point) over

/-- Evaluate the entire compact section at the generic argument of the
    opened native arity. The map keeps the original codomain display. -/
def openAt (X : P.models.Obj) :
    Map ((opened site domain).input.space X) ((total code.endpoint code.motion).space X) :=
  let domainChart := (atModel site.parameter domain X).forward
  let evaluate := SmallDisplayedProducts.openBody (arguments site X) (resultFamily site code X).family
    (value.map X) (function_over site code value over X)
  (domainChart.thenMap evaluate).thenMap ((code.endpoint.family X).family.reindexFamilyMap (readArguments site X)).value

theorem openAt_over (X : P.models.Obj) :
    (openAt site code value over X).thenMap ((projection code.endpoint code.motion).map X) =
      Map.identityMap ((opened site domain).input.space X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let display := atModel site.parameter domain X
  let evaluation := SmallDisplayedProducts.openBody (arguments site X) (resultFamily site code X).family
    (value.map X) (function_over site code value over X)
  have lands := SmallDisplayedProducts.openBody_at (arguments site X) (resultFamily site code X).family
    (value.map X) (function_over site code value over X) (display.forward.apply point)
  exact (((code.endpoint.family X).family.reindexFamilyMap (readArguments site X)).over
    (evaluation.apply (display.forward.apply point))).trans
    ((congrArg display.backward.apply lands).trans (display.backward_forward point))

private def checkedOpening : Option (LocalPayload (opened site domain).input) :=
  (checkMorphism (openAt site code value over)).attach.map fun native =>
    ⟨code.endpoint, code.motion, native.val, Morphism.ext (funext fun X =>
      (congrArg (fun model => (model X).thenMap ((projection code.endpoint code.motion).map X))
        (checkMorphism_map native.property)).trans (openAt_over site code value over X))⟩

/-- Read the function in the exact compact Π display. The full opened
    maps must respect both model changes and whole path motions. -/
def openCompact (fn : LocalPayload site.input) : Option (LocalPayload (opened site domain).input) :=
  (rechartLocal fn (functionEndpoint site code) (functionMotion site code)).attach.bind fun picked =>
    checkedOpening site code picked.val (rechartLocal_section fn picked.property)

theorem openCompact_replays (fn : LocalPayload site.input)
    {value : Morphism site.input (total (functionEndpoint site code) (functionMotion site code))}
    (recharted : rechartLocal fn (functionEndpoint site code) (functionMotion site code) = some value)
    {native : Morphism (opened site domain).input (total code.endpoint code.motion)}
    (openedAt : checkMorphism (openAt site code value (rechartLocal_section fn recharted)) = some native) :
    ∃ result, openCompact site code fn = some result ∧ HEq result.value native := by
  unfold openCompact checkedOpening
  rw [Option.attach_eq_some _ ⟨value, recharted⟩, Option.bind_some, Option.attach_eq_some _ ⟨native, openedAt⟩, Option.map_some]
  exact ⟨_, rfl, HEq.rfl⟩

theorem openCompact_display (fn : LocalPayload site.input) {openedValue : LocalPayload (opened site domain).input}
    (accepted : openCompact site code fn = some openedValue) :
    openedValue.family = code.endpoint ∧ HEq openedValue.motion code.motion := by
  unfold openCompact checkedOpening at accepted
  obtain ⟨picked, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨checked, _, picked⟩ := Option.map_eq_some_iff.mp accepted
  cases picked
  exact ⟨rfl, HEq.rfl⟩

end Compact

abbrev Codomains := ∀ {function token}, (selected : Selected host scope function token) →
  Option ((source : RawTerm) × Body host (opened site selected.external) source)

variable (codomains : Codomains (host := host) site)

private def applyOpened (selected : Selected host scope function token)
    (original : LocalPayload (opened site selected.external).input) : Option (LocalPayload site.input) := by
  classical
  let result := original.pull (enter site selected.argument)
  exact if ∀ X, (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
    (site.chart X).thenMap (observeMember selected.member) then some result else none

/-- Apply a reached compact function at the actual checked external token.
    Only the original generic codomain needs to be supplied. -/
def readCompact (fn : LocalPayload site.input) (function : RawTerm) (token : Nat) : Option (LocalPayload site.input) :=
  (read host scope function token).bind fun selected =>
    (codomains selected).bind fun ⟨_, code⟩ =>
      (openCompact site code fn).bind (applyOpened site selected)

theorem readCompact_replays (fn : LocalPayload site.input) {selected : Selected host scope function token}
    (cut : read host scope function token = some selected)
    {source : RawTerm} {code : Body host (opened site selected.external) source}
    (registered : codomains selected = some ⟨source, code⟩)
    {original : LocalPayload (opened site selected.external).input} (readBody : openCompact site code fn = some original)
    (observes : let result := original.pull (enter site selected.argument)
      ∀ X, (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member)) :
    readCompact site codomains fn function token = some (original.pull (enter site selected.argument)) := by
  classical
  simp only [readCompact, cut, registered, Option.bind_some, readBody, applyOpened]
  exact ite_eq_left observes

theorem readCompact_observes (fn : LocalPayload site.input) {result : LocalPayload site.input}
    (accepted : readCompact site codomains fn function token = some result) :
    ∃ selected : Selected host scope function token, read host scope function token = some selected ∧
      ∀ X, (result.value.map X).thenMap (Russell.classifyTotal (result.family.family X)).value =
        (site.chart X).thenMap (observeMember selected.member) := by
  unfold readCompact at accepted
  obtain ⟨selected, cut, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨source, code⟩, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨original, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  unfold applyOpened at accepted
  dsimp only at accepted
  split at accepted
  · rename_i observes
    cases Option.some.inj accepted
    exact ⟨selected, cut, observes⟩
  · cases accepted

end
end NatCubical.Glue.Sections.SignatureNativeSupportedInfinitaryMember
