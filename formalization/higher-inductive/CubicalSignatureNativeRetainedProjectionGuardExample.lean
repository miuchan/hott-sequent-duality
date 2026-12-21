import CubicalSignatureNativeRetainedPositiveSection
import CubicalSignatureNativeRetainedPositiveComposition
import CubicalSignatureNativeRetainedMixedComposition
import CubicalSignatureNativeExternalGuardWeakening
import CubicalSignatureNativePositiveGuardWeakening
import CubicalSignatureNativeUnannotatedSignedRecursiveExample
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeRetainedProjectionGuardExample

open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureSurface (MemberAt)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeUnannotatedSignedRecursiveExample (originalUniverse originalScope originalDomain originalDomain_read)
open SignatureNativeForwardedBinderChartExample (externalRead terminalRead initialChart)
open SignatureNativeFreshVariableGuardCompiler (Label actual_code actual_index arityAt signedGuard)
open SignatureNativeWrittenBinderCharts (SiteChart externalChart)
open SignatureNativeWrittenApplicationCharts (fresh nativeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeRawValueReads (Realization)
open SignatureNativePositiveGuardWeakening hiding code member
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePrefixSignedClockSystems (single_holds)
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixCheckedEndpointBoundaries (cover)
open SignatureNativeCompiledAttachmentTower (rawBoundary rawInclusion)
open SignatureNativeIndexedCompiledTower (originalCell reads_original_boundary)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeRetainedPositiveSection (sectionOfBody executes_checked)

noncomputable section

private abbrev prior := SignatureNativeMixedPrefixes.Prefix.native SignatureNativePathInputRule.Clock.{0}
private abbrev index := unitFamily SignatureNativePathInputRule.Clock.{0}

private def labels : Fibrant.{1,0} index.family.total :=
  (show Fibrant.{0,0} Russell.terminalContext from VertexLabelKernel.family Bool).reindex ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev model : prior.models.Obj := ofDisplay index labels
private abbrev domain := externalRead originalUniverse originalDomain
private abbrev first := Member.fresh domain
private abbrev firstCode := terminalRead originalUniverse originalDomain
private abbrev firstChart := arityAt originalUniverse originalDomain originalDomain_read model
private abbrev firstRaw := fresh model domain (externalChart (initialChart originalUniverse model) originalDomain)

private abbrev second := Member.fresh firstCode
private abbrev secondCode := SignatureNativePositiveGuardWeakening.code firstCode firstCode
private abbrev secondChart := chart firstCode model firstChart
private abbrev secondRaw := fresh model firstCode firstChart

private abbrev firstEarlier := SignatureNativePositiveGuardWeakening.member firstCode first
private abbrev firstInBody := SignatureNativePositiveGuardWeakening.member secondCode firstEarlier
private abbrev unfoldedBody := nativeRead firstInBody
private abbrev firstEarlierRaw := raw firstCode first model firstChart firstRaw
private abbrev firstRawInBody := raw secondCode firstEarlier model secondChart firstEarlierRaw

private def scopeOf {scope : Scope.{0}} {site : Site prior.paths scope} {written : RawTerm}
    (_ : CodeRead host site written) : Scope.{0} := scope
private def siteOf {scope : Scope.{0}} {site : Site prior.paths scope} {written : RawTerm}
    (_ : CodeRead host site written) : Site prior.paths scope := site

/-- Both recursive arguments have been opened in the original scope.
    The function implementation returns the earlier one. -/
private abbrev functionValue := (sectionOfBody secondCode unfoldedBody).abstractPositive.value (Map.identityMap _)
private abbrev scope := scopeOf secondCode
private def withFunction : Scope.{0} :=
  ⟨scope.base, scope.total, scope.parameters, functionValue :: scope.locals⟩

private def site : Site prior.paths withFunction :=
  ⟨(siteOf secondCode).input, (siteOf secondCode).generated, (siteOf secondCode).parameter,
    (siteOf secondCode).chart, (siteOf secondCode).over⟩

private def code : CodeRead host site (.variable 3) :=
  ⟨secondCode.code, secondCode.checked, secondCode.index, secondCode.agrees⟩

private def argument : Member host site (.variable 1) :=
  ⟨second.lexical, second.checked, second.code, second.member, second.erased, second.native, second.reads⟩

private def bodyMember : Member host (site.positiveBinder code.code code.index code.agrees) (.variable 3) :=
  ⟨firstInBody.lexical, firstInBody.checked, firstInBody.code, firstInBody.member, firstInBody.erased,
    firstInBody.native, firstInBody.reads⟩

private abbrev body := nativeRead bodyMember

private def arity : SiteChart site code.index (rawSeed (entry := (native prior.paths).endpoint) model) :=
  ⟨secondChart.arity, secondChart.generated, secondChart.parameter, secondChart.comparison, secondChart.profile⟩

private def rawArgument : Realization model (nativeRead argument) arity.comparison.cells.forward :=
  ⟨secondRaw.expression, secondRaw.agrees⟩

private def rawBody : Realization model body
    ((SignatureNativeWrittenBinderCharts.positiveChart code arity
      (SignatureNativeWrittenBinderCharts.nativeCarrierChart (P := prior.paths) (X := model))).comparison.cells.forward) :=
  ⟨firstRawInBody.expression, firstRawInBody.agrees⟩

private theorem first_index (X : prior.models.Obj) : first.index.map X = firstCode.index.map X := by
  have actual := congrArg (fun map => map.map X) (actual_index originalUniverse originalDomain)
  have projects : (nativeRead first).index.map X = first.index.map X :=
    congrArg (first.native.map X).thenMap ((native prior.paths).backward_over X)
  exact projects.symm.trans actual

private theorem argument_index (X : prior.models.Obj) : argument.index.map X = code.index.map X :=
  Map.equal_of_apply_eq fun point => point.property

private theorem argument_code : argument.code = code.code.name := (code_name firstCode firstCode).symm

private def selected : MemberAt code.code.name := argument_code ▸ argument.member

private theorem converted : host.atMember code.code argument.lexical = some selected := by
  unfold SignatureKaposiKovacsSyntax.Host.atMember
  rw [argument.erased]
  exact (host.identity.member_eq_some _ _).mpr ⟨argument_code, rfl⟩

abbrev written : RawTerm := .positiveApply (.variable 0) (.variable 1)

private theorem function_read : RawTerm.elaborate host withFunction (.variable 0) =
    some ((sectionOfBody code body).abstractPositive.value (Map.identityMap _)) := rfl

/-- The retained projection consumes the actual second input and the
    original unannotated checker evaluates its earlier-input body. -/
theorem application_checked : RawTerm.elaborate host withFunction written =
    some (SignatureNativeRetainedPositiveSection.executes code body selected) :=
  executes_checked code argument converted body function_read

private theorem function_implements : (sectionOfBody code body).abstractPositive.At (Map.identityMap _) functionValue :=
  (sectionOfBody code body).abstractPositive.value_at (Map.identityMap _)

private abbrev value := SignatureNativeRetainedPositiveSection.value code argument converted argument_index
  function_read body function_implements application_checked

private theorem body_code : body.code = (earlier code).lexical.thenMap code.code.name := by
  have firstNames : first.code = firstCode.code.name := actual_code originalUniverse originalDomain
  have keepFirst : firstEarlier.code = secondCode.code.name :=
    (member_code firstCode first).trans ((congrArg (earlier firstCode).lexical.thenMap firstNames).trans
      (code_name firstCode firstCode).symm)
  exact (member_code secondCode firstEarlier).trans (congrArg (earlier code).lexical.thenMap keepFirst)

private theorem value_code : value.code = code.code.name := by
  have named := SignatureNativeRetainedPositiveSection.value_code code argument converted argument_index
    function_read body function_implements application_checked
  exact named.trans ((congrArg selected.term.name.thenMap body_code).trans
    (Map.equal_of_apply_eq fun point => congrArg code.code.name.apply (selected.atParameter point)))

private theorem body_index (X : prior.models.Obj) : body.index.map X =
    ((earlier code).arity.map X).thenMap (code.index.map X) :=
  (congrArg (bodyMember.native.map X).thenMap ((native prior.paths).backward_over X)).trans
    (congrArg (((earlier code).arity.map X).thenMap)
      (congrArg ((earlier firstCode).arity.map X).thenMap (first_index X)))

private def target : Target (native prior.paths).endpoint host site (.variable 3) :=
  ⟨code.code, code.checked, code.index, code.agrees⟩

private theorem value_index : value.index = target.index := by
  apply SignatureNativePrefixExpressions.Morphism.ext
  funext X
  have before := SignatureNativePrefixTermExpressions.Substitution.positiveArgument_prior code argument argument_index X
  exact (congrArg (((SignatureNativePrefixTermExpressions.Substitution.positive code argument converted argument_index).arity.map X).thenMap)
    (body_index X)).trans (congrArg (fun map => map.thenMap (code.index.map X)) before)

private theorem admitted : host.identity.converts value.code target.code.name := value_code

private abbrev guards (label : Label.{0}) := [signedGuard
  (scope := originalScope) originalDomain (Map.identityMap _) label]

private abbrev actual (label : Label.{0}) := SignatureNativeRetainedPositiveSection.compiled code argument converted argument_index
  function_read body function_implements application_checked target value_index admitted (guards label)

abbrev rules (label : Label.{0}) := (actual label).native

def specs (label : Label.{0}) := SignatureNativeRetainedPositiveSection.generated code argument converted argument_index
  function_read body function_implements application_checked model arity rawArgument rawBody target rfl value_index admitted (guards label)

theorem supported (label : Label.{0}) : Supported Unit (specs label).arity :=
  ⟨⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩, True.intro, True.intro⟩

/-- The original projection program at both signed labels gives the
    chosen-test marked initial object under the original stage. -/
def initial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.testInitial rules model specs supported test

private def indexPoint : index.family.total.At 0 := ⟨⟨endPosition false⟩, PUnit.unit⟩

private def recursiveAt (bit : Bool) : model.total.family.total.At 0 :=
  (sigmaIso index labels).forward.apply ⟨indexPoint, fun _ => bit⟩

private def initialSiteOf {scope : Scope.{0}} {site : Site prior.paths scope} {source : RawTerm}
    (_ : CodeRead host site source) : Site prior.paths scope := site

private def writtenArgument (side : Bool) : ((initialSiteOf originalUniverse).input.space model).At 0 := fun
  | false => indexPoint
  | true => ⟨endPosition side⟩

private def externalArgument (side : Bool) : ((siteOf domain).input.space model).At 0 :=
  ⟨(writtenArgument side, ⟨⟨endPosition side⟩, ()⟩), rfl⟩

private def earlierProbe (side bit : Bool) : ((siteOf firstCode).input.space model).At 0 :=
  ⟨(externalArgument side, recursiveAt bit), rfl⟩

def probe (side bit : Bool) : (site.input.space model).At 0 :=
  ⟨(earlierProbe side bit, recursiveAt true), rfl⟩

/-- At an actual probe with two independent Boolean values, the original
    application returns the first recursive variable. -/
theorem returns_earlier (side bit : Bool) :
    (value.native.map model).apply (probe side bit) = ((native prior.paths).pack.map model).apply (recursiveAt bit) := rfl

private theorem distinct : recursiveAt false ≠ recursiveAt true := by
  intro equivalent
  let low : labels.family.total.At 0 := ⟨indexPoint, fun _ => false⟩
  let high : labels.family.total.At 0 := ⟨indexPoint, fun _ => true⟩
  have decoded : low = high := ((sigmaIso index labels).backward_forward low).symm.trans
    ((congrArg (sigmaIso index labels).backward.apply equivalent).trans ((sigmaIso index labels).backward_forward high))
  have names := eq_of_heq (Sigma.mk.inj decoded).2
  have changed : (fun _ => false) = (fun _ => true) := names
  have wrong : false = true := congrFun changed (fun _ => false)
  cases wrong

/-- The result differs from the actual supplied argument at both probes,
    so this checked case exercises a retained implementation other than
    the identity. -/
private theorem packed_distinct : ((native prior.paths).pack.map model).apply (recursiveAt false) ≠
    ((native prior.paths).pack.map model).apply (recursiveAt true) := by
  intro same
  have unpacked := congrArg ((native prior.paths).read model).forward.apply same
  apply distinct
  exact (((native prior.paths).read model).forward_backward (recursiveAt false)).symm.trans
    (unpacked.trans (((native prior.paths).read model).forward_backward (recursiveAt true)))

/-- The body changes with the earlier recursive value at the same
    external clock and the very same supplied argument. -/
theorem depends_on_earlier (side : Bool) :
    (value.native.map model).apply (probe side false) ≠ (value.native.map model).apply (probe side true) :=
  packed_distinct

theorem not_identity (side : Bool) :
    (value.native.map model).apply (probe side false) ≠ ((nativeRead argument).native.map model).apply (probe side false) :=
  packed_distinct

private def face (label : Label.{0}) : Fin (actual label).checked.length :=
  ⟨0, by
    rw [(actual label).origins.length]
    change 0 < 1
    decide⟩

/-- The selected original labels retain both the signed guard and the
    original positive application spelling. -/
theorem original (label : Label.{0}) :
    ((actual label).checked.get (face label)).face = signedGuard (scope := originalScope) originalDomain (Map.identityMap _) label ∧
    ((actual label).checked.get (face label)).written = written :=
  (actual label).original (face label)

private theorem active (label : Label.{0}) (bit : Bool) :
    ((actual label).checked.get (face label)).face.Holds ((site.parameter.map model).apply (probe label.down bit)) := by
  rw [(original label).1]
  exact (single_holds.{0} label.down _).mpr rfl

private abbrev originalProbe (label : Label.{0}) (bit : Bool) :=
  ((enter site.parameter (cover (actual label).checked) (face label)).map model).apply ⟨probe label.down bit, active label bit⟩

private abbrev theories := SignatureNativeIndexedGeneratedTower.theories rules specs
private abbrev charts := SignatureNativeIndexedGeneratedTower.charts rules specs
private abbrev full := SignatureNativeIndexedGeneratedTower.completedStage rules specs supported
private abbrev free := SignatureNativeIndexedCompiledInitiality.free rules model theories charts full

/-- Both completed labelled cells read the actual projection result on
    the inhabited signed probe, for either earlier Boolean value. -/
theorem reads_signed_application (label : Label.{0}) (bit : Bool) :
    free.attachment.val.apply ((originalCell rules model label).val.apply
      ((rawInclusion (rules label) model).val.apply (originalProbe label bit))) =
      free.seed.val.apply (((native prior.paths).pack.map model).apply (recursiveAt bit)) := by
  have glues := congrArg (fun map => free.attachment.val.apply (map.apply (originalProbe label bit)))
    (reads_original_boundary rules model label)
  have seed := congrArg (fun move => move.val.apply ((rawBoundary (rules label) model).val.apply (originalProbe label bit)))
    free.readsSeed
  have faceRead := congrArg (fun map => (map.map model).apply ⟨probe label.down bit, active label bit⟩)
    (SignatureNativeAcceptedExpressionGuards.reads_value target value value_index admitted (guards label) (face label))
  exact glues.trans (seed.trans (congrArg free.seed.val.apply (faceRead.trans (returns_earlier label.down bit))))

namespace Composition

open SignatureNativeRetainedPositiveComposition (Retained Operand Covered compile compile_apply)

private abbrev identityValue := (SignatureNativeIdentityApplicationGuard.identityBody code.code).abstractPositive.value (Map.identityMap _)

private def locals : Scope.{0} :=
  ⟨withFunction.base, withFunction.total, withFunction.parameters, identityValue :: withFunction.locals⟩

private def compositionSite : Site prior.paths locals :=
  ⟨site.input, site.generated, site.parameter, site.chart, site.over⟩

private def compositionCode : CodeRead host compositionSite (.variable 4) :=
  ⟨code.code, code.checked, code.index, code.agrees⟩

private def compositionArgument : Member host compositionSite (.variable 2) :=
  ⟨argument.lexical, argument.checked, argument.code, argument.member, argument.erased, argument.native, argument.reads⟩

private def projectionBody : Member host
    (compositionSite.positiveBinder compositionCode.code compositionCode.index compositionCode.agrees) (.variable 4) :=
  ⟨bodyMember.lexical, bodyMember.checked, bodyMember.code, bodyMember.member, bodyMember.erased,
    bodyMember.native, bodyMember.reads⟩

private def compositionArity : SiteChart compositionSite compositionCode.index (rawSeed (entry := (native prior.paths).endpoint) model) :=
  ⟨arity.arity, arity.generated, arity.parameter, arity.comparison, arity.profile⟩

private def identityFunction : Retained (host := host) model compositionArity (.variable 0) where
  domainSource := .variable 4
  domain := compositionCode
  domainIndex := rfl
  bodySource := .variable 0
  body := nativeRead (Member.fresh compositionCode)
  bodyIndex := by
    apply SignatureNativePrefixExpressions.Morphism.ext
    funext X
    apply Map.equal_of_apply_eq
    intro d pair
    exact (congrArg (fun map => map.apply pair.val.2) ((native prior.paths).backward_over X)).trans pair.property
  bodyRaw := SignatureNativeWrittenApplicationCharts.fresh model compositionCode compositionArity
  lexical := identityValue
  checked := rfl
  implements := (sectionOfBody compositionCode (nativeRead (Member.fresh compositionCode))).abstractPositive.value_at (Map.identityMap _)

private def projectionFunction : Retained (host := host) model compositionArity (.variable 1) where
  domainSource := .variable 4
  domain := compositionCode
  domainIndex := rfl
  bodySource := .variable 4
  body := nativeRead projectionBody
  bodyIndex := SignatureNativePrefixExpressions.Morphism.ext (funext body_index)
  bodyRaw := ⟨rawBody.expression, rawBody.agrees⟩
  lexical := functionValue
  checked := rfl
  implements := (sectionOfBody compositionCode (nativeRead projectionBody)).abstractPositive.value_at (Map.identityMap _)

private def argumentLeaf : Operand (host := host) model compositionArity (.variable 2) where
  member := compositionArgument
  index := SignatureNativePrefixExpressions.Morphism.ext (funext argument_index)
  raw := ⟨rawArgument.expression, rawArgument.agrees⟩

private def leaves : (source : RawTerm) → Option (Operand (host := host) model compositionArity source)
  | .variable 2 => some argumentLeaf
  | _ => none

private def functions : (source : RawTerm) → Option (Retained (host := host) model compositionArity source)
  | .variable 0 => some identityFunction
  | .variable 1 => some projectionFunction
  | _ => none

private def innerSlot (side : Bool) : Nat := if side then 0 else 1
private def outerSlot (side : Bool) : Nat := if side then 1 else 0

/-- The two original signed labels apply the independently retained
    identity and earlier-variable projection in opposite orders. -/
def written (side : Bool) : RawTerm :=
  .positiveApply (.variable (outerSlot side)) (.positiveApply (.variable (innerSlot side)) (.variable 2))

private def inner (side : Bool) : Retained (host := host) model compositionArity (.variable (innerSlot side)) :=
  match side with
  | false => projectionFunction
  | true => identityFunction

private def outer (side : Bool) : Retained (host := host) model compositionArity (.variable (outerSlot side)) :=
  match side with
  | false => identityFunction
  | true => projectionFunction

private theorem innerPreserves (side : Bool) : (inner side).body.code =
    (Russell.decodeFibrant (inner side).domain.code.name).family.projection.thenMap (inner side).domain.code.name := by
  cases side
  · exact body_code
  · rfl

private theorem innerAccepted (side : Bool) :
    (RawTerm.elaborate host locals (.positiveApply (.variable (innerSlot side)) (.variable 2))).isSome := by
  apply (inner side).accepts argumentLeaf
  · cases side <;> exact argument_code
  · cases side <;> rfl
  · cases side <;> rfl

private abbrev innerResult (side : Bool) := Classical.choose (Option.isSome_iff_exists.mp (innerAccepted side))

private theorem checkedInner (side : Bool) :
    RawTerm.elaborate host locals (.positiveApply (.variable (innerSlot side)) (.variable 2)) = some (innerResult side) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (innerAccepted side))

private abbrev innerOperand (side : Bool) := (inner side).applyChecked argumentLeaf (checkedInner side)

private theorem programAccepted (side : Bool) : (RawTerm.elaborate host locals (written side)).isSome := by
  apply (outer side).accepts (innerOperand side)
  · exact ((inner side).preserves_code argumentLeaf (checkedInner side) (innerPreserves side)).trans (by cases side <;> rfl)
  · cases side <;> rfl
  · cases side <;> rfl

private abbrev answer (side : Bool) := Classical.choose (Option.isSome_iff_exists.mp (programAccepted side))

/-- The original raw checker accepts the two actual composed
    non-variable terms under their original lexical scopes. -/
theorem original_accepted (side : Bool) : RawTerm.elaborate host locals (written side) = some (answer side) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (programAccepted side))

private def operand (side : Bool) := (outer side).applyChecked (innerOperand side) (original_accepted side)

/-- The structural reader rebuilds the entire original composition
    using the two actual retained bodies. -/
theorem compiler_reads (side : Bool) : compile leaves functions (written side) = some (operand side) := by
  apply compile_apply
  · apply compile_apply
    · rfl
    · cases side <;> rfl
  · cases side <;> rfl

private theorem outerPreserves (side : Bool) : (outer side).body.code =
    (Russell.decodeFibrant (outer side).domain.code.name).family.projection.thenMap (outer side).domain.code.name := by
  cases side
  · rfl
  · exact body_code

private def target : Target (native prior.paths).endpoint host compositionSite (.variable 4) :=
  ⟨compositionCode.code, compositionCode.checked, compositionCode.index, compositionCode.agrees⟩

private theorem admitted (side : Bool) : host.identity.converts (operand side).member.code target.code.name :=
  ((outer side).preserves_code (innerOperand side) (original_accepted side) (outerPreserves side)).trans (by cases side <;> rfl)

private abbrev guards (label : Label.{0}) := [signedGuard
  (scope := originalScope) originalDomain (Map.identityMap _) label]

private abbrev actual (label : Label.{0}) :=
  SignatureNativeRetainedPositiveComposition.compiled (operand label.down) target rfl (admitted label.down) (guards label)

abbrev rules (label : Label.{0}) := (actual label).native

def specs (label : Label.{0}) :=
  SignatureNativeRetainedPositiveComposition.generated (operand label.down) target rfl (admitted label.down) (guards label)

theorem supported (label : Label.{0}) : Supported Unit (specs label).arity :=
  ⟨⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩, True.intro, True.intro⟩

/-- The two original composed positive programs have marked initiality
    through the actual shared supported completion. -/
def initial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.testInitial rules model specs supported test

private def face (label : Label.{0}) : Fin (actual label).checked.length :=
  ⟨0, by
    rw [(actual label).origins.length]
    change 0 < 1
    decide⟩

theorem original (label : Label.{0}) :
    ((actual label).checked.get (face label)).face = signedGuard (scope := originalScope) originalDomain (Map.identityMap _) label ∧
    ((actual label).checked.get (face label)).written = written label.down :=
  (actual label).original (face label)

private abbrev argumentAt (label : Label.{0}) (bit : Bool) : (compositionSite.input.space model).At 0 :=
  probe label.down bit

private theorem active (label : Label.{0}) (bit : Bool) :
    ((actual label).checked.get (face label)).face.Holds ((compositionSite.parameter.map model).apply (argumentAt label bit)) := by
  rw [(original label).1]
  exact (single_holds.{0} label.down _).mpr rfl

private abbrev originalProbe (label : Label.{0}) (bit : Bool) :=
  ((enter compositionSite.parameter (cover (actual label).checked) (face label)).map model).apply
    ⟨argumentAt label bit, active label bit⟩

private abbrev theories := SignatureNativeIndexedGeneratedTower.theories rules specs
private abbrev charts := SignatureNativeIndexedGeneratedTower.charts rules specs
private abbrev full := SignatureNativeIndexedGeneratedTower.completedStage rules specs supported
private abbrev free := SignatureNativeIndexedCompiledInitiality.free rules model theories charts full

/-- The two actual compositions read the earlier recursive member.
    The positive intermediates go through the actual unpack/pack map. -/
theorem returns_earlier (side bit : Bool) :
    ((nativeRead (operand side).member).native.map model).apply (probe side bit) =
      ((native prior.paths).pack.map model).apply (recursiveAt bit) := by
  change ((nativeRead (SignatureNativeNestedRetainedGuard.readMember
    ((outer side).value (innerOperand side) (original_accepted side)))).native.map model).apply (probe side bit) = _
  rw [SignatureNativeNestedRetainedGuard.reread_native]
  cases side
  · change ((nativeRead (SignatureNativeNestedRetainedGuard.readMember
      ((inner false).value argumentLeaf (checkedInner false)))).native.map model).apply (probe false bit) = _
    rw [SignatureNativeNestedRetainedGuard.reread_native]
    rfl
  · rfl

/-- Both completed signed labels read the actual projected Boolean
    at the original inhabited input of the written composition. -/
theorem reads_signed_application (label : Label.{0}) (bit : Bool) :
    free.attachment.val.apply ((originalCell rules model label).val.apply
      ((rawInclusion (rules label) model).val.apply (originalProbe label bit))) =
      free.seed.val.apply (((native prior.paths).pack.map model).apply (recursiveAt bit)) := by
  have glues := congrArg (fun map => free.attachment.val.apply (map.apply (originalProbe label bit)))
    (reads_original_boundary rules model label)
  have seed := congrArg (fun move => move.val.apply ((rawBoundary (rules label) model).val.apply (originalProbe label bit)))
    free.readsSeed
  have faceRead := congrArg (fun map => (map.map model).apply ⟨argumentAt label bit, active label bit⟩)
    (SignatureNativeRetainedPositiveComposition.reads_value (operand label.down) target rfl (admitted label.down)
      (guards label) (face label))
  exact glues.trans (seed.trans (congrArg free.seed.val.apply (faceRead.trans (returns_earlier label.down bit))))

end Composition

namespace ExternalComposition

open SignatureNativeRetainedPositiveComposition (Retained Operand)
open SignatureNativeRetainedMixedComposition (External compile compile_external compile_positive)
open SignatureNativeWrittenBinderCharts (externalChart)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (singleton units)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)

private abbrev hostArgument := singleton withFunction.base
private abbrev outside : Fibrant.{1,0} withFunction.base := units withFunction.base

private abbrev externalBodyBefore := nativeRead (SignatureNativeExternalGuardWeakening.member outside argument)
private abbrev rawExternalBefore := SignatureNativeExternalGuardWeakening.raw outside argument model arity rawArgument
private abbrev externalFunctionValue :=
  (SignatureNativeRetainedExternalSection.sectionOfBody externalBodyBefore).abstractExternal.value (Map.identityMap _)

private def mixedScope : Scope.{0} :=
  ⟨withFunction.base, withFunction.total, withFunction.parameters, externalFunctionValue :: withFunction.locals⟩

private def mixedSite : Site prior.paths mixedScope :=
  ⟨site.input, site.generated, site.parameter, site.chart, site.over⟩

private def mixedCode : CodeRead host mixedSite (.variable 4) :=
  ⟨code.code, code.checked, code.index, code.agrees⟩

private def externalBodyMember : Member host (mixedSite.externalBinder outside) (.variable 2) :=
  let before := SignatureNativeExternalGuardWeakening.member outside argument
  ⟨before.lexical, before.checked, before.code, before.member, before.erased, before.native, before.reads⟩

private abbrev externalBody := nativeRead externalBodyMember

private def positiveBodyMember : Member host (mixedSite.positiveBinder mixedCode.code mixedCode.index mixedCode.agrees) (.variable 4) :=
  ⟨bodyMember.lexical, bodyMember.checked, bodyMember.code, bodyMember.member, bodyMember.erased,
    bodyMember.native, bodyMember.reads⟩

private abbrev positiveBody := nativeRead positiveBodyMember

private def mixedArity : SiteChart mixedSite mixedCode.index (rawSeed (entry := (native prior.paths).endpoint) model) :=
  ⟨arity.arity, arity.generated, arity.parameter, arity.comparison, arity.profile⟩

private def positiveFunction : Retained (host := host) model mixedArity (.variable 1) where
  domainSource := .variable 4
  domain := mixedCode
  domainIndex := rfl
  bodySource := .variable 4
  body := positiveBody
  bodyIndex := SignatureNativePrefixExpressions.Morphism.ext (funext body_index)
  bodyRaw := ⟨rawBody.expression, rawBody.agrees⟩
  lexical := functionValue
  checked := rfl
  implements := (SignatureNativeRetainedPositiveSection.sectionOfBody mixedCode positiveBody).abstractPositive.value_at (Map.identityMap _)

private def externalFunction (token : Nat) : External (host := host) model mixedArity (.variable 0) token where
  domain := outside
  argument := hostArgument
  selected := rfl
  bodySource := .variable 2
  body := externalBody
  bodyIndex := by
    apply SignatureNativePrefixExpressions.Morphism.ext
    funext X
    exact (congrArg (externalBodyMember.native.map X).thenMap ((native prior.paths).backward_over X)).trans
      (congrArg (((SignatureNativeExternalGuardWeakening.earlier (site := mixedSite) outside).arity.map X).thenMap) (argument_index X))
  bodyRaw := ⟨rawExternalBefore.expression, rawExternalBefore.agrees⟩
  lexical := externalFunctionValue
  checked := rfl
  implements := (SignatureNativeRetainedExternalSection.sectionOfBody externalBody).abstractExternal.value_at (Map.identityMap _)

private def leaves : (source : RawTerm) → Option (Operand (host := host) model mixedArity source) := fun _ => none

private def positives : (source : RawTerm) → Option (Retained (host := host) model mixedArity source)
  | .variable 1 => some positiveFunction
  | _ => none

private def externals : (source : RawTerm) → (token : Nat) → Option (External (host := host) model mixedArity source token)
  | .variable 0, token => some (externalFunction token)
  | _, _ => none

private def token (side : Bool) : Nat := if side then 8 else 7

abbrev written (side : Bool) : RawTerm := .positiveApply (.variable 1) (.externalApply (.variable 0) (token side))

theorem written_lower : written false = .positiveApply (.variable 1) (.externalApply (.variable 0) 7) := rfl
theorem written_upper : written true = .positiveApply (.variable 1) (.externalApply (.variable 0) 8) := rfl

private theorem externalAccepted (side : Bool) :
    (RawTerm.elaborate host mixedScope (.externalApply (.variable 0) (token side))).isSome :=
  (externalFunction (token side)).accepts rfl

private abbrev externalResult (side : Bool) := Classical.choose (Option.isSome_iff_exists.mp (externalAccepted side))

private theorem checkedExternal (side : Bool) :
    RawTerm.elaborate host mixedScope (.externalApply (.variable 0) (token side)) = some (externalResult side) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (externalAccepted side))

private abbrev externalOperand (side : Bool) := (externalFunction (token side)).applyChecked (checkedExternal side)

private theorem external_code (side : Bool) : (externalOperand side).member.code = mixedCode.code.name := by
  have retained := SignatureNativeExternalGuardWeakening.member_code outside argument
  exact ((externalFunction (token side)).apply_code (checkedExternal side)).trans
    ((congrArg (fun read => (pullArgument mixedScope.parameters hostArgument).term.name.thenMap read) retained).trans
      (Map.equal_of_apply_eq fun point => (congrArg argument.code.apply ((pullArgument mixedScope.parameters hostArgument).over point)).trans
        (congrArg (fun read => read.apply point) argument_code)))

private theorem accepted (side : Bool) : (RawTerm.elaborate host mixedScope (written side)).isSome :=
  positiveFunction.accepts (externalOperand side) (external_code side) rfl rfl

private abbrev answer (side : Bool) := Classical.choose (Option.isSome_iff_exists.mp (accepted side))

/-- The original checker accepts both written external tokens as actual
    operands of the retained positive projection. -/
theorem original_accepted (side : Bool) : RawTerm.elaborate host mixedScope (written side) = some (answer side) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (accepted side))

private def operand (side : Bool) := positiveFunction.applyChecked (externalOperand side) (original_accepted side)

theorem compiler_reads (side : Bool) : compile leaves positives externals (written side) = some (operand side) :=
  compile_positive leaves positives externals
    (compile_external leaves positives externals rfl (checkedExternal side)) rfl (original_accepted side)

private theorem covered (side : Bool) : SignatureNativeRetainedMixedComposition.Covered leaves positives externals (written side) :=
  ⟨by rfl, by rfl⟩

private def target : Target (native prior.paths).endpoint host mixedSite (.variable 4) :=
  ⟨mixedCode.code, mixedCode.checked, mixedCode.index, mixedCode.agrees⟩

private theorem operand_code (side : Bool) : (operand side).member.code = target.code.name :=
  positiveFunction.preserves_code (externalOperand side) (original_accepted side) body_code

private def selectedResult (side : Bool) : MemberAt target.code.name := operand_code side ▸ (operand side).member.member

private theorem resultChecked (side : Bool) : host.atMember target.code (answer side) = some (selectedResult side) := by
  have lexical : (operand side).member.lexical = answer side :=
    Option.some.inj ((operand side).member.checked.symm.trans (original_accepted side))
  rw [← lexical]
  unfold SignatureKaposiKovacsSyntax.Host.atMember
  rw [(operand side).member.erased]
  exact (host.identity.member_eq_some _ _).mpr ⟨operand_code side, rfl⟩

private abbrev actual (label : Label.{0}) := SignatureNativeRetainedMixedComposition.compiled leaves positives externals
  (original_accepted label.down) (covered label.down) target rfl (resultChecked label.down) (guards label)

abbrev rules (label : Label.{0}) := (actual label).native

def specs (label : Label.{0}) := SignatureNativeRetainedMixedComposition.generated leaves positives externals
  (original_accepted label.down) (covered label.down) target rfl (resultChecked label.down) (guards label)

theorem supported (label : Label.{0}) : Supported Unit (specs label).arity :=
  ⟨⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩, True.intro, True.intro⟩

/-- The signed mixed original programs give a marked initial object. -/
def initial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.testInitial rules model specs supported test

private def face (label : Label.{0}) : Fin (actual label).checked.length :=
  ⟨0, by
    rw [(actual label).origins.length]
    change 0 < 1
    decide⟩

/-- Each signed compiled face retains the original guard and its full
    mixed positive/external spelling. -/
theorem original (label : Label.{0}) :
    ((actual label).checked.get (face label)).face = signedGuard (scope := originalScope) originalDomain (Map.identityMap _) label ∧
    ((actual label).checked.get (face label)).written = written label.down :=
  (actual label).original (face label)

private abbrev argumentAt (label : Label.{0}) (bit : Bool) : (mixedSite.input.space model).At 0 := probe label.down bit

private theorem active (label : Label.{0}) (bit : Bool) :
    ((actual label).checked.get (face label)).face.Holds ((mixedSite.parameter.map model).apply (argumentAt label bit)) := by
  rw [(original label).1]
  exact (single_holds.{0} label.down _).mpr rfl

private abbrev originalProbe (label : Label.{0}) (bit : Bool) :=
  ((enter mixedSite.parameter (cover (actual label).checked) (face label)).map model).apply
    ⟨argumentAt label bit, active label bit⟩

private abbrev theories := SignatureNativeIndexedGeneratedTower.theories rules specs
private abbrev charts := SignatureNativeIndexedGeneratedTower.charts rules specs
private abbrev full := SignatureNativeIndexedGeneratedTower.completedStage rules specs supported
private abbrev free := SignatureNativeIndexedCompiledInitiality.free rules model theories charts full

private theorem chosen_read (side : Bool) :
    SignatureNativeRetainedMixedComposition.acceptedOperand leaves positives externals
      (original_accepted side) (covered side) = operand side :=
  Option.some.inj ((SignatureNativeRetainedMixedComposition.compile_accepted leaves positives externals
    (original_accepted side) (covered side)).symm.trans (compiler_reads side))

/-- At both written tokens the composed section reads the first recursive
    value. The external application supplies the distinct second input. -/
theorem returns_earlier (side bit : Bool) :
    ((nativeRead (operand side).member).native.map model).apply (probe side bit) =
      ((native prior.paths).pack.map model).apply (recursiveAt bit) := by
  change ((nativeRead (SignatureNativeNestedRetainedGuard.readMember
    (positiveFunction.value (externalOperand side) (original_accepted side)))).native.map model).apply (probe side bit) = _
  rw [SignatureNativeNestedRetainedGuard.reread_native]
  rfl

/-- Both original signed labels read the actual projected Boolean in
    the shared free completion of the mixed program. -/
theorem reads_signed_application (label : Label.{0}) (bit : Bool) :
    free.attachment.val.apply ((originalCell rules model label).val.apply
      ((rawInclusion (rules label) model).val.apply (originalProbe label bit))) =
      free.seed.val.apply (((native prior.paths).pack.map model).apply (recursiveAt bit)) := by
  have glues := congrArg (fun map => free.attachment.val.apply (map.apply (originalProbe label bit)))
    (reads_original_boundary rules model label)
  have seed := congrArg (fun move => move.val.apply ((rawBoundary (rules label) model).val.apply (originalProbe label bit)))
    free.readsSeed
  have faceRead := congrArg (fun map => (map.map model).apply ⟨argumentAt label bit, active label bit⟩)
    (SignatureNativeRetainedMixedComposition.reads_value leaves positives externals
      (original_accepted label.down) (covered label.down) target rfl (resultChecked label.down) (guards label) (face label))
  have named := congrArg (fun read => ((nativeRead read.member).native.map model).apply (argumentAt label bit)) (chosen_read label.down)
  exact glues.trans (seed.trans (congrArg free.seed.val.apply (faceRead.trans (named.trans (returns_earlier label.down bit)))))

end ExternalComposition

end
end NatCubical.Glue.Sections.SignatureNativeRetainedProjectionGuardExample
