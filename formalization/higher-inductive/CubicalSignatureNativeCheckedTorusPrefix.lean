import CubicalSignatureNativeCheckedLoopAttachmentModels
import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPrefix

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration formed forgetSlot)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint weakenMap weakenMotions weakenNaming weakenEndpointSupport)
open SignatureNativePrefixGuardedFieldReference (freshRead retainedNaming retainedSupport retainedThin)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativeTorusCompositeSource (Reflexive member_reflexive)
open SignatureLexicalChartReindex (eraseCore_weaken_member observeMember)

universe u

noncomputable section

set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private structure OperandConditions {old : Prefix B} {scope : Scope.{u}} (site : Site old.paths scope)
    (entry : Endpoint site.input) where
  support : EndpointSupport old entry
  thin : ThinAlong (entry.family old.terminal.obj).family.projection
    (Map.identityMap (site.input.space old.terminal.obj))

private def declareWithOperand {old : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
    {site : Site old.paths scope} {written first next : RawTerm} (code : Meaning host site written)
    (motion : Motions code.endpoint) (a : SelectedMember code motion first) (b : SelectedMember code motion next)
    (naming : Naming code.endpoint motion)
    (boundary : Boundary (SignatureNativePrefixMemberIdentitySemantics.meaning code motion a b)
      (SignatureNativePrefixMemberIdentityPathNames.meaningPaths code motion a b naming).1)
    (conditions : OperandConditions site code.endpoint) : Declaration (SignatureNativePrefixMemberIdentitySemantics.meaning code motion a b)
      (SignatureNativePrefixMemberIdentityPathNames.meaningPaths code motion a b naming).1 boundary :=
  SignatureNativePrefixMemberIdentityTerminal.declaration code motion a b naming boundary conditions.support conditions.thin

abbrev admitted : SignatureNativeCheckedPointedLoop.AdmitsPoint site host := converts _

private abbrev firstPoint := SignatureNativeCheckedPointedUniverse.declaration site host
private abbrev priorCode := SignatureNativeCheckedPointedLoop.code site host
private abbrev priorMotion := SignatureNativeCheckedPointedLoop.motion site host
private abbrev priorRead := freshRead (firstPoint site host)
private abbrev first := SignatureNativeCheckedPointedLoop.declaration site host (admitted site host converts)
private abbrev firstBoundary := SignatureNativeCheckedPointedLoop.boundary site host (admitted site host converts)
private abbrev firstPrefix := SignatureNativeCheckedPointedLoop.installed site host (admitted site host converts)
private abbrev firstScope := SignatureNativePrefixGuardedEndpointSource.finish
  (SignatureNativeCheckedPointedLoop.loopCode site host (admitted site host converts))
private abbrev firstSite := SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)
private abbrev slot := forgetSlot (first site host converts)
private abbrev weakens := ScopeWeakening.bind _ (formed (SignatureNativeCheckedPointedLoop.loopCode site host (admitted site host converts)))

private theorem shifted_code : ∃ name, RawTerm.code host _ (.variable 2) = some name ∧
    name.name = (slot site host converts).lexical.thenMap (priorCode site host).code.name :=
  (weakens site host converts).variable_code (priorCode site host).checked

private abbrev lexicalCode := Classical.choose (shifted_code site host converts)
private theorem lexicalCode_name : (lexicalCode site host converts).name =
    (slot site host converts).lexical.thenMap (priorCode site host).code.name :=
  (Classical.choose_spec (shifted_code site host converts)).2

private abbrev previousEndpoint := weakenEndpoint (firstBoundary site host converts).rule
  (first site host converts).naming (priorCode site host).endpoint

private theorem endpoint_names (X : (firstPrefix site host converts).models.Obj) :
    ((previousEndpoint site host converts).family X).classify =
      ((firstSite site host converts).chart X).thenMap (lexicalCode site host converts).name :=
  (Russell.classify_decodeFibrant _).trans
    ((congrArg (fun chart => chart.thenMap (priorCode site host).code.name) ((slot site host converts).chart X)).symm.trans
      (congrArg ((firstSite site host converts).chart X).thenMap (lexicalCode_name site host converts).symm))

/-- The retained universe is read at slot 2 after binding the first loop. -/
def universeRead : Meaning host (firstSite site host converts) (.variable 2) :=
  ⟨lexicalCode site host converts, (Classical.choose_spec (shifted_code site host converts)).1,
    Action.ofEndpoint (firstSite site host converts) (code := lexicalCode site host converts)
      (previousEndpoint site host converts) (endpoint_names site host converts)⟩

theorem universe_endpoint : (universeRead site host converts).endpoint = previousEndpoint site host converts :=
  Action.ofEndpoint_exact (firstSite site host converts) (code := lexicalCode site host converts)
    (previousEndpoint site host converts) (endpoint_names site host converts)

structure PointData (entry : Endpoint (firstSite site host converts).input) where
  motions : Motions entry
  naming : Naming entry motions
  value : Morphism (firstSite site host converts).input (total entry motions)
  over : value.thenMap (projection entry motions) = Morphism.id _

private def previousPoint : PointData site host converts (previousEndpoint site host converts) where
  motions := weakenMotions (firstBoundary site host converts).rule (first site host converts).naming (priorMotion site host)
  naming := weakenNaming (firstBoundary site host converts).rule (first site host converts).naming (retainedNaming (firstPoint site host))
  value := weakenMap (firstBoundary site host converts).rule (first site host converts).naming (priorRead site host).native
  over := congrArg (weakenMap (firstBoundary site host converts).rule (first site host converts).naming)
    (SignatureNativePrefixGuardedFieldReference.freshRead_section (firstPoint site host))

def pointData : PointData site host converts (universeRead site host converts).endpoint :=
  (universe_endpoint site host converts).symm ▸ previousPoint site host converts

private theorem point_payload {entry next : Endpoint (firstSite site host converts).input}
    (same : entry = next) (data : PointData site host converts entry) (X : (firstPrefix site host converts).models.Obj) :
    let moved : PointData site host converts next := same ▸ data
    (moved.value.map X).thenMap (Russell.classifyTotal (next.family X)).value =
      (data.value.map X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  cases same
  rfl

private abbrev shiftedPoint := (priorRead site host).lexical.weaken (slot site host converts).lexical

private theorem point_lookup : RawTerm.elaborate host _ (.variable 1) = some (shiftedPoint site host converts) := by
  change _[0 + (weakens site host converts).offset]? = _
  have found : _[0]? = some (priorRead site host).lexical := (priorRead site host).checked
  rw [(weakens site host converts).locals, found]
  rfl

private theorem point_shift : ∃ member : MemberAt (universeRead site host converts).code.name,
    (shiftedPoint site host converts).eraseCore = some (.member (universeRead site host converts).code.name member) ∧
    observeMember member = (slot site host converts).lexical.thenMap (observeMember (priorRead site host).member) := by
  obtain ⟨name, member, erased, compared⟩ := eraseCore_weaken_member (slot site host converts).lexical
    (priorRead site host).erased
  have same : name = (universeRead site host converts).code.name := compared.code_exact.trans
    ((congrArg (slot site host converts).lexical.thenMap
      (SignatureNativePrefixGuardedFieldReference.retained_name (firstPoint site host)).symm).trans
      (lexicalCode_name site host converts).symm)
  cases same
  exact ⟨member, erased, compared.observed⟩

private abbrev lexicalPoint := Classical.choose (point_shift site host converts)

/-- The original point is read at its shifted slot 1, as a section in
    the same retained native family. -/
def pointRead : SelectedMember (universeRead site host converts) (pointData site host converts).motions (.variable 1) where
  inferred := shiftedPoint site host converts
  checked := point_lookup site host converts
  member := lexicalPoint site host converts
  selected := by
    unfold Host.atMember
    rw [(Classical.choose_spec (point_shift site host converts)).1]
    exact member_reflexive converts _
  value := (pointData site host converts).value
  sectionAt := (pointData site host converts).over
  reads := member_reads_of_payload _ _ _ _ (pointData site host converts).over fun X =>
    (point_payload site host converts (universe_endpoint site host converts).symm (previousPoint site host converts) X).trans
      (((priorRead site host).observes X.old).symm.trans
        ((congrArg (fun chart => chart.thenMap (observeMember (priorRead site host).member)) ((slot site host converts).chart X)).symm.trans
          (congrArg ((firstSite site host converts).chart X).thenMap (Classical.choose_spec (point_shift site host converts)).2.symm)))

private abbrev endpointMotion := (pointData site host converts).motions
private abbrev atPoint := pointRead site host converts

abbrev loopCode := SignatureNativePrefixMemberIdentitySemantics.meaning (universeRead site host converts)
  (endpointMotion site host converts) (atPoint site host converts) (atPoint site host converts)

private abbrev loopPaths := SignatureNativePrefixMemberIdentityPathNames.meaningPaths
  (universeRead site host converts) (endpointMotion site host converts) (atPoint site host converts)
  (atPoint site host converts) (pointData site host converts).naming

abbrev boundary : Boundary (old := firstPrefix site host converts) (loopCode site host converts) (loopPaths site host converts).1 :=
  Boundary.unconstrained (old := firstPrefix site host converts) (loopCode site host converts) (loopPaths site host converts).1

private def previousSupport : SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport (firstPrefix site host converts)
    (previousEndpoint site host converts) :=
  weakenEndpointSupport (old := SignatureNativeCheckedPointedUniverse.installed site host)
    (earlier := (priorCode site host).endpoint) (firstBoundary site host converts).rule
    (first site host converts).naming (first site host converts).fibres
    ((SignatureNativeCheckedPointedUniverse.installed site host).generated_supported
      (SignatureNativeCheckedPointedUniverse.finish site host).generated)
    (first site host converts).support (retainedSupport (firstPoint site host))

private def previousConditions : OperandConditions (old := firstPrefix site host converts)
    (firstSite site host converts) (previousEndpoint site host converts) where
  support := previousSupport site host converts
  thin := retainedThin (firstPoint site host)

private def conditions : OperandConditions (old := firstPrefix site host converts)
    (firstSite site host converts) (universeRead site host converts).endpoint :=
  (universe_endpoint site host converts).symm ▸ previousConditions site host converts

/-- Bind the second loop at the original point, in the same universe as
    the first loop. The second declaration has its own fresh proof slot. -/
def declaration : Declaration (old := firstPrefix site host converts)
    (loopCode site host converts) (loopPaths site host converts).1 (boundary site host converts) :=
  declareWithOperand (old := firstPrefix site host converts) (scope := firstScope site host converts)
    (site := firstSite site host converts) (written := .variable 2) (first := .variable 1) (next := .variable 1)
    (universeRead site host converts) (endpointMotion site host converts) (atPoint site host converts)
    (atPoint site host converts) (pointData site host converts).naming (boundary site host converts) (conditions site host converts)

abbrev installed := SignatureNativePrefixGuardedEndpointSource.next (declaration site host converts)
abbrev finish := SignatureNativePrefixGuardedEndpointSource.bind (declaration site host converts)

def loopType : RawType := .decode (.memberIdentity (.variable 2) (.variable 1) (.variable 1))

def written : List RawType := SignatureNativeCheckedPointedLoop.written ++ [loopType]

def telescope : Checked (P := P) (Q := installed site host converts) host site written (finish site host converts) := by
  let tail : Checked (P := firstPrefix site host converts) (Q := installed site host converts) host
      (firstSite site host converts) [loopType] (finish site host converts) :=
    .field (.known (loopCode site host converts)) (loopPaths site host converts).1 (boundary site host converts)
      (declaration site host converts) (.nil _)
  exact (SignatureNativeCheckedPointedLoop.telescope site host (admitted site host converts)).append tail

theorem checks : checkSignature host scope written = some
    (SignatureNativePrefixGuardedEndpointSource.finish (old := firstPrefix site host converts) (loopCode site host converts)) :=
  (telescope site host converts).checks

theorem length : (telescope site host converts).models.length = 4 := (telescope site host converts).length

/-- The evaluated four-field telescope reaches the same lexical scope
    used by the independently checked final torus proof code. -/
theorem scope_exact : SignatureNativePrefixGuardedEndpointSource.finish (loopCode site host converts) =
    SignatureNativeCheckedTorus.loopScope scope :=
  Option.some.inj ((checks site host converts).symm.trans (SignatureNativeCheckedTorus.prefix_checks scope host converts))

def checkedSite : Site (installed site host converts).paths (SignatureNativeCheckedTorus.loopScope scope) :=
  scope_exact site host converts ▸ finish site host converts

abbrev retainedPoint (X : (firstPrefix site host converts).models.Obj) :=
  (previousPoint site host converts).value.map X

theorem retainedPoint_at (X : (firstPrefix site host converts).models.Obj) {d : Nat}
    (probe : ((firstSite site host converts).input.space X).At d) :
    (retainedPoint site host converts X).apply probe = ((priorRead site host).native.map X.old).apply probe := rfl

private theorem retagPoint {entry next : Endpoint (firstSite site host converts).input}
    (same : next = entry) (data : PointData site host converts entry) (X : (firstPrefix site host converts).models.Obj)
    {d : Nat} (probe : ((firstSite site host converts).input.space X).At d) :
    let moved : PointData site host converts next := same.symm ▸ data
    (moved.value.map X).apply probe =
      (readSame (congrArg (fun output : Endpoint (firstSite site host converts).input => output.family X) same)).apply
        ((data.value.map X).apply probe) := by
  cases same
  rfl

/-- Retagging the retained display sends the stored point to the exact
    point read in the fourth binder's scope. -/
theorem pointValue_at (X : (firstPrefix site host converts).models.Obj) {d : Nat}
    (probe : ((firstSite site host converts).input.space X).At d) :
    ((pointRead site host converts).value.map X).apply probe =
      (readSame (congrArg (fun entry : Endpoint (firstSite site host converts).input => entry.family X)
        (universe_endpoint site host converts))).apply ((retainedPoint site host converts X).apply probe) :=
  retagPoint site host converts (universe_endpoint site host converts) (previousPoint site host converts) X probe

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPrefix
