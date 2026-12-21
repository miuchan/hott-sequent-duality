import CubicalSignatureNativeResolvedCodeIdentityPathGeometry
import CubicalSignatureNativePrefixBasedCodeMotiveSite
import CubicalSignatureNativePrefixCodeLineEndpointReindex
import CubicalSignatureNativeRawLocalizedCodeJPreparation
import CubicalSignatureNativeCodeEndpointTransport

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityRebinding

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativePrefixCylinders (cylinder Clock forget clock)
open SignatureNativePrefixArityLimits (product productLift pathMorphism endpointMorphism)
open SignatureNativeCodeLinePullbacks (readLine endpointMap)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeIdentitySource (bindLine matching reads_old)
open SignatureNativeCodeLineGeometry (Realized changeIdentity changeIdentity_signed classify_reindex signed)
open SignatureKaposiKovacsLargeGuardedFields (MatchingLine Graph codeIdentityLine codeIdentityLine_graph)
open SignatureKaposiKovacsTerminalFields (genericCodeLine)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation
  (joint ends bound earlierSite header select select_over selectedEnd restriction coordinates)
open SignatureNativeResolvedCodeIdentityPathGeometry (resolvedArguments arity genericClock lexicalJ selectedLine
  cylinderSupported)
open SignatureNativeRawGroundCodePaths (resolvedFresh)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened line chart_reached)
open SignatureNativePrefixCodeJSource (Elimination)
open BoundSides (CubeSub)
open SignatureSurface (Term)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeMotiveMatching (MatchingRead)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawLocalizedCodeJPositive (Backend)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

private abbrev installed := SignatureNativeResolvedCodeIdentityInstallation.next lower upper

/-- A generation witness for each original resolution constructs the
    joint generated arity using the two actual compatibility pullbacks. -/
def generated (first : Generated P.paths lower.resolution.arity) (last : Generated P.paths upper.resolution.arity) :
    Generated (installed lower upper).paths (arity lower upper) :=
  SignatureNativeRetainedWrittenBoundaries.generated (restriction lower upper) (coordinates lower upper)
    (.compatible lower.resolution.toArgument _
      first (.compatible upper.resolution.toArgument (Morphism.id site.input) last site.generated site.generated)
      site.generated)

abbrev priorChart (X : Model (ends lower upper)) : Map ((arity lower upper).space X) scope.total :=
  ((resolvedArguments lower upper).toArgument.map X).thenMap (site.chart X.old)

/-- The two classifiers of the actual signed displays can be tested on
    points of the common resolution with the same original argument. -/
abbrev ConstantSigned : Prop :=
  ∀ (X : Model (ends lower upper)) (side : Bool) {d : Nat} {a b : ((arity lower upper).space X).At d},
    ((resolvedArguments lower upper).toArgument.map X).apply a =
      ((resolvedArguments lower upper).toArgument.map X).apply b →
    (((ends lower upper side).family X.old).classify).apply a =
      (((ends lower upper side).family X.old).classify).apply b

abbrev SignedNames : Prop :=
  ∀ (X : Model (ends lower upper)) (side : Bool),
    ((ends lower upper side).family X.old).classify =
      (priorChart lower upper X).thenMap (signed (header lower upper).identity side)

private theorem chosenNames (X : Model (ends lower upper)) (side : Bool) :
    (select lower upper X.old).thenMap ((ends lower upper side).family X.old).classify =
      (site.chart X.old).thenMap (signed (header lower upper).identity side) :=
  (classify_reindex _ _).symm.trans
    ((congrArg Fibrant.classify (selectedEnd lower upper X.old side)).trans
      ((Russell.classify_decodeFibrant _).trans (changeIdentity_signed _ _ side)))

/-- The condition is exact. The original selected endpoint equations
    determine the common name once it is constant on each fibre. -/
theorem signedNames_iff : SignedNames lower upper ↔ ConstantSigned lower upper := by
  constructor
  · intro names X side d a b equal
    have pointwise (point : ((arity lower upper).space X).At d) :=
      congrArg (fun m => m.apply point) (names X side)
    exact (pointwise a).trans ((congrArg
      (fun base => (signed (header lower upper).identity side).apply ((site.chart X.old).apply base)) equal).trans
        (pointwise b).symm)
  · intro stable X side
    apply Map.equal_of_apply_eq
    intro d point
    let original := ((resolvedArguments lower upper).toArgument.map X).apply point
    have same := congrArg (fun m => m.apply original) (select_over lower upper X.old)
    exact (stable X side same.symm).trans
      (congrArg (fun m => m.apply original) (chosenNames lower upper X side))

/-- Rebind the written endpoints against all the common resolution
    probes. The line is literally the original installed whole family. -/
def wholeAt (names : SignedNames lower upper) (X : Model (ends lower upper)) :
    Realized (changeIdentity (header lower upper).identity (priorChart lower upper X)) where
  family := X.family
  atEnd side :=
    (X.atEnd side).trans ((Russell.decodeFibrant_classify ((ends lower upper side).family X.old)).symm.trans
      (congrArg Russell.decodeFibrant ((names X side).trans (changeIdentity_signed _ _ side).symm)))

variable (built : Generated (installed lower upper).paths (arity lower upper))

def priorSite : Site (installed lower upper).paths scope where
  input := arity lower upper
  generated := built
  parameter := (resolvedArguments lower upper).toArgument.thenMap (earlierSite lower upper).parameter
  chart := priorChart lower upper
  over X := congrArg ((resolvedArguments lower upper).toArgument.map X).thenMap (site.over X.old)

/-- Open the original fresh lexical variable on its actual common
    resolved domain, using the original line on each reached model. -/
def rebound (names : SignedNames lower upper) :
    Site (installed lower upper).paths (scope.bind (header lower upper).type) :=
  bindLine (priorSite lower upper built) (header lower upper) (wholeAt lower upper names)

theorem rebound_old (names : SignedNames lower upper) (X : Model (ends lower upper)) :
    ((rebound lower upper built names).chart X).thenMap (baseProjection (header lower upper).type) =
      priorChart lower upper X :=
  reads_old (priorSite lower upper built) (header lower upper) (wholeAt lower upper names) X

private theorem line_ext {A : Context.{u}} {first last : NamedLine A russellUniverse.{u}}
    (whole : @first.value = @last.value) (ends : first.endpoint = last.endpoint) : first = last := by
  cases first
  cases last
  cases whole
  cases ends
  rfl

private theorem generic_reads {A : Context.{u}} {old : Map A scope.total}
    (graph : Graph (header lower upper).type old) :
    (genericCodeLine scope (header lower upper).lower (header lower upper).upper).substitute graph.lift =
      (codeIdentityLine (header lower upper).lower (header lower upper).upper graph).line := by
  apply line_ext
  · funext d point
    exact congrArg (fun value : (header lower upper).identity.family.total.At d => value.2.value.2)
      (congrArg (fun map => map.apply point) graph.lift_value)
  · funext side
    cases side with
    | false => exact congrArg (fun map => map.thenMap (header lower upper).lower.name) graph.lift_over
    | true => exact congrArg (fun map => map.thenMap (header lower upper).upper.name) graph.lift_over

/-- The rebound variable evaluates to the original classifier at
    every joint probe, without choosing any argument section. -/
theorem rebound_fresh (names : SignedNames lower upper) (X : Model (ends lower upper)) :
    (resolvedFresh lower upper).line.substitute ((rebound lower upper built names).chart X) =
      (wholeAt lower upper names X).line := by
  let head := header lower upper
  let terminal := matching (priorSite lower upper built) head (wholeAt lower upper names) X
  change (SignatureLexical.largeLine
    (genericCodeLine scope head.lower head.upper).codeIdentity
    (namedCodeProof (genericCodeLine scope head.lower head.upper))).substitute terminal.graph.lift = _
  rw [namedCodeProof_reads]
  exact (generic_reads lower upper terminal.graph).trans (congrArg MatchingLine.line
    (codeIdentityLine_graph head.lower head.upper terminal))

theorem rebound_selected (names : SignedNames lower upper) (X : Model (ends lower upper)) :
    ((resolvedFresh lower upper).line.substitute ((rebound lower upper built names).chart X)).substitute
      (select lower upper X.old) =
    (resolvedFresh lower upper).line.substitute ((bound lower upper).chart X) :=
  (congrArg (fun line => line.substitute (select lower upper X.old))
    (rebound_fresh lower upper built names X)).trans (selectedLine lower upper X)

section Based

private inductive Coordinate : Type u where
  | argument
  | clock

private def component : Coordinate.{u} → Shape (installed lower upper).paths
  | .argument => arity lower upper
  | .clock => external (installed lower upper).paths Clock

private abbrev presented := product (component lower upper)

private def pack : Morphism (cylinder (arity lower upper)) (presented lower upper) :=
  productLift (component lower upper) fun
    | .argument => forget _
    | .clock => clock _

private def unpack : Morphism (presented lower upper) (cylinder (arity lower upper)) where
  map _ := ⟨fun p => (p .argument, (p .clock).down), fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

/-- The original whole classifier now belongs to a generated universe
    arity on the rebound site, with its separate proof clock. -/
def codes : Universe (installed lower upper) where
  arity := presented lower upper
  generated := .products (component lower upper) fun
    | .argument => built
    | .clock => .fixed Clock
  observe X := ((unpack lower upper).map X).thenMap X.family.classify

abbrev display :=
  reindex (SignatureNativeResolvedCodeIdentityPathGeometry.display lower upper) (unpack lower upper)

abbrev motion :=
  reindexMotions (SignatureNativeResolvedCodeIdentityPathGeometry.display lower upper) (unpack lower upper)
    (SignatureNativeResolvedCodeIdentityPathGeometry.motion lower upper)

def displaySupport : EndpointSupport (installed lower upper) (display lower upper) :=
  reindexSupport (unpack lower upper) (SignatureNativeResolvedCodeIdentityPathGeometry.display lower upper)
    ((installed lower upper).generated_supported (codes lower upper built).generated)
    (cylinderSupported lower upper) (SignatureNativeResolvedCodeIdentityPathGeometry.displaySupport lower upper)

theorem display_names (X : Model (ends lower upper)) :
    ((display lower upper).family X).classify = (codes lower upper built).observe X :=
  classify_reindex X.family ((unpack lower upper).map X)

variable (names : SignedNames lower upper) {start motive method reached : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method reached (.variable 0))

private theorem reboundLine (X : Model (ends lower upper)) :
    (readLine X.family.classify) = found.selected.line.substitute ((rebound lower upper built names).chart X) :=
  (rebound_fresh lower upper built names X).symm.trans
    (congrArg (fun line => line.substitute ((rebound lower upper built names).chart X))
      (lexicalJ lower upper found))

def center : Center host (rebound lower upper built names) (codes lower upper built) start found.first where
  checked := found.startAt
  native := (SignatureNativePrefixCylinders.signed (arity lower upper) false).thenMap (pack lower upper)
  observes X :=
    (congrArg (fun line => line.endpoint false) (reboundLine lower upper built names found X)).trans
      (congrArg ((rebound lower upper built names).chart X).thenMap found.selected.left_face)

/-- The original written J can now use the genuine whole native proof
    at every resolved argument, with both actual premise binders. -/
def callPath : CallPath found (center lower upper built names found) where
  value := (genericClock lower upper).thenMap (pathMorphism (pack lower upper))
  starts := by
    apply Morphism.ext
    funext X
    apply Map.equal_of_apply_eq
    intro d point
    let path := readLine (Map.identityMap ((cylinder (arity lower upper)).space X))
    exact (((pack lower upper).map X).natural (path.value point) (CubeSub.close false)).trans
      (congrArg ((pack lower upper).map X).apply (path.end_at point false))
  observation := by
    intro X d point
    exact congrArg (fun line => line.value point) (reboundLine lower upper built names found X)

private abbrev atCenter := center lower upper built names found
private abbrev movingUpper :=
  (line (atCenter lower upper built names found)).thenMap (endpointMorphism (codes lower upper built).arity true)

private abbrev endpointDisplay := reindex (display lower upper) (movingUpper lower upper built names found)

private theorem endpoint_names (X : Model (ends lower upper)) :
    ((endpointDisplay lower upper built names found).family X).classify =
      ((opened (atCenter lower upper built names found)).chart X).thenMap
        (SignatureNativeCodeEndpointTransport.endpointCode found) :=
  (classify_reindex _ _).trans
    ((congrArg ((movingUpper lower upper built names found).map X).thenMap (display_names lower upper built X)).trans
      (Map.equal_of_apply_eq fun point => (chart_reached (atCenter lower upper built names found) X point).symm))

private def endpointMeaning : Meaning host (opened (atCenter lower upper built names found)) (.variable 1) :=
  ⟨Term.named (SignatureNativeCodeEndpointTransport.endpointCode found), SignatureNativeCodeEndpointTransport.opened_endpoint found,
    Action.ofEndpoint _ (endpointDisplay lower upper built names found) (endpoint_names lower upper built names found)⟩

private theorem endpoint_exact :
    (endpointMeaning lower upper built names found).endpoint = endpointDisplay lower upper built names found :=
  Action.ofEndpoint_exact _ _ (endpoint_names lower upper built names found)

/-- The moving code in motive slot one is read from the actual upper
    end of the opened whole proof and retains that display's matching. -/
def endpointRead : MatchingRead host (opened (atCenter lower upper built names found)) (.variable 1) :=
  ⟨Read.known (endpointMeaning lower upper built names found) ((endpoint_exact lower upper built names found).symm ▸
    reindexMotions (display lower upper) (movingUpper lower upper built names found) (motion lower upper)),
    (endpoint_exact lower upper built names found).symm ▸
      reindexSupport (movingUpper lower upper built names found) (display lower upper)
        ((installed lower upper).generated_supported (opened (atCenter lower upper built names found)).generated)
        ((installed lower upper).generated_supported (codes lower upper built).generated)
        (displaySupport lower upper built)⟩

/-- Use the checked lexical J method on the actual rebound site.
    Its prepared motive is the evaluated moving endpoint. -/
def prepareEndpoint (members : MemberReader host (rebound lower upper built names)) (same : motive = .variable 1) :
    Option ((backend : Backend (site := rebound lower upper built names) found) ×
      EndpointSupport (installed lower upper) backend.motiveRead.endpoint) := by
  subst motive
  let actual := endpointRead lower upper built names found
  exact SignatureNativeRawLocalizedCodeJPreparation.readWith found (atCenter lower upper built names found)
    (callPath lower upper built names found) members ⟨actual.code, actual.matching⟩

end Based

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityRebinding
