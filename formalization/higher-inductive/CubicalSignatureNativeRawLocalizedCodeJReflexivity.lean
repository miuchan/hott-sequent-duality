import CubicalSignatureNativeRawLocalizedCodeJPreparation
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeCodeEndpointTransport
import CubicalSignatureNativeMotiveMatching

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJReflexivity

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Synthesized Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalReflexivityRecheck (codeReflexivity code_cube)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (constantMorphism endpointMorphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened line chart_reached actual refl)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawReflexivity (code_checked)
open SignatureNativeRawLocalizedCodeJPreparation (SupportedMotive OpenedMotiveReader readOpened)
open SignatureNativeRawLocalizedCodeJPositive (Backend)
open SignatureNativeCodeEndpointTransport (endpointCode opened_endpoint)

universe u

noncomputable section
set_option maxHeartbeats 1400000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {annotation start motive method reached : RawTerm} (read : Read host site annotation)
  (found : Elimination host scope start motive method reached (.codeRefl annotation))

private abbrev represented := read.tree.evaluate

private abbrev reflected := SignatureLexical.largeLine (CodeIdentity.reflexive (represented read).code.name)
  (codeReflexivity (represented read).code)

private def lineOf {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type value => some (SignatureLexical.largeLine type value)
  | _ => none

/-- The code eliminator retains the entire lexical line of the literal
reflexivity proof. Endpoint conversions keep this proof unchanged. -/
theorem selected_line : found.selected.line = reflected read := by
  have accepted : (RawTerm.elaborate host scope (.codeRefl annotation)).bind Value.eraseCore =
      some (.codePath (CodeIdentity.reflexive (represented read).code.name) (codeReflexivity (represented read).code)) := by
    rw [code_checked (represented read)]
    rfl
  exact Option.some.inj (congrArg (fun input => input.bind lineOf) (found.selected_path_checked.symm.trans accepted))

private theorem start_name : (represented read).code.name = found.first.name :=
  (congrArg (fun exactLine => exactLine.endpoint false) (selected_line read found)).symm.trans found.selected.left_face

/-- Observe the actual checked classifier on the reached native arity. -/
def codes : Universe P :=
  ⟨site.input, site.generated, fun X => ((represented read).endpoint.family X).classify⟩

def center : Center host site (codes read) start found.first where
  checked := found.startAt
  native := Morphism.id site.input
  observes X := (Russell.classify_decodeFibrant _).trans (congrArg (site.chart X).thenMap (start_name read found))

/-- The actual reached arity has a strict constant-path map, including
its full native motion. That map reads the unmodified kernel proof. -/
def callPath : CallPath found (center read found) where
  value := constantMorphism site.input
  starts := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    restrict_weaken_close (site.input.space X) point false)
  observation X {_} point := by
    change ((represented read).endpoint.family X).classify.apply ((site.input.space X).restrict point CubeSub.weaken) = _
    exact (((represented read).endpoint.family X).classify.natural point CubeSub.weaken).symm.trans
      ((congrArg (fun value => russellUniverse.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply point) (Russell.classify_decodeFibrant ((site.chart X).thenMap (represented read).code.name)))).trans
        ((code_cube (represented read).code ((site.chart X).apply point)).symm.trans
          (congrArg (fun exactLine => exactLine.value ((site.chart X).apply point)) (selected_line read found).symm)))

theorem actual_reflexivity : actual found (center read found) (callPath read found) = refl (center read found) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext (Prod.ext rfl rfl))

section Endpoint

private abbrev upper := (line (center read found)).thenMap (endpointMorphism site.input true)

private abbrev pulled := reindex (represented read).endpoint (upper read found)

private theorem names (X : P.models.Obj) :
    ((pulled read found).family X).classify = ((opened (center read found)).chart X).thenMap (endpointCode found) :=
  (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
    (Map.equal_of_apply_eq fun point => (chart_reached (center read found) X point).symm)

private def endpointMeaning : Meaning host (opened (center read found)) (.variable 1) :=
  ⟨Term.named (endpointCode found), opened_endpoint found,
    Action.ofEndpoint (opened (center read found)) (pulled read found) (names read found)⟩

private theorem endpoint_exact : (endpointMeaning read found).endpoint = pulled read found :=
  Action.ofEndpoint_exact _ _ (names read found)

/-- The new code in the motive has the family and whole motion of the
actual upper end of its based path. -/
def endpointRead : Read host (opened (center read found)) (.variable 1) :=
  Read.known (endpointMeaning read found) ((endpoint_exact read found).symm ▸
    reindexMotions (represented read).endpoint (upper read found) (read.tree.motions read.leaves))

def endpointSupport (matching : EndpointSupport P (represented read).endpoint) :
    EndpointSupport P (endpointRead read found).tree.evaluate.endpoint :=
  (endpoint_exact read found).symm ▸ reindexSupport (upper read found) (represented read).endpoint
    (P.generated_supported (opened (center read found)).generated) (P.generated_supported site.generated) matching

def supportedEndpoint (same : motive = .variable 1) (matching : EndpointSupport P (represented read).endpoint) :
    SupportedMotive found (center read found) := by
  subst motive
  exact ⟨endpointRead read found, endpointSupport read found matching⟩

end Endpoint

section Prepare

variable (choices : Choices B host) (slots : CodeSlots host site) (supported : Option (SupportedSlots slots))
  (codesAt : (source : RawTerm) → Option (Read host site source)) (members : MemberReader host site)
  (motives : OpenedMotiveReader host site)

def endpointMotive (sourceRead : Read host site annotation)
    (found : Elimination host scope start motive method reached (.codeRefl annotation)) :
    Option (SupportedMotive found (center sourceRead found)) :=
  let atCenter := center sourceRead found
  (SignatureNativeRawLocalizedCodeJPreparation.slotMatching choices slots supported sourceRead).bind fun matching =>
    let endpoint : SignatureNativeMotiveMatching.MatchingRead host (opened atCenter) (.variable 1) :=
      ⟨endpointRead sourceRead found, endpointSupport sourceRead found matching⟩
    (readOpened found atCenter motives
      (SignatureNativeRawLocalizedCodeJPreparation.matchingSlots found atCenter choices slots supported endpoint)).map fun actual =>
        ⟨actual.code, actual.matching⟩

/-- Read the literal code with its reached geometry, then interpret
the motive at the actual based path opening. A certified new endpoint
can also occur under nested external products. -/
def prepareAt (sourceRead : Read host site annotation)
    (found : Elimination host scope start motive method reached (.codeRefl annotation)) :
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint) :=
  let atCenter := center sourceRead found
  let path := callPath sourceRead found
  let fromEndpoint := (endpointMotive choices slots supported motives sourceRead found).bind
    (SignatureNativeRawLocalizedCodeJPreparation.readWith found atCenter path members)
  fromEndpoint.orElse fun _ => SignatureNativeRawLocalizedCodeJPreparation.read found atCenter path members choices slots supported

def prepare : {start motive method reached proof : RawTerm} → (found : Elimination host scope start motive method reached proof) →
    Option ((backend : Backend (site := site) found) × EndpointSupport P backend.motiveRead.endpoint)
  | _, _, _, _, .codeRefl annotation, found =>
    (codesAt annotation).bind fun sourceRead => prepareAt choices slots supported members motives sourceRead found
  | _, _, _, _, _, _ => none

theorem prepare_replays (sourceRead : Read host site annotation)
    (found : Elimination host scope start motive method reached (.codeRefl annotation))
    (source : codesAt annotation = some sourceRead) :
    prepare choices slots supported codesAt members motives found = prepareAt choices slots supported members motives sourceRead found := by
  simp only [prepare, source, Option.bind_some]

end Prepare

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJReflexivity
