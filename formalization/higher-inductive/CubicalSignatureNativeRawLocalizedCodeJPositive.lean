import CubicalSignatureNativePrefixResolvedCodeJOperand
import CubicalSignatureNativePrefixRawCodeElimination
import CubicalSignatureNativeGuardFibreCertificates
import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativeLocalizedFillerEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath arity actual externalCenter externalCallPath)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection)
open SignatureNativePrefixArityLimits (pullback pathShape endpointMorphism)
open SignatureNativePrefixShapePullbacks (compatibility_pullback path_pullback)
open SignatureNativePrefixFillerArities (fillers request lower)
open SignatureNativePrefixResolvedCodeJ (Method resolvedArgument)
open SignatureNativePrefixResolvedCodeJOperand (input forget operand uniform select read selected_read positive_selected applyBody applyMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixPositiveCodeProducers (Producer)
open SignatureNativeRawCodeFrontend (Read CodeSlots readProducer readProducer_replays)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {start motive method reached proof : RawTerm} (found : Elimination host scope start motive method reached proof)

/-- Represent the actual kernel-selected universe proof and the prepared
method. The chosen kernel filler need not be a strict native section. -/
structure Backend where
  codes : Universe P
  center : Center host site codes start found.first
  motiveRead : Meaning host (SignatureNativePrefixBasedCodeMotiveSite.opened center) motive
  motion : Motions motiveRead.endpoint
  methodRead : Method found center motiveRead motion
  path : CallPath found center

/-- When the original chart is itself a strict name into the fixed
Russell universe, the written proof determines both path inputs. -/
def Backend.ofExternal (lexical : Morphism site.input (external P.paths scope.total))
    (names : ∀ X, lexical.map X = site.chart X)
    (body : Meaning host (SignatureNativePrefixBasedCodeMotiveSite.opened (externalCenter found lexical names)) motive)
    (motion : Motions body.endpoint)
    (prepared : Method found (externalCenter found lexical names) body motion) : Backend (site := site) found :=
  ⟨Universe.external P, externalCenter found lexical names, body, motion, prepared, externalCallPath found lexical names⟩

variable (backend : Backend (site := site) found)

abbrev resultBase := actual found backend.center backend.path
abbrev resultDisplay := reindex backend.motiveRead.endpoint (resultBase found backend)
abbrev resultTotal := pulledTotal backend.motiveRead.endpoint backend.motion (resultBase found backend)
abbrev resultProjection := pulledProjection backend.motiveRead.endpoint backend.motion (resultBase found backend)

abbrev occurrence := input found backend.center backend.motiveRead backend.motion backend.methodRead backend.path
abbrev operandMap := operand found backend.center backend.motiveRead backend.motion backend.methodRead backend.path

/-- The entire filler resolution computes the member in its actual
pulled result family over the original checked occurrence. -/
def roof : Roof site.input (resultTotal found backend) where
  resolution := ⟨occurrence found backend, forget found backend.center backend.motiveRead backend.motion backend.methodRead backend.path,
    uniform found backend.center backend.motiveRead backend.motion backend.methodRead backend.path⟩
  read := operandMap found backend

abbrev selection (X : P.models.Obj) := select found backend.center backend.motiveRead backend.motion backend.methodRead backend.path X

theorem selection_base (X : P.models.Obj) :
    (selection found backend X).thenMap ((roof found backend).resolution.toArgument.map X) = Map.identityMap _ := rfl

theorem selected_evaluates (X : P.models.Obj) :
    (evaluateLocalized X).map (roof found backend).localizedMap =
      Carrier.graph ((selection found backend X).thenMap ((operandMap found backend).map X)) :=
  evaluate_section (roof found backend) X (selection found backend X) (selection_base found backend X)

abbrev ownCode : Term scope.total russellUniverse.{u} := Term.named (jCode found)
abbrev decodedRead := read found backend.center backend.motiveRead backend.motion backend.methodRead backend.path

theorem selected_reads (X : P.models.Obj) :
    (selection found backend X).thenMap (decodedRead found backend X) = (site.chart X).thenMap (jMember found).term.name :=
  selected_read found backend.center backend.motiveRead backend.motion backend.methodRead backend.path X

private def supportedPullback {L R D : Shape P.paths} (left : Morphism L D) (right : Morphism R D)
    (first : P.Supported L) (next : P.Supported R) (base : P.Supported D) : P.Supported (pullback left right) :=
  fun a b fib => compatibility_pullback (P.pullback a b fib).1.cone left right (first a b fib) (next a b fib) (base a b fib)

private def supportedPath {S : Shape P.paths} (support : P.Supported S) : P.Supported (pathShape S) :=
  fun a b fib => path_pullback (P.pullback a b fib).1.cone (support a b fib)

private def supportedFiller {S V Q : Shape P.paths} (over : Morphism V Q) (cap : Morphism S V)
    (trace : Morphism S (pathShape Q)) (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
    (source : P.Supported S) (values : P.Supported V) (base : P.Supported Q) : P.Supported (fillers over cap trace starts) :=
  supportedPullback (request over cap trace starts) (lower over) source (supportedPath values)
    (supportedPullback over (endpointMorphism Q false) values (supportedPath base) base)

variable (motiveSupport : EndpointSupport P backend.motiveRead.endpoint)

private abbrev openedSupport : P.Supported (arity backend.center) :=
  P.generated_supported (SignatureNativePrefixBasedCodeMotiveSite.opened backend.center).generated

def occurrenceSupported : P.Supported (occurrence found backend) :=
  supportedPullback (resultBase found backend)
    (resolvedArgument found backend.center backend.motiveRead backend.motion backend.methodRead)
    (P.generated_supported site.generated) (supportedFiller _ _ _ _ (openedSupport found backend) motiveSupport
      (openedSupport found backend)) (openedSupport found backend)

def resultSupported : P.Supported (resultTotal found backend) :=
  reindexSupport (resultBase found backend) backend.motiveRead.endpoint (P.generated_supported site.generated)
    (openedSupport found backend) motiveSupport

section Positive

variable {function : RawTerm}

/-- There is no dependency on a strict lift of the original J value.
The dependent producer is interpreted on the whole computed binder. -/
structure Body (producer : Producer host scope function)
    (fits : producer.change.thenMap producer.domain.name = (ownCode found).name) where
  endpoint : Endpoint (resultTotal found backend)
  motion : Motions endpoint
  reads : ∀ X, ((applyBody found backend.center backend.motiveRead backend.motion backend.methodRead backend.path endpoint).family X).classify =
    (decodedRead found backend X).thenMap (producer.genericCode (ownCode found) fits).name

structure Application (function : RawTerm) where
  producer : Producer host scope function
  fits : producer.change.thenMap producer.domain.name = (ownCode found).name
  chosen : MemberAt (ownCode found).name
  converted : host.identity.member (jMember found) = some chosen
  body : Body found backend producer fits

namespace Application

variable {found backend} (application : Application found backend function)

abbrev result := application.producer.resultCode (ownCode found) application.fits application.chosen

abbrev endpoint := applyBody found backend.center backend.motiveRead backend.motion backend.methodRead backend.path application.body.endpoint

abbrev motion : Motions application.endpoint :=
  applyMotions found backend.center backend.motiveRead backend.motion backend.methodRead backend.path
    application.body.endpoint application.body.motion

theorem checked : RawTerm.code host scope (.positiveApply function (.codeJ start motive method reached proof)) =
    some application.result :=
  application.producer.result_checked (ownCode found) application.fits application.chosen found.checks (jErased found) application.converted

theorem selected (X : P.models.Obj) : (application.endpoint.family X).reindex (selection found backend X) =
    Russell.decodeFibrant ((site.chart X).thenMap application.result.name) := by
  let family := (application.endpoint.family X).reindex (selection found backend X)
  have names : family.classify = (site.chart X).thenMap application.result.name :=
    (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
      ((congrArg (selection found backend X).thenMap (application.body.reads X)).trans
        (positive_selected found backend.center backend.motiveRead backend.motion backend.methodRead backend.path
          application.producer application.fits application.converted X).2)
  exact (Russell.decodeFibrant_classify family).symm.trans (congrArg Russell.decodeFibrant names)

def certificate (support : EndpointSupport P backend.motiveRead.endpoint)
    (certified : FibreCertificate (P := P) application.body.endpoint application.body.motion) :
    FibreCertificate (P := P) application.endpoint application.motion :=
  certified.reindex (operandMap found backend) (occurrenceSupported found backend support) (resultSupported found backend support)

end Application

abbrev BodyReader (function : RawTerm) := (producer : Producer host scope function) →
  (fits : producer.change.thenMap producer.domain.name = (ownCode found).name) → Option (Body found backend producer fits)

/-- Run the original producer lookup and kernel member conversion, then
read its generic body on the genuine resolved argument. -/
def readWith (function : RawTerm) (body : BodyReader found backend function) : Option (Application found backend function) := by
  classical
  exact (readProducer host scope function).bind fun producer =>
    if fits : producer.change.thenMap producer.domain.name = (ownCode found).name then
      (host.identity.member (jMember found)).attach.bind fun selected =>
        (body producer fits).map fun read => ⟨producer, fits, selected.val, selected.property, read⟩
    else none

theorem readWith_replays (function : RawTerm) (body : BodyReader found backend function)
    (application : Application found backend function)
    (checked : body application.producer application.fits = some application.body) :
    readWith found backend function body = some application := by
  classical
  unfold readWith
  rw [readProducer_replays application.producer, Option.bind_some, dite_eq_left application.fits,
    Option.attach_eq_some _ ⟨application.chosen, application.converted⟩]
  simp only [Option.bind_some, checked, Option.map_some]

end Positive

end
end NatCubical.Glue.Sections.SignatureNativeRawLocalizedCodeJPositive
