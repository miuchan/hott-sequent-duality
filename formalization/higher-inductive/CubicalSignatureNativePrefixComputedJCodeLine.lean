import CubicalSignatureNativePrefixComputedJEndpoints
import CubicalSignatureNativePrefixComputedCodeIdentitySource
import CubicalSignatureNativePrefixCodeLineEndpointMatching

namespace NatCubical.Glue.Sections.SignatureNativePrefixComputedJCodeLine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsTerminalFields (genericCodeLine)
open SignatureLexicalTypeClosure (Value)
open SignatureBoundUniverseReplay (namedCodeProof)
open SignatureNativeCodeLinePullbacks (lineFamily)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths interpretedArrow)
open SignatureNativePrefixCodeLineLimits (PathReady extendedCarrier)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixComputedJEndpoints (EvaluationAt)
open SignatureNativePrefixComputedCodeIdentitySource (Action readHeader readHeader_replays realized)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {scope : Scope.{u}} (host : Host.{u}) (site : Site paths scope)

/-- A genuine universe output from a positive cut with a checked eliminator
    operand, together with its interpretation at every actual old model. -/
structure Computed where
  producer : RawTerm
  start : RawTerm
  motive : RawTerm
  method : RawTerm
  point : RawTerm
  proof : RawTerm
  arity : Shape paths
  earlier : Endpoint arity
  evaluation : Morphism site.input arity
  checked : ∀ X, EvaluationAt (host := host) (producer := producer) (start := start) (motive := motive)
    (method := method) (point := point) (proof := proof) site earlier evaluation X

namespace Computed

variable {host site} (source : Computed host site)

def written : RawTerm :=
  .positiveApply source.producer (.codeJ source.start source.motive source.method source.point source.proof)

abbrev endpoint : Endpoint site.input :=
  SignatureNativePrefixComputedJEndpoints.endpoint site source.earlier source.evaluation source.checked

/-- The lexical source can be checked even if the old model category is empty. -/
structure Read where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source.written = some code

namespace Read

variable {source} (input : source.Read)

def atModel (source : Computed host site) (X : C.Obj) : source.Read :=
  ⟨(source.checked X).checked.code, (source.checked X).source_reads⟩

theorem code_eq (X : C.Obj) : (source.checked X).checked.code = input.code :=
  Option.some.inj ((source.checked X).source_reads.symm.trans input.checked)

theorem classifier (X : C.Obj) :
    (source.endpoint.family X).classify = (site.chart X).thenMap input.code.name :=
  (SignatureNativePrefixComputedJEndpoints.endpoint_classifier site source.earlier source.evaluation source.checked X).trans
    (congrArg (fun code : Term scope.total russellUniverse.{u} => (site.chart X).thenMap code.name) (input.code_eq X))

/-- Use the existing lexical interpretation. The computed names transport
    the strict fibre maps of the actual earlier endpoint. -/
def action : Action site input.code :=
  Action.ofEndpoint site source.endpoint input.classifier

theorem action_exact : input.action.endpoint = source.endpoint :=
  Action.ofEndpoint_exact site source.endpoint input.classifier

theorem inheritedPaths (chosen : ExactPaths source.earlier) : ExactPaths input.action.endpoint :=
  input.action_exact.symm ▸
    SignatureNativePrefixComputedJEndpoints.endpoint_exactPaths site source.earlier source.evaluation source.checked chosen

def matching {X Y : C.Obj} (f : C.Hom X Y)
    (original : UniformFillers (over := matchingMap (interpretedArrow source.earlier f)) Cofibrations.original) :
    UniformFillers (over := matchingMap (interpretedArrow input.action.endpoint f)) Cofibrations.original :=
  let same := input.action_exact.trans
    (SignatureNativePrefixComputedJEndpoints.endpoint_eq site source.earlier source.evaluation source.checked)
  same.symm ▸ SignatureNativePrefixCodeLineEndpointMatching.uniform source.earlier source.evaluation f original

end Read
end Computed

section Pair

variable {host site} {lower upper : Computed host site} (low : lower.Read) (high : upper.Read)

def header : Header host scope lower.written upper.written :=
  ⟨low.code, high.code, low.checked, high.checked⟩

theorem header_reads :
    readHeader host scope lower.written upper.written = some (header low high) :=
  readHeader_replays host scope lower.written upper.written (header low high)

theorem raw_checks :
    RawType.elaborate host scope (.codeIdentity lower.written upper.written) = some (header low high).type :=
  (header low high).checked

theorem signature_checks :
    checkSignature host scope [.codeIdentity lower.written upper.written] =
      some (scope.bind (header low high).type) := by
  change (RawType.elaborate host scope (.codeIdentity lower.written upper.written)).bind
    (fun type => some (scope.bind type)) = _
  rw [raw_checks low high]
  rfl

abbrev ends : Bool → Endpoint site.input :=
  SignatureNativePrefixComputedCodeIdentitySource.endpoints site (header low high) low.action high.action

theorem selected_ends (side : Bool) :
    ends low high side = (if side then upper.endpoint else lower.endpoint) := by
  cases side
  · exact low.action_exact
  · exact high.action_exact

variable (lowerPaths : ExactPaths lower.earlier) (upperPaths : ExactPaths upper.earlier)

include lowerPaths upperPaths in
theorem exactPaths (side : Bool) : ExactPaths (ends low high side) := by
  cases side
  · exact low.inheritedPaths lowerPaths
  · exact high.inheritedPaths upperPaths

include lowerPaths upperPaths in
theorem pathReady {X Y : Model (ends low high)} (f : Arrow X Y) : PathReady f :=
  SignatureNativePrefixCodeLineEndpointPaths.ready f (exactPaths low high lowerPaths upperPaths)

abbrev installedPaths : Paths (extendedCarrier (ends low high)) :=
  fun {_ _} f => SignatureNativePrefixComputedCodeIdentitySource.installedPaths site (header low high)
    low.action high.action (pathReady low high lowerPaths upperPaths) f

/-- Bind the written code identity in the original lexical scope. Its
    model is the actual constrained whole-cylinder family. -/
def bind : Site (installedPaths low high lowerPaths upperPaths) (scope.bind (header low high).type) :=
  SignatureNativePrefixComputedCodeIdentitySource.bind site (header low high) low.action high.action
    (pathReady low high lowerPaths upperPaths)

theorem fresh_checked :
    (RawTerm.elaborate host (scope.bind (header low high).type) (.variable 0)).bind Value.eraseCore =
      some (.codePath (genericCodeLine scope low.code high.code).codeIdentity
        (namedCodeProof (genericCodeLine scope low.code high.code))) :=
  SignatureNativePrefixComputedCodeIdentitySource.fresh_checked (header low high)

variable (X : Model (ends low high))

theorem bind_old :
    ((bind low high lowerPaths upperPaths).chart X).thenMap (baseProjection (scope := scope) (header low high).type) =
      site.chart X.old :=
  SignatureNativePrefixComputedCodeIdentitySource.bind_old site (header low high) low.action high.action
    (pathReady low high lowerPaths upperPaths) X

theorem bind_reads :
    (genericCodeLine scope low.code high.code).substitute ((bind low high lowerPaths upperPaths).chart X) =
      (realized site (header low high) low.action high.action X).line :=
  SignatureNativePrefixComputedCodeIdentitySource.bind_reads site (header low high) low.action high.action
    (pathReady low high lowerPaths upperPaths) X

/-- Decoding the whole fresh-variable read returns the original chosen
    cylinder family and its Kan operation. -/
theorem bind_family :
    lineFamily ((genericCodeLine scope low.code high.code).substitute ((bind low high lowerPaths upperPaths).chart X)) =
      X.family :=
  (congrArg lineFamily (bind_reads low high lowerPaths upperPaths X)).trans
    (realized site (header low high) low.action high.action X).line_family

theorem bind_end (side : Bool) :
    ((genericCodeLine scope low.code high.code).substitute ((bind low high lowerPaths upperPaths).chart X)).endpoint side =
      ((ends low high side).family X.old).classify := by
  exact (SignatureNativePrefixComputedCodeIdentitySource.bind_end site (header low high) low.action high.action
    (pathReady low high lowerPaths upperPaths) X side).trans
    (SignatureNativePrefixComputedCodeIdentitySource.endpoints_name site (header low high) low.action high.action
      X.old side).symm

end Pair
end
end NatCubical.Glue.Sections.SignatureNativePrefixComputedJCodeLine
