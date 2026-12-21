import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeInstalledCodePathSpineSupport
import CubicalSignatureNativeLocalizedPointSelection

namespace NatCubical.Glue.Sections.SignatureNativeResolvedInstalledCodePath

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsLargeGuardedFields (codeIdentityLine)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLineGeometry (Realized cylinderMap classify_reindex changeIdentity)
open SignatureNativeCodeLinePullbacks (readLine endpointMap)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeRegularRestriction (PreservesRegular)
open SignatureNativeInstalledUniverseSpines (Operands Operand parse)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeInstalledCodePathSpines (Program Entry Functions initial reachedRestriction LexicalPath lexicalPath lexicalPath_replays)
open SignatureNativeInstalledCodePathSpineSupport (cylinderSupported)
open SignatureNativeMixedHeadInstallation (freshGraph)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current}

/-- The installed code path over an arbitrary supported evaluated arity,
    with its independent clock and the original whole model motion. -/
structure Geometry (A : Shape Q.paths) where
  display : Endpoint (cylinder A)
  motion : Motions display
  matching : EndpointSupport Q display

namespace Geometry

variable {A : Shape Q.paths} (geometry : Geometry A)

def observe (X : Q.models.Obj) := (geometry.display.family X).classify

def whole (X : Q.models.Obj) : NamedLine (A.space X) russellUniverse.{u} :=
  readLine (geometry.observe X)

/-- The new inner clock of this line is independent of the outer native
    model motion. Its endpoints keep the original evaluated parameter. -/
def nativeLine (A : Shape Q.paths) : Morphism A (pathShape (cylinder A)) where
  map X :=
    let line := readLine (Map.identityMap ((cylinder A).space X))
    ⟨line.value, line.natural⟩
  natural f := Map.equal_of_apply_eq fun point => Prod.ext ((A.change f).natural point CubeSub.weaken).symm rfl
  preserves f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) ((constantMorphism A).preserves f)) rfl

theorem nativeLine_end (A : Shape Q.paths) (side : Bool) :
    (nativeLine A).thenMap (endpointMorphism (cylinder A) side) = signed A side :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (readLine (Map.identityMap ((cylinder A).space X))).end_at point side)

theorem observes_line (X : Q.models.Obj) {d : Nat} (point : (A.space X).At d) :
    (geometry.observe X).apply (((nativeLine A).map X).apply point) = (geometry.whole X).value point :=
  rfl

abbrev signedDisplay (side : Bool) := reindex geometry.display (signed A side)

abbrev signedMotion (side : Bool) := reindexMotions geometry.display (signed A side) geometry.motion

theorem signed_classifier (X : Q.models.Obj) (side : Bool) :
    ((geometry.signedDisplay side).family X).classify = (geometry.whole X).endpoint side :=
  classify_reindex (geometry.display.family X) (endpointMap (A.space X) side)

def signedSupport (supported : Q.Supported A) (side : Bool) : EndpointSupport Q (geometry.signedDisplay side) :=
  reindexSupport (signed A side) geometry.display supported (cylinderSupported supported) geometry.matching

end Geometry

section Terminal

variable {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)
  {A : Shape Q.paths} (entered : Morphism A ((reachedRestriction program route).shape program.terminalSite.input))

private def cylinderMapAlong {R T : Prefix B} (restriction : Restriction R T)
    {original : Shape R.paths} {caller : Shape T.paths} (arity : Morphism caller (restriction.shape original)) :
    Morphism (cylinder caller) (restriction.shape (cylinder original)) where
  map X := cylinderMap (arity.map X)
  natural f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.natural f)) rfl
  preserves f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.preserves f)) rfl

private def splitRestriction {R T U : Prefix B} (first : Restriction R T) (next : Restriction T U)
    (input : Shape R.paths) :
    Morphism ((first.thenDo next).shape input) (next.shape (first.shape input)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := ((Restriction.composeShape first next input).preserves f).symm

def cylinderArity : Morphism (cylinder A) (route.restriction.shape program.chosen.cylinderArity) :=
  (cylinderMapAlong (reachedRestriction program route) entered).thenMap
    (splitRestriction program.restriction route.restriction (cylinder program.terminalSite.input))

variable (keeps : PreservesRegular route.restriction) (supported : Q.Supported A)

/-- Preserve the original installed cylinder display, its motions and
    its chosen matching cones after all actual argument cuts. -/
def terminalRead : Geometry A :=
  let path := cylinderArity program route entered
  let family := endpoint route.restriction program.chosen.display
  ⟨reindex family path, reindexMotions family path (motions route.restriction program.chosen.motion),
    reindexSupport path family (cylinderSupported supported)
      (keeps.shapeSupport (SignatureNativeInstalledCodePathSpineSupport.cylinderArity program.chosen))
      (keeps.endpointSupport (SignatureNativeInstalledCodePathSpineSupport.display program.chosen))⟩

abbrev argumentMap (X : Q.models.Obj) :=
  (entered.map X).thenMap (program.terminalSite.chart ((reachedRestriction program route).functor.obj X))

def realized (X : Q.models.Obj) : Realized (changeIdentity program.header.identity (argumentMap program route entered X)) :=
  (program.chosen.whole (route.restriction.functor.obj X)).reindex (entered.map X)

theorem terminalRead_family (X : Q.models.Obj) :
    ((terminalRead program route entered keeps supported).display.family X) = (realized program route entered X).family :=
  congrArg (fun family => family.reindex (cylinderMap (entered.map X)))
    (program.chosen.display_family (route.restriction.functor.obj X))

/-- Reading the classifier of the whole cylinder recovers the original
    installed proof, evaluated at all of its actual written arguments. -/
theorem terminalRead_application (X : Q.models.Obj) :
    (terminalRead program route entered keeps supported).whole X =
      (codeIdentityLine program.header.lower program.header.upper
        (applyGraph program.opening ((reachedRestriction program route).functor.obj X)
          (freshGraph program.lowered (route.restriction.functor.obj X)))).line.substitute (entered.map X) :=
  (congrArg (fun family : Fibrant.{u+1,u} ((cylinder A).space X) => readLine family.classify)
    (terminalRead_family program route entered keeps supported X)).trans
    (((program.chosen.whole (route.restriction.functor.obj X)).reindex_line (entered.map X)).trans
      (congrArg (fun line => line.substitute (entered.map X))
        (program.application_reads (route.restriction.functor.obj X)).symm))

end Terminal

section Reader

variable (selection : Selection finish)

/-- The original lexical path whose entire name agrees at the selected
    section of the complete installed cylinder. -/
structure Read (source : RawTerm) where
  geometry : Geometry selection.resolution.arity
  lexical : LexicalPath host current source
  observes : ∀ X, (geometry.whole X).substitute (selection.select X) = lexical.line.substitute (finish.chart X)

private def proofLine {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

theorem Read.observesJ {source start motive method endpoint : RawTerm} (read : Read (host := host) selection source)
    (elimination : Elimination host current start motive method endpoint source) (X : Q.models.Obj) :
    (read.geometry.whole X).substitute (selection.select X) = elimination.selected.line.substitute (finish.chart X) := by
  have same : read.lexical.line = elimination.selected.line :=
    Option.some.inj (congrArg (fun value => value.bind proofLine)
      (read.lexical.checked.symm.trans elimination.selected_path_checked))
  exact (read.observes X).trans (congrArg (fun line => line.substitute (finish.chart X)) same)

def readGeometry (geometry : Geometry selection.resolution.arity) (source : RawTerm) :
    Option (Read (host := host) selection source) := by
  classical
  exact (lexicalPath host current source).bind fun lexical =>
    if names : ∀ X, (geometry.whole X).substitute (selection.select X) = lexical.line.substitute (finish.chart X) then
      some ⟨geometry, lexical, names⟩
    else none

theorem readGeometry_replays {source : RawTerm} (read : Read (host := host) selection source) :
    readGeometry selection read.geometry source = some read := by
  classical
  rw [readGeometry, lexicalPath_replays read.lexical, Option.bind_some, dite_eq_left read.observes]

variable (functions : Functions host finish) (operands : Operands host finish)

/-- Follow the stored installed function through the complete checked
    opening on the shared arity, then read the original raw path. -/
def readWithCuts (source : RawTerm) (arguments : List (Cut selection.resolution.toArgument)) :
    Option (Read (host := host) selection source) := by
  classical
  exact (parse source).bind fun (slot, original) =>
    if ordered : arguments.map (·.operand) = original then
      (functions.atAddress slot).bind fun entry =>
        let restriction := reachedRestriction entry.program entry.route
        let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
        (specialize selection.resolution.toArgument restriction coordinates operands entry.program.opening
          (initial entry.program entry.route entry.base) arguments).bind fun entered =>
            readGeometry selection (terminalRead entry.program entry.route entered entry.keepsRegular selection.supported) source
    else none

end Reader

end
end NatCubical.Glue.Sections.SignatureNativeResolvedInstalledCodePath
