import CubicalSignatureNativeResolvedInstalledCodePath
import CubicalSignatureNativeResolvedInstalledCode
import CubicalSignatureNativeSupportedBasedCodeMotive

namespace NatCubical.Glue.Sections.SignatureNativeResolvedInstalledMotiveInputs

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeInstalledCodePathSpineSupport (cylinderSupported)
open SignatureNativeInstalledCodePathSpines (LexicalPath lexicalPath)
open SignatureNativeResolvedInstalledCodePath (Geometry)
open SignatureNativeRawLocalizedCodeJInstalledProducer (TerminalRead)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath)
open SignatureNativePrefixCodeJSource (Elimination)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} (site : Site P scope)

/-- A code path on a supported caller's full lexical chart. Earlier
    resolved fillers can be retained as part of that very caller. -/
structure PathRead (source : RawTerm) where
  geometry : Geometry site.input
  lexical : LexicalPath host scope source
  observes : ∀ X, (geometry.whole X) = lexical.line.substitute (site.chart X)

def readPath (geometry : Geometry site.input) (source : RawTerm) : Option (PathRead (host := host) site source) := by
  classical
  exact (lexicalPath host scope source).bind fun lexical =>
    if observed : ∀ X, geometry.whole X = lexical.line.substitute (site.chart X) then
      some ⟨geometry, lexical, observed⟩
    else none

namespace PathRead

variable {site} {source : RawTerm} (read : PathRead (host := host) site source)

private def proofLine {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type proof => some (SignatureLexical.largeLine type proof)
  | _ => none

def codes : Universe P :=
  ⟨cylinder site.input, cylinderSupported site.supported, read.geometry.observe⟩

variable {start motive method reached : RawTerm} (found : Elimination host scope start motive method reached source)

theorem observedJ (X : P.models.Obj) : read.geometry.whole X = found.selected.line.substitute (site.chart X) := by
  have same : read.lexical.line = found.selected.line :=
    Option.some.inj (congrArg (fun value => value.bind proofLine) (read.lexical.checked.symm.trans found.selected_path_checked))
  exact (read.observes X).trans (congrArg (fun line => line.substitute (site.chart X)) same)

/-- The genuine starting code evaluates at the lower end of the entire
    installed cylinder on the later caller's reached arity. -/
def center : Center site read.codes found.first where
  native := signed site.input false
  observes X :=
    (congrArg (fun line => line.endpoint false) (read.observedJ found X)).trans
      (congrArg (site.chart X).thenMap found.selected.left_face)

/-- The later J consumes the original installed proof on its whole
    supported caller, retaining both the inner clock and outer motion. -/
def callPath : CallPath found (read.center found) where
  value := Geometry.nativeLine site.input
  starts := Geometry.nativeLine_end site.input false
  observation X {_} point := congrArg (fun line => line.value point) (read.observedJ found X)

end PathRead

/-- A stored terminal universe on the full supported caller's chart,
    including its original motions and declaration certificate. -/
structure CodeRead (source : RawTerm) where
  native : TerminalRead site.input
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  observes : ∀ X, (native.endpoint.family X).classify = (site.chart X).thenMap code.name

def readCode (native : TerminalRead site.input) (source : RawTerm) : Option (CodeRead (host := host) site source) := by
  classical
  exact (RawTerm.code host scope source).attach.bind fun code =>
    if observed : ∀ X, (native.endpoint.family X).classify = (site.chart X).thenMap code.val.name then
      some ⟨native, code.val, code.property, observed⟩
    else none

namespace CodeRead

variable {site} {source : RawTerm} (read : CodeRead (host := host) site source)

def codes : Universe P := ⟨site.input, site.supported, fun X => (read.native.endpoint.family X).classify⟩

/-- Use the actual code emitted by the installed producer as the later
    start on this supported arity. -/
def center {motive method reached proof : RawTerm} (found : Elimination host scope source motive method reached proof) :
    Center site read.codes found.first where
  native := Morphism.id site.input
  observes X := (read.observes X).trans (congrArg (site.chart X).thenMap
    (congrArg Term.name (Option.some.inj (read.checked.symm.trans found.startAt))))

end CodeRead

end
end NatCubical.Glue.Sections.SignatureNativeResolvedInstalledMotiveInputs
