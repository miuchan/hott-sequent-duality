import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeRawLocalizedCodeJInstalledProducer
import CubicalSignatureNativeLocalizedPointSelection

namespace NatCubical.Glue.Sections.SignatureNativeResolvedInstalledCode

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeInstalledUniverseSpines (Functions Operands parse reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeRawLocalizedCodeJInstalledProducer (TerminalRead terminalRead)
open SignatureNativeLocalizedPointSelection (Selection Named checked)
open SignatureNativeLocalizedDecodedPoint (resolved)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (selection : Selection site)

/-- Keep the actual installed terminal universe on the entire shared
    arity and the ordinary lexical code at its selected argument. -/
structure Read (source : RawTerm) where
  native : TerminalRead selection.resolution.arity
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  observes : Named selection native.endpoint code

namespace Read

variable {selection} {source : RawTerm} (read : Read (host := host) selection source)

abbrev display := read.native.endpoint
abbrev motion := read.native.motion
abbrev matching : EndpointSupport P read.display := read.native.certificate.support

def observe (X : P.models.Obj) := (read.display.family X).classify

/-- Code J reads the same selected starting classifier as the original
    typed installed application after all of its localized arguments. -/
theorem observes_start {motive method reached proof : RawTerm}
    (elimination : Elimination host scope source motive method reached proof) (X : P.models.Obj) :
    (selection.select X).thenMap (read.observe X) = (site.chart X).thenMap elimination.first.name := by
  have code := congrArg Term.name (Option.some.inj (read.checked.symm.trans elimination.startAt))
  exact (SignatureNativeCodeLineGeometry.classify_reindex (read.display.family X) (selection.select X)).symm.trans
    ((read.observes X).trans (congrArg (site.chart X).thenMap code))

def resolved : ResolvedEndpoint host site source :=
  SignatureNativeLocalizedDecodedPoint.resolved
    (SignatureNativeLocalizedPointSelection.checked selection read.display read.motion read.native.certificate read.checked read.observes)

end Read

def readTerminal (native : TerminalRead selection.resolution.arity) (source : RawTerm) :
    Option (Read (host := host) selection source) := by
  classical
  exact (RawTerm.code host scope source).attach.bind fun code =>
    if named : Named selection native.endpoint code.val then
      some ⟨native, code.val, code.property, named⟩
    else none

theorem readTerminal_replays {source : RawTerm} (read : Read (host := host) selection source) :
    readTerminal selection read.native source = some read := by
  classical
  rw [readTerminal, Option.attach_eq_some _ ⟨read.code, read.checked⟩, Option.bind_some, dite_eq_left read.observes]

variable (functions : Functions host site) (operands : Operands host site)

/-- Read the full installed universe-valued application on the actual
    shared result arity, with all localized cuts at their written positions. -/
def readWithCuts (source : RawTerm) (arguments : List (Cut selection.resolution.toArgument)) :
    Option (Read (host := host) selection source) := by
  classical
  exact (parse source).bind fun (slot, original) =>
    if ordered : arguments.map (·.operand) = original then
      (functions.atAddress slot).bind fun entry =>
        let restriction := reachedRestriction entry.program entry.route
        let coordinates := entry.program.coordinates.thenDo entry.route.coordinates
        (specialize selection.resolution.toArgument restriction coordinates operands entry.program.steps
          (initialCursor entry.program entry.route entry.base) arguments).bind fun entered =>
            readTerminal selection (terminalRead entry.program entry.route entered selection.supported) source
    else none

end
end NatCubical.Glue.Sections.SignatureNativeResolvedInstalledCode
