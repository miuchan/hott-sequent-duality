import CubicalSignatureNativeInstalledCodePathSpines
import CubicalSignatureNativePrefixCodeLineEndpointReindex

namespace NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineSupport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport cones)
open SignatureNativePrefixCylinders (cylinder cylinder_pullback signed)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeInstalledUniverseSpines (Cursor)
open SignatureNativeInstalledCodePathSpines (Terminal Program Packet reachedRestriction specializedDisplay)
open SignatureNativeRetainedWrittenBoundaries (endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope current : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths current}

/-- A supported arity keeps its actual selected pullbacks after adding the clock. -/
def cylinderSupported {S : Shape P.paths} (known : P.Supported S) : P.Supported (cylinder S) :=
  fun a b fib => cylinder_pullback S (P.pullback a b fib).1.cone (known a b fib)

section Terminal

variable {first last : RawTerm} {header : Header host scope first last} (chosen : Terminal site header)

/-- The actual installed whole family uses the chosen whole cone on every probe. -/
def display : EndpointSupport chosen.leaf.next chosen.display := by
  cases chosen with
  | evaluated data =>
    exact SignatureNativeMixedCodeLineExtension.whole_supportedWith P
      (endpoints site header data.lower data.upper) data.units (fun f => ready f data.paths)
      (cones P _ (P.generated_supported site.generated) data.matching data.kan)
  | named data =>
    exact SignatureNativeMixedCodeLineNamedExtension.wholeSupported P data.ends data.terminal
      data.motion data.named data.limits

/-- The installed cylinder arity keeps the earlier arity cone selected by the leaf. -/
def cylinderArity : chosen.leaf.next.Supported chosen.cylinderArity := by
  cases chosen with
  | evaluated data | named data =>
    intro X Y Z a b fib
    exact cylinderSupported (P.generated_supported site.generated) a.native.old b.native.old fib.1

end Terminal

section Specialization

variable {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)
  (reached : Cursor (reachedRestriction program route) program.terminalSite finish)

/-- Specializing the installed family needs support of the retained
    target cylinder and endpoint along the actual restriction. -/
def specialized
    (retainArity : program.head.next.Supported program.chosen.cylinderArity →
      Q.Supported (route.restriction.shape program.chosen.cylinderArity))
    (retainDisplay : EndpointSupport program.head.next program.chosen.display →
      EndpointSupport Q (endpoint route.restriction program.chosen.display)) :
    EndpointSupport Q (specializedDisplay program route reached) :=
  reindexSupport (SignatureNativeInstalledCodePathSpines.cylinderArity program route reached)
    (endpoint route.restriction program.chosen.display) (cylinderSupported (Q.generated_supported finish.generated))
    (retainArity (cylinderArity program.chosen)) (retainDisplay (display program.chosen))

end Specialization

/-- A call immediately after installation needs no additional restriction witness. -/
def fresh {written : RawType} (program : Program host site written)
    (reached : Cursor (reachedRestriction program (Route.identity program.head.bound))
      program.terminalSite program.head.bound) :
    EndpointSupport program.head.next (specializedDisplay program (Route.identity program.head.bound) reached) :=
  specialized program (Route.identity program.head.bound) reached (fun known => known) (fun known => known)

/-- Every normally read packet carries the ancestry of its chosen
    regular pullbacks through all subsequent declarations and openings. -/
def ofPacket {source : RawTerm} (packet : Packet host finish source) : EndpointSupport Q packet.display :=
  specialized packet.entry.program packet.entry.route packet.value.reached
    packet.entry.keepsRegular.shapeSupport packet.entry.keepsRegular.endpointSupport

/-- Either signed restriction of a supported caller display preserves its matching cone. -/
def signedDisplay {source : RawTerm} (packet : Packet host finish source) (known : EndpointSupport Q packet.display)
    (side : Bool) : EndpointSupport Q (packet.signedDisplay side) :=
  reindexSupport (signed finish.input side) packet.display (Q.generated_supported finish.generated)
    (cylinderSupported (Q.generated_supported finish.generated)) known

end
end NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineSupport
