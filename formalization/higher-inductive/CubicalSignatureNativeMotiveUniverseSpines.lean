import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativePrefixBasedCodeMotiveSite

namespace NatCubical.Glue.Sections.SignatureNativeMotiveUniverseSpines

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center opened prior)
open SignatureNativeInstalledUniverseSpines (Entry Functions)
open SignatureNativeFreshPositiveUniverseTape (Route)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {U : Universe P}
  {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
  (center : Center host site U source code)

/-- The code motive opens two lexical slots over the same models.
    The old function's ancestry still evaluates at the actual prior arity. -/
def atMotiveRoute {Q : Prefix B} {earlier : Scope.{u}} {origin : Site Q.paths earlier}
    (route : Route origin site) : Route origin (opened center) :=
  ⟨route.restriction, route.coordinates, (prior center).thenMap route.arity, route.keeps⟩

def atMotive (entry : Entry host site) : Entry host (opened center) :=
  ⟨entry.originPrefix, entry.originScope, entry.origin, entry.written, entry.program,
    atMotiveRoute center entry.route, entry.base⟩

def openedFunctions (functions : Functions host site) : Functions host (opened center) where
  atAddress
    | 0 => none
    | 1 => none
    | address + 2 => (functions.atAddress address).map (atMotive center)

theorem openedFunctions_older (functions : Functions host site) (address : Nat) :
    (openedFunctions center functions).atAddress (address + 2) =
      (functions.atAddress address).map (atMotive center) := rfl

theorem atMotive_arity (entry : Entry host site) :
    (atMotive center entry).route.arity = (prior center).thenMap entry.route.arity := rfl

end
end NatCubical.Glue.Sections.SignatureNativeMotiveUniverseSpines
