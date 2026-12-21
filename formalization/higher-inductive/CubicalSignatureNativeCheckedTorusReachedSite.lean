import CubicalSignatureNativeCheckedTorusPrefix
import CubicalSignatureNativeTorusCheckedHornNames
import CubicalSignatureNativeCheckedTorusProofNames

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusReachedSite

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorus (prefixRead)
open SignatureNativeCheckedTorusPrefix (installed checkedSite)
open SignatureNativeTorusCheckedHornNames (selectedAt)
open SignatureNativeCheckedTorusProofNames (RawSectionAt reconstructAt)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)
  (X : (installed site host converts).models.Obj)

/-- Evaluate the actual four declarations at their reached native
    model, using the lexical scope of the original fifth declaration. -/
abbrev chart := (checkedSite site host converts).chart X

/-- The displayed family at this actual reached model has both whole
    checker-selected horns with the original index. -/
def checkedHorns := selectedAt (prefixRead scope host) (chart site host converts X)

variable (torus : RawSectionAt (prefixRead scope host) (chart site host converts X))

/-- The raw four-sided section at the reached model names a member at
    the code selected by the original fifth declaration. -/
def namedProof := reconstructAt (prefixRead scope host) (chart site host converts X) torus converts

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusReachedSite
