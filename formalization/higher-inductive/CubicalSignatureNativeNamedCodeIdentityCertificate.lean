import CubicalSignatureNativeGuardFibreCertificates
import CubicalSignatureNativePrefixNamedCodeIdentitySource
import CubicalSignatureNativePrefixCodeLineSingletonTerminal
import CubicalSignatureNativePrefixCodeLineKanRealignment

namespace NatCubical.Glue.Sections.SignatureNativeRawNamedCodeIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport cones)
open SignatureNativePrefixCodeLineKanRealignment (repairs)
open SignatureNativeCheckedMixedTelescope (lineEnds lineHeader)
open SignatureNativeMixedCodeLineNamedExtension (withNamed)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeGuardFibreCertificates (FibreCertificate)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm}

/-- Two original code reads and the certificates of their actual chosen
    displays. Both signs keep their individual path and terminal data. -/
structure Checked (host : Host.{u}) (site : Site P.paths scope) (first last : RawTerm) where
  lower : Read host site first
  upper : Read host site last
  lowerCertificate : FibreCertificate (P := P) lower.tree.evaluate.endpoint (lower.tree.motions lower.leaves)
  upperCertificate : FibreCertificate (P := P) upper.tree.evaluate.endpoint (upper.tree.motions upper.leaves)

namespace Checked

variable (checked : Checked host site first last)

abbrev header := lineHeader checked.lower.tree.evaluate checked.upper.tree.evaluate
abbrev ends := lineEnds checked.lower.tree.evaluate checked.upper.tree.evaluate

def motion : ∀ side, Motions (checked.ends side)
  | false => checked.lower.tree.motions checked.lower.leaves
  | true => checked.upper.tree.motions checked.upper.leaves

def named : ∀ side, Naming (checked.ends side) (checked.motion side)
  | false => checked.lowerCertificate.naming
  | true => checked.upperCertificate.naming

def matching : ∀ side, EndpointSupport P (checked.ends side)
  | false => checked.lowerCertificate.support
  | true => checked.upperCertificate.support

def terminal := SignatureNativePrefixCodeLineSingletonTerminal.choice P checked.ends (fun side => by
  cases side
  · exact checked.lowerCertificate.terminal
  · exact checked.upperCertificate.terminal)

def limits := cones P checked.ends (P.generated_supported site.generated) checked.matching
  (repairs P checked.ends (P.generated_supported site.generated) checked.matching)

/-- Install the ordinary model category of whole signed code lines with
    its actual marked mapping paths, selected limits and terminal line. -/
def next : Prefix B := withNamed P checked.ends checked.terminal checked.motion checked.named checked.limits

def bound : Site checked.next.paths (scope.bind checked.header.type) :=
  SignatureNativePrefixNamedCodeIdentitySource.bind site checked.header checked.lower.tree.evaluate.action
    checked.upper.tree.evaluate.action checked.terminal checked.motion checked.named checked.limits

abbrev restriction := SignatureNativePrefixNamedCodeIdentitySource.restriction P checked.ends
  checked.terminal checked.motion checked.named checked.limits

abbrev coordinates := SignatureNativePrefixNamedCodeIdentitySource.coordinates P checked.ends
  checked.terminal checked.motion checked.named checked.limits

abbrev earlierSite := SignatureNativePrefixNamedCodeIdentitySource.earlierSite site checked.header checked.lower.tree.evaluate.action
  checked.upper.tree.evaluate.action checked.terminal checked.motion checked.named checked.limits

abbrev bound_old := SignatureNativePrefixNamedCodeIdentitySource.bind_old site checked.header checked.lower.tree.evaluate.action
  checked.upper.tree.evaluate.action checked.terminal checked.motion checked.named checked.limits

theorem accepts : RawType.elaborate host scope (.codeIdentity first last) = some checked.header.type :=
  (RawType.elaborate_iff host).mpr (.codeIdentity checked.lower.tree.checked checked.upper.tree.checked)

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeRawNamedCodeIdentity
