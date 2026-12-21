import CubicalSignatureNativeGuardFibreCertificates
import CubicalSignatureNativePrefixSharedResolutions

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedDecodedPoint

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeGuardFibreCertificates (FibreCertificate)

universe u

/-- A checked code interpreted on a supported uniform resolution of
    its original generated site. The selected sections read its lexical
    meaning without a naturality premise on those selections. -/
structure Checked {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
    (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  resolution : Resolution site.input
  endpoint : Endpoint resolution.arity
  motion : Motions endpoint
  support : P.Supported resolution.arity
  certificate : FibreCertificate (P := P) endpoint motion
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  select : ∀ X, Map (site.input.space X) (resolution.arity.space X)
  selects : ∀ X, (select X).thenMap (resolution.toArgument.map X) = Map.identityMap _
  decodes : ∀ X, (endpoint.family X).reindex (select X) = Russell.decodeFibrant ((site.chart X).thenMap code.name)

end NatCubical.Glue.Sections.SignatureNativeLocalizedDecodedPoint
