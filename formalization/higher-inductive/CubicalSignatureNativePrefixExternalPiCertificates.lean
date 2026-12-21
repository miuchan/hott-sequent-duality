import CubicalSignatureNativePrefixEndpointNamedPathComparison
import CubicalSignatureNativePrefixExternalPiPathInverse
import CubicalSignatureNativePrefixExternalPiMatching

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixExternalEndpointArguments (opened)
open SignatureNativePrefixExternalPiMotions (productMotions)
open SignatureNativePrefixPaths (Paths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

private def retagNaming {B : Context.{u}} {C : SortCategory.{x,y}}
    {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
    {canonical selected : Endpoint S} (reads : selected = canonical) {motion : Motions canonical}
    (named : Naming canonical motion) : Naming selected (reads.symm ▸ motion) := by
  cases reads
  exact named

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope} {domain : Fibrant.{u+1,u} scope.base}
  {token : Nat} {source : RawTerm} (external : host.external.type scope.base token = some domain)
  (body : Meaning host (opened site domain) source) (motion : Motions body.endpoint)

/-- The literal checked product code carries its recursive body's naming
    all the way to the chosen native interpretation. -/
def productNaming (named : Naming body.endpoint motion) :
    Naming (product external body).endpoint (productMotions external body motion) :=
  retagNaming (product_endpoint external body)
    (SignatureNativePrefixExternalPiPathInverse.naming site domain body.endpoint motion named)

/-- The checked product code and the canonical moving path apex have
    mutually inverse natural cube maps over the literal old arity. -/
abbrev productPath (named : Naming body.endpoint motion) {X Y : C.Obj} (f : C.Hom X Y) :=
  SignatureNativePrefixEndpointNamedPathComparison.comparison (product external body).endpoint
    (productMotions external body motion) (productNaming external body motion named) f

variable {K : Context.{u}} (old : Prefix K)
  {actual : Site old.paths scope} (inner : Meaning host (opened actual domain) source)

/-- Matching for the literal interpreted product code requires only the
    recursive body's matching support, with its own opened arity. -/
def productSupport (bodySupport : EndpointSupport old inner.endpoint) :
    EndpointSupport old (product external inner).endpoint :=
  (product_endpoint external inner).symm ▸
    SignatureNativePrefixExternalPiMatching.support old actual domain inner.endpoint bodySupport

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiCertificates
