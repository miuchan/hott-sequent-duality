import CubicalSignatureNativeRawCodeFrontend
import CubicalSignatureNativePrefixExternalPiCertificates

namespace NatCubical.Glue.Sections.SignatureNativeMotiveMatching

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixCodeMeaningSubstitution (shiftVariable_endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixExternalPiCertificates (productSupport)
open SignatureNativeRawCodeFrontend (Read)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A motive's matching needs preservation of the chosen pullback cone.
    Terminal fibres and guarded-path naming belong to declaration formation. -/
structure MatchingRead (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  code : Read host site source
  matching : EndpointSupport P code.tree.evaluate.endpoint

abbrev Slots (host : Host.{u}) (site : Site P.paths scope) :=
  (slot : Nat) → Option (MatchingRead host site (.variable slot))

namespace MatchingRead

def external {slot : Nat} (read : MatchingRead host site (.variable slot)) (domain : Fibrant.{u+1,u} scope.base) :
    MatchingRead host (site.externalBinder domain) (.variable slot) := by
  let sub : Substitution (site.externalBinder domain) site :=
    ⟨oldInput site.parameter domain, (domain.reindex scope.parameters).family.projection, site.external_chart_old domain⟩
  let weakening := ScopeWeakening.external scope domain
  let retained := Read.retain slot sub weakening rfl read.code
  refine ⟨retained, ?_⟩
  exact (shiftVariable_endpoint sub slot read.code.tree.evaluate weakening rfl).symm ▸
    reindexSupport sub.arity read.code.tree.evaluate.endpoint
      (P.generated_supported (site.externalBinder domain).generated) (P.generated_supported site.generated) read.matching

def product {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain)
    (read : MatchingRead host (site.externalBinder domain) body) :
    MatchingRead host site (.infinitaryProduct token body) :=
  ⟨Read.product selected read.code, productSupport selected P read.code.tree.evaluate read.matching⟩

end MatchingRead

/-- Open every written external product with its actual type. The
    endpoint family follows its original slot through each opening. -/
def read : {scope : Scope.{u}} → {site : Site P.paths scope} →
    Slots host site → (source : RawTerm) → Option (MatchingRead host site source)
  | _, _, slots, .variable slot => slots slot
  | current, _, slots, .infinitaryProduct token body =>
    (host.external.type current.base token).attach.bind fun domain =>
      (read (fun slot => (slots slot).map (·.external domain.val)) body).map
        (MatchingRead.product domain.property)
  | _, _, _, _ => none
termination_by structural _ _ _ source => source

theorem read_product_replays (slots : Slots host site)
    {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain)
    {inner : MatchingRead host (site.externalBinder domain) body}
    (reads : read (fun slot => (slots slot).map (·.external domain)) body = some inner) :
    read slots (.infinitaryProduct token body) = some (inner.product selected) := by
  rw [read, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some, reads, Option.map_some]

end
end NatCubical.Glue.Sections.SignatureNativeMotiveMatching
