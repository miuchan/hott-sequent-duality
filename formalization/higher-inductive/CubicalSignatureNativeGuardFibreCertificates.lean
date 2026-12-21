import CubicalSignatureNativePrefixExternalPiTerminal
import CubicalSignatureNativeRawCodeFrontend

namespace NatCubical.Glue.Sections.SignatureNativeGuardFibreCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong toTerminalFibres)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixExternalEndpointArguments (opened)
open SignatureNativePrefixExternalPiMotions (productMotions piMotions)
open SignatureNativePrefixExternalPiTerminal (productSingleton)
open SignatureNativePrefixCodeDerivation (CodeDerivation PositiveStep)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixCodeMeaningSubstitution (along_endpoint)
open SignatureNativeRawCodeFrontend (Read)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}

/-- A guarded declaration needs uniqueness over the terminal arity and
    an actual section there. This property is preserved by the compact Π
    construction on the original chosen displays. -/
structure FibreCertificate (entry : Endpoint S) (motion : Motions entry) where
  naming : Naming entry motion
  support : EndpointSupport P entry
  terminal : SingletonAlong (entry.family P.terminal.obj).family.projection (Map.identityMap (S.space P.terminal.obj))

namespace FibreCertificate

variable {entry : Endpoint S} {motion : Motions entry}

def ofUnit (cert : Certificate (P := P) entry motion) : FibreCertificate (P := P) entry motion :=
  ⟨cert.naming, cert.support, SignatureNativePrefixExternalPiTerminal.unit _ cert.terminal⟩

def changeEndpoint (cert : FibreCertificate (P := P) entry motion) {next : Endpoint S} (same : entry = next) :
    FibreCertificate (P := P) next (same ▸ motion) := by
  cases same
  exact cert

def reindex (cert : FibreCertificate (P := P) entry motion) {A : Shape P.paths} (sub : Morphism A S)
    (input : P.Supported A) (output : P.Supported S) :
    FibreCertificate (P := P) (SignatureNativePrefixCodeLineEndpointSubstitution.reindex entry sub)
      (reindexMotions entry sub motion) where
  naming := SignatureNativePrefixEndpointNamingSubstitution.naming entry sub motion cert.naming
  support := reindexSupport sub entry input output cert.support
  terminal := SignatureNativePrefixExternalPiTerminal.reindex _ cert.terminal (sub.map P.terminal.obj)

variable {scope : Scope.{u}} {host : Host.{u}} {site : Site P.paths scope} {written : RawTerm}

def declaration {code : Meaning host site written} {moves : Motions code.endpoint}
    (cert : FibreCertificate (P := P) code.endpoint moves) (boundary : Boundary code moves) :
    Declaration code moves boundary :=
  ⟨cert.naming, toTerminalFibres boundary.rule P.terminal.obj cert.terminal, cert.support⟩

def productOf {domain : Fibrant.{u+1,u} scope.base} {token : Nat}
    (selected : host.external.type scope.base token = some domain) (body : Meaning host (opened site domain) written)
    {moves : Motions body.endpoint} (cert : FibreCertificate (P := P) body.endpoint moves)
    (matching : EndpointSupport P (product selected body).endpoint) :
    FibreCertificate (P := P) (product selected body).endpoint (productMotions selected body moves) := by
  let compact := SignatureNativePrefixExternalPiPathProbes.Compact site domain body.endpoint
  have exactProduct : compact = (product selected body).endpoint := (product_endpoint selected body).symm
  let name := SignatureNativePrefixExternalPiPathInverse.naming site domain body.endpoint moves cert.naming
  have named : Naming (product selected body).endpoint (productMotions selected body moves) :=
    @Eq.rec _ compact (fun target same => Naming target (same ▸ piMotions site domain body.endpoint moves)) name _ exactProduct
  exact ⟨named, matching, productSingleton selected body P.terminal.obj cert.terminal⟩

end FibreCertificate

/-- The product operation on endpoint matching, over the original external
    profile. This is uniform in the body, so it applies under nested Π. -/
abbrev ProductMatching (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {token : Nat}
    {domain : Fibrant.{u+1,u} scope.base} {written : RawTerm}
    (selected : host.external.type scope.base token = some domain) (body : Meaning host (opened site domain) written),
    EndpointSupport P body.endpoint → EndpointSupport P (product selected body).endpoint

abbrev BaseCertificates (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    (read : Read host site written), Option (Certificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves))

variable {host : Host.{u}} (matching : ProductMatching B host) (base : BaseCertificates B host)

/-- Check the actual body recursively, then assemble whole Π naming,
    matching, and terminal fibres. A positive cut retains this certificate
    by the original lexical and native substitutions. -/
def derive : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    (tree : CodeDerivation host site written) (leaves : tree.LeafMotions),
    Option (FibreCertificate (P := P) tree.evaluate.endpoint (tree.motions leaves))
  | _, _, _, _, .externalProduct selected body, leaves =>
    (derive body leaves).map fun cert => FibreCertificate.productOf selected body.evaluate cert
      (matching selected body.evaluate cert.support)
  | P, _, site, _, .positive step body, leaves =>
    (derive body leaves).map fun cert =>
      (cert.reindex step.substitution.arity (P.generated_supported site.generated)
        (P.generated_supported step.binder.generated)).changeEndpoint
          ((step.body body.evaluate).apply_endpoint step.operand step.picked step.index).symm
  | P, _, site, _, .decodedPositive step body, leaves =>
    (derive body leaves).map fun cert =>
      (cert.reindex step.substitution.arity (P.generated_supported site.generated)
        (P.generated_supported step.binder.generated)).changeEndpoint
          (along_endpoint body.evaluate step.substitution (step.interpret body.evaluate).checked (step.name body.evaluate)).symm
  | _, _, _, _, tree, leaves => (base ⟨tree, leaves⟩).map FibreCertificate.ofUnit
termination_by structural _ _ _ _ tree _ => tree

end
end NatCubical.Glue.Sections.SignatureNativeGuardFibreCertificates
