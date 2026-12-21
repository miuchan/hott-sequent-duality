import CubicalSignatureNativeRawMotiveSlots
import CubicalSignatureNativeRawAutomaticDomains
import CubicalSignatureNativeRetainedCodeLineCertificates
import CubicalSignatureNativePrefixMemberIdentityPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeOpenedMotiveSupport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixNativePullbackDisplays (endpoint)
open SignatureNativePrefixMemberIdentityPullbacks (transport lexicalMeaningEndpointSupport)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeRawMotiveSlots (openedCodes openedCodes_older)
open SignatureNativeRawAutomaticDomains (indexCandidates)

universe u

noncomputable section
set_option maxHeartbeats 1200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

private def ambientSupport : EndpointSupport P (native P.paths).endpoint :=
  fun a b fib => transport (native P.paths).unpack (native P.paths).pack (native P.paths).unpack_pack
    (P.pullback a b fib).1.cone (P.generated_supported .total a b fib)

/-- The actual native carrier has matching support at every represented
index on a generated site. This needs no terminal-fibre assumption. -/
def carrierSupport (index : Morphism site.input (indices P.paths)) : EndpointSupport P (endpoint index) :=
  reindexSupport index (native P.paths).endpoint (P.generated_supported site.generated)
    (P.generated_supported .index) (ambientSupport (P := P))

private def carrierAt (entry : Endpoint site.input) (index : Morphism site.input (indices P.paths)) :
    Option (EndpointSupport P entry) := by
  classical
  exact if same : endpoint index = entry then
    some (show EndpointSupport P entry from same ▸ carrierSupport (site := site) index)
  else none

/-- Search the real generated arity for a native carrier presentation.
The comparison checks the entire endpoint, including its model arrows. -/
def findCarrier (entry : Endpoint site.input) : Option (EndpointSupport P entry) :=
  (indexCandidates site.generated).findSome? (carrierAt (site := site) entry)

theorem findCarrier_complete {entry : Endpoint site.input} {index : Morphism site.input (indices P.paths)}
    (present : index ∈ indexCandidates site.generated) (same : endpoint index = entry) :
    (findCarrier (site := site) entry).isSome := by
  classical
  apply List.findSome?_isSome_iff.mpr
  exact ⟨index, present, by rw [carrierAt, dite_eq_left same]; rfl⟩

section OpenedSlots

variable {domain first : RawTerm} (type : CodeRead host site domain)
  (start : SignatureNativePrefixSourceIdentity.Endpoint type first) (codes : CodeSlots host site)

set_option backward.isDefEq.respectTransparency false in
/-- The actual based opening adds two member slots. Existing code
derivations keep exactly their prior leaf and path requirements. -/
def openedSupport (known : SupportedSlots codes) : SupportedSlots (openedCodes type start codes) where
  evidence {slot} {read} found := by
    match slot with
    | 0 => cases found
    | 1 => cases found
    | slot+2 =>
      rw [openedCodes_older type start codes slot] at found
      cases stored : codes.variableAt slot with
      | none => simp [stored] at found
      | some before =>
        rw [stored, Option.map_some] at found
        cases Option.some.inj found
        let certificate := known.evidence stored
        exact ⟨certificate.inputs, certificate.paths⟩

end OpenedSlots

end
end NatCubical.Glue.Sections.SignatureNativeOpenedMotiveSupport
