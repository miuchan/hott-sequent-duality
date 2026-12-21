import CubicalSignatureNativeStructuralLineAdmission

namespace NatCubical.Glue.Sections.SignatureNativeVacantProductLineRoofExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType RawTerm checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixExternalEndpointArguments (lower)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawTapeCompiler (Head Tape compile readHead)
open SignatureNativeRawRoofInitiality (Model sortStep)
open SignatureNativeHeadRoofAdmission (Admitted compile_admitted)
open SignatureNativeCodeProjectionUniform (Certificate)
open SignatureNativeAutomaticPointQueries (native choices)
open SignatureNativeRawMemberSlotIdentityCompiler (initial openTables nativeReader codeIn guardCertificate
  native_external_product_replays guardCertificate_product readNamedLine_replays named_code_identity_head
  legacy_product_line_unavailable)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {B A : Context.{u}} {P : Prefix B} {host : Host.{u}} (site : Site P.paths (Scope.empty A))
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

private abbrev first : Head host site .typeUniverse := .universe
private abbrev bound := (first (host := host) site).bound
private abbrev old := (first (host := host) site).next
private abbrev run := native (B := B) conversion external applications identity
private abbrev reached := (run conversion external applications identity).advance (initial (host := host) site) (first site)

variable {token : Nat} {domain : Fibrant.{u+1,u} A}
  (lookup : host.external.type A token = some domain) (allowed : Allowed domain.family.projection)
  (vacant : ∀ parameter : A.At 0, domain.family.fibre parameter → False)

private abbrev body : Read host ((bound (host := host) site).externalBinder domain) (.variable 0) :=
  Read.retain 0 ⟨oldInput (bound (host := host) site).parameter domain,
    (domain.reindex ((Scope.empty A).bind .universeType).parameters).family.projection,
    (bound (host := host) site).external_chart_old domain⟩
    (ScopeWeakening.external ((Scope.empty A).bind .universeType) domain) rfl ⟨.fresh site, PUnit.unit⟩

private abbrev source (token : Nat) := RawTerm.infinitaryProduct token (.variable 0)
private abbrev read := Read.product lookup (body (host := host) site)

private theorem legacyMissing {Q : Prefix B} {scope : Scope.{u}} {atSite : Site Q.paths scope}
    (left right : Read host atSite (source token)) :
    (choices B host).line left right = none := by
  rcases left with ⟨tree, leaves⟩
  cases tree <;> rfl

def written (token : Nat) : RawSignature := [.typeUniverse, .codeIdentity (source token) (source token)]

include lookup allowed vacant in
/-- The original named reader handles a vacant external product without
    imposing absolute uniformity on the freshly declared universe. The
    canonical line has contracted outgoing nerves in the exact compiled
    prefix and its ancestor restriction retains the original model. -/
theorem compile_initial (prior : Model P) :
    ∃ result, compile (run conversion external applications identity) site (initial site) (written token) = some result ∧
      checkSignature host (Scope.empty A) (written token) = some result.finalScope ∧
      ∃ chosen : Model result.finalPrefix, result.tape.replay.restriction.functor.obj chosen.object = prior.object := by
  let Driver := run (B := B) conversion external applications identity
  let state := reached site conversion external applications identity
  let reader := nativeReader (P := old (host := host) site) (choices B host) conversion external applications
  have found : codeIn reader (openTables conversion external applications state.readTables allowed) (.variable 0) =
      some (body (host := host) site) := rfl
  have signedBody : (guardCertificate (choices B host) (body (host := host) (domain := domain) site)).isSome := by rfl
  obtain ⟨bodyCert, bodySigned⟩ := Option.isSome_iff_exists.mp signedBody
  have selected := native_external_product_replays (choices B host) conversion external applications state.readTables lookup allowed found
  have signed := guardCertificate_product (choices B host) lookup (body (host := host) site) bodySigned
  let cert := SignatureNativeGuardFibreCertificates.FibreCertificate.productOf lookup
    (body (host := host) (domain := domain) site).tree.evaluate bodyCert
    (SignatureNativePrefixExternalPiCertificates.productSupport lookup (old (host := host) site)
      (body (host := host) (domain := domain) site).tree.evaluate bodyCert.support)
  let foundLine : Checked host (bound (host := host) site) (source token) (source token) :=
    ⟨read site lookup, read site lookup, cert, cert⟩
  have named := readNamedLine_replays (choices B host) conversion external applications state selected selected signed signed
  have missing := legacy_product_line_unavailable (choices B host) conversion external applications identity state
    (token := token) (body := .variable 0) (last := source token) legacyMissing
  have atLine : readHead Driver state (.codeIdentity (source token) (source token)) = some (.namedCodeLine foundLine) :=
    SignatureNativeAutomaticPointQueries.keeps_code_identity conversion external applications identity state
      (named_code_identity_head (choices B host) conversion external applications identity state
        (fun _ _ same => RawTerm.noConfusion same.1) missing named)
  have projection : Certificate (read site lookup).tree := Or.inl (fun X value => vacant _ value.2)
  let head := Head.namedCodeLine foundLine
  let tape := Tape.cons (first site) (Tape.cons head (Tape.nil head.bound))
  let startLine := (sortStep site.input).apply prior
  let admit := SignatureNativeStructuralLineAdmission.named foundLine startLine.object projection projection trivial trivial
  have follows : tape.Fits Driver (initial site) := ⟨rfl, atLine, True.intro⟩
  have fits : Admitted host tape prior := .cons PUnit.unit (.cons admit (.nil _))
  obtain ⟨result, compiled, _, checks, model⟩ := compile_admitted Driver tape (initial site) follows fits
  exact ⟨result, compiled, checks, model⟩

end
end NatCubical.Glue.Sections.SignatureNativeVacantProductLineRoofExample
