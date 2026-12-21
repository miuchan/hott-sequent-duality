import CubicalSignatureNativeGuardedResultSynthesis
import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeWrittenGuardedHead

namespace NatCubical.Glue.Sections.SignatureNativeVacantGuardedTapeSynthesis

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType RawTerm checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixExternalEndpointArguments (lower)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Head Tape Represented compile readHead)
open SignatureNativeGuardedHeadResolution (Checked Choices)
open SignatureNativeGuardedResultSynthesis (vacantProduct vacant_thin checked)
open SignatureNativeRoofResolutionGeometry (Geometry universeStep)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeRawMemberSlotIdentityCompiler (initial openTables nativeReader codeIn guardCertificate guardCertificateAt
  guardCertificateAt_ordinary native_external_product_replays guardCertificate_product readAtState)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixUniverseInitiality (freeAt)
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
private abbrev choices := SignatureNativeAutomaticPointQueries.choices B host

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

def written (token : Nat) : RawSignature := [.typeUniverse, .decode (source token)]

private def found (certificate : FibreCertificate (P := old (host := host) site) (read site lookup).tree.evaluate.endpoint
    ((read site lookup).tree.motions (read site lookup).leaves)) :
    Represented host (bound (host := host) site) (source token) :=
  let boundary := Boundary.unconstrained (read site lookup).tree.evaluate ((read site lookup).tree.motions (read site lookup).leaves)
  ⟨(read site lookup).tree, (read site lookup).leaves, boundary, certificate.declaration boundary⟩

private theorem represented_selected (certificate : FibreCertificate (P := old (host := host) site)
    (read site lookup).tree.evaluate.endpoint ((read site lookup).tree.motions (read site lookup).leaves))
    (selected : readAtState (choices (B := B) (host := host)) conversion external applications
      (reached site conversion external applications identity) (source token) = some (read site lookup))
    (certified : guardCertificate (choices (B := B) (host := host)) (read site lookup) = some certificate) :
    readHead (run conversion external applications identity) (reached site conversion external applications identity)
      (.decode (source token)) = some (.represented (found site lookup certificate)) := by
  let resolver := run (B := B) conversion external applications identity
  let state := reached site conversion external applications identity
  let own := choices (B := B) (host := host)
  have guarded := guardCertificateAt_ordinary own conversion external applications state (read site lookup) certified
  let resolve : Read host (bound (host := host) site) (source token) → Option (Represented host (bound (host := host) site) (source token)) :=
    fun read => (SignatureNativeCodeSlotResolver.representRead own read).orElse fun _ =>
      (guardCertificateAt own conversion external applications state read).bind fun cert =>
        (own.boundary read).map fun boundary => ⟨read.tree, read.leaves, boundary, cert.declaration boundary⟩
  have fallback : resolve (read site lookup) = some (found site lookup certificate) := by
    have ordinary : SignatureNativeCodeSlotResolver.representRead own (read site lookup) = none := rfl
    change (SignatureNativeCodeSlotResolver.representRead own (read site lookup)).orElse _ = _
    rw [ordinary, Option.orElse_none]
    change (guardCertificateAt own conversion external applications state (read site lookup)).bind _ = _
    rw [guarded]
    rfl
  have selects : resolver.represented state (source token) = some (found site lookup certificate) := by
    change ((readAtState own conversion external applications state (source token)).bind resolve).orElse _ = _
    have resolution : (readAtState own conversion external applications state (source token)).bind resolve =
        some (found site lookup certificate) :=
      (congrArg (·.bind resolve) selected).trans fallback
    rw [resolution, Option.orElse_some]
  exact SignatureNativeWrittenGuardedHead.raw_selects resolver state (found site lookup certificate) selects

variable (geometry : Geometry P) (start : P.models.Obj)

include lookup allowed vacant geometry in
/-- The ordinary raw entry compiles the guarded constructor of a
    vacant external product. The typed vacant-domain evidence gives
    the exact installed head's comparison and determines its field,
    without a uniformity premise on the newly declared body. -/
theorem compile_checked :
    ∃ head : Represented host (bound (host := host) site) (source token),
      ∃ resolution : Checked head.boundary.rule (freeAt site.input start),
        let actual := Head.represented head
        let tape := Tape.cons (first site) (Tape.cons actual (Tape.nil actual.bound))
        let driver := run (B := B) conversion external applications identity
        ∃ state : driver.State actual.bound,
          compile driver site (initial site) (written token) =
            some ⟨actual.next, _, actual.bound, tape, state⟩ ∧
          checkSignature host (Scope.empty A) (written token) = some (((Scope.empty A).bind .universeType).bind actual.formation) ∧
          tape.replay.restriction.functor.obj resolution.field = start := by
  let driver := run (B := B) conversion external applications identity
  let state := reached site conversion external applications identity
  let own := choices (B := B) (host := host)
  let reader := nativeReader (P := old (host := host) site) own conversion external applications
  have opened : codeIn reader (openTables conversion external applications state.readTables allowed) (.variable 0) =
      some (body (host := host) site) := rfl
  have bodyChecked : (guardCertificate own (body (host := host) (domain := domain) site)).isSome := by rfl
  obtain ⟨bodyCertificate, bodyReads⟩ := Option.isSome_iff_exists.mp bodyChecked
  have selected := native_external_product_replays own conversion external applications state.readTables lookup allowed opened
  have certified := guardCertificate_product own lookup (body (host := host) site) bodyReads
  let cert := FibreCertificate.productOf lookup (body (host := host) (domain := domain) site).tree.evaluate bodyCertificate
    (SignatureNativePrefixExternalPiCertificates.productSupport lookup (old (host := host) site)
      (body (host := host) (domain := domain) site).tree.evaluate bodyCertificate.support)
  let declaration := found site lookup cert
  let head := Head.represented declaration
  let geometry' := universeStep geometry site.generated
  have emptyDomain (X : (old (host := host) site).models.Obj) :
      ((lower (bound (host := host) site) domain).family X).family.total.At 0 → False :=
    fun value => vacant _ value.2
  let resolved := checked declaration
    (vacantProduct lookup (body (host := host) (domain := domain) site).tree.evaluate emptyDomain)
    (vacant_thin lookup (body (host := host) (domain := domain) site).tree.evaluate emptyDomain)
    geometry' (freeAt site.input start)
  let tape := Tape.cons (first site) (Tape.cons head (Tape.nil head.bound))
  have selectedHead : readHead driver state (.decode (source token)) = some head :=
    represented_selected site conversion external applications identity lookup cert selected certified
  have selectedTape : tape.Fits driver (initial site) := ⟨rfl, selectedHead, True.intro⟩
  let models : Choices host tape start :=
    .cons (freeAt site.input start) rfl
      (.cons resolved.field resolved.retains (.nil head.bound resolved.field))
  exact ⟨declaration, resolved, tape.finalState driver (initial site),
    tape.compile_replays driver (initial site) selectedTape, tape.checks, models.retains⟩

end
end NatCubical.Glue.Sections.SignatureNativeVacantGuardedTapeSynthesis
