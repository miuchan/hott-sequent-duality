import CubicalSignatureNativeGuardFibreCertificates
import CubicalSignatureNativeFreshExternalUniverseTape
import CubicalSignatureNativePrefixExternalPiCertificates
import CubicalSignatureNativeExternalSlotSupport
import CubicalSignatureNativeFreshPositiveUniverseTape
import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativeInstalledDecodedSpines
import CubicalSignatureNativeInstalledCodePathSpines

namespace NatCubical.Glue.Sections.SignatureNativeScopedGuardCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeFreshExternalUniverseTape (CertifiedExternalFunctions CertifiedRead)
open SignatureNativeFreshPositiveUniverseTape (Functions)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativePrefixDecodedDeclarationCertificates (synthesize)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

abbrev Reads (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    (read : Read host site written), Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves))

structure ScopeEvidence (host : Host.{u}) (site : Site P.paths scope) where
  codes : CodeSlots host site
  supported : Option (SupportedSlots codes)
  functions : CertifiedExternalFunctions host site
  positives : Functions host site
  members : Slots host site
  spines : SignatureNativeInstalledUniverseSpines.Functions host site
  decodedSpines : SignatureNativeInstalledDecodedSpines.Functions host site
  codePathSpines : SignatureNativeInstalledCodePathSpines.Functions host site

def storedCode (codes : CodeSlots host site) (supported : Option (SupportedSlots codes)) :
    {written : RawTerm} → (read : Read host site written) →
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves))
  | .variable address, read => by
    classical
    exact supported.bind fun known =>
      (codes.variableAt address).attach.bind fun selected =>
        if agrees : selected.val = read then
          some (agrees ▸ FibreCertificate.ofUnit
            (synthesize selected.val.tree selected.val.leaves (known.evidence selected.property).inputs))
        else none
  | _, _ => none

theorem storedCode_replays (codes : CodeSlots host site) (supported : Option (SupportedSlots codes)) {address : Nat}
    {read : Read host site (.variable address)} (found : codes.variableAt address = some read)
    {known : SupportedSlots codes} (hasSupport : supported = some known) :
    storedCode codes supported read = some (FibreCertificate.ofUnit
      (synthesize read.tree read.leaves (known.evidence found).inputs)) := by
  simp [storedCode, hasSupport, Option.attach_eq_some _ ⟨read, found⟩]

private def stored (known : CertifiedExternalFunctions host site) {written : RawTerm} (read : Read host site written) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) := by
  classical
  exact (known.read written).bind fun packet =>
    if agrees : packet.read = read then some (agrees ▸ FibreCertificate.ofUnit packet.certificate) else none

abbrev Answer (host : Host.{u}) (site : Site P.paths scope) (written : RawTerm) :=
  (read : Read host site written) × FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)

def checkedPacket {written : RawTerm} (packet : CertifiedRead host site written) : Answer host site written :=
  ⟨packet.read, FibreCertificate.ofUnit packet.certificate⟩

abbrev Packets (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    ScopeEvidence host site → (written : RawTerm) → Option (Answer host site written)

private def storedApplication (applications : Packets B host) (state : ScopeEvidence host site)
    {written : RawTerm} (read : Read host site written) :
    Option (FibreCertificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)) := by
  classical
  exact (applications state written).bind fun packet =>
    if agrees : packet.1 = read then some (agrees ▸ packet.2) else none

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (ordinary : Reads B host) (packets : Packets B host)

def ScopeEvidence.underExternal (state : ScopeEvidence host site) (domain : Fibrant.{u+1,u} scope.base)
    (admitted : Admits domain.family.projection) : ScopeEvidence host (site.externalBinder domain) where
  codes := state.codes.external domain
  supported := state.supported.map (SignatureNativeExternalSlotSupport.supported domain state.codes)
  functions := state.functions.externalBinder converts external applications domain admitted
  positives := state.positives.externalBinder domain
  members := SignatureNativeRawMemberSlotEnvironment.externalBinder converts external applications domain state.members admitted
  spines := state.spines.externalBinder domain
  decodedSpines := state.decodedSpines.externalBinder domain
  codePathSpines := state.codePathSpines.externalBinder domain

/-- Follow the actual opened function tables through an arbitrary nested
    external product. At an installed function call reuse the certificate
    of the exact checked read, including the earlier matching operations. -/
def derive : {scope : Scope.{u}} → {site : Site P.paths scope} → {written : RawTerm} →
    (tree : CodeDerivation host site written) → (leaves : tree.LeafMotions) → ScopeEvidence host site →
    Option (FibreCertificate (P := P) tree.evaluate.endpoint (tree.motions leaves))
  | _, _, _, .externalProduct (domain := domain) selected body, leaves, known => by
    classical
    exact (ordinary ⟨.externalProduct selected body, leaves⟩).orElse fun _ =>
      if admitted : Admits domain.family.projection then
        (derive body leaves (known.underExternal converts external applications domain admitted)).map
          fun cert => FibreCertificate.productOf selected body.evaluate cert
            (SignatureNativePrefixExternalPiCertificates.productSupport selected P body.evaluate cert.support)
      else none
  | _, _, _, tree, leaves, known =>
    (ordinary ⟨tree, leaves⟩).orElse (fun _ =>
      (storedCode known.codes known.supported ⟨tree, leaves⟩).orElse (fun _ =>
        (stored known.functions ⟨tree, leaves⟩).orElse (fun _ => storedApplication packets known ⟨tree, leaves⟩)))
termination_by structural _ _ _ tree _ _ => tree

abbrev read {written : RawTerm} (known : ScopeEvidence host site) (checked : Read host site written) :=
  derive converts external applications ordinary packets checked.tree checked.leaves known

theorem read_ordinary {written : RawTerm} (known : ScopeEvidence host site) (checked : Read host site written)
    {cert : FibreCertificate (P := P) checked.tree.evaluate.endpoint (checked.tree.motions checked.leaves)}
    (found : ordinary checked = some cert) : read converts external applications ordinary packets known checked = some cert := by
  rcases checked with ⟨tree, leaves⟩
  cases tree <;> simp only [read, derive, found, Option.orElse_some]

theorem read_product {token : Nat} {domain : Fibrant.{u+1,u} scope.base} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) (checked : Read host (site.externalBinder domain) body)
    (known : ScopeEvidence host site) (admitted : Admits domain.family.projection)
    (missing : ordinary (Read.product selected checked) = none)
    {cert : FibreCertificate (P := P) checked.tree.evaluate.endpoint (checked.tree.motions checked.leaves)}
    (found : read converts external applications ordinary packets
      (known.underExternal converts external applications domain admitted) checked = some cert) :
    read converts external applications ordinary packets known (Read.product selected checked) =
      some (FibreCertificate.productOf selected checked.tree.evaluate cert
        (SignatureNativePrefixExternalPiCertificates.productSupport selected P checked.tree.evaluate cert.support)) := by
  change ordinary ⟨.externalProduct selected checked.tree, checked.leaves⟩ = none at missing
  simp only [read, Read.product, derive, missing, Option.orElse_none, dite_eq_left admitted, found]
  rfl

theorem read_recorded_application (known : ScopeEvidence host site) {address token : Nat}
    {packet : CertifiedRead host site (.externalApply (.variable address) token)}
    (found : known.functions.read (.externalApply (.variable address) token) = some packet) :
    ∃ cert, read converts external applications ordinary packets known packet.read = some cert := by
  rcases packet with ⟨⟨tree, leaves⟩, exactRead⟩
  cases tree with
  | known meaning =>
    let checked := Read.known meaning leaves
    change known.functions.read (.externalApply (.variable address) token) = some ⟨checked, exactRead⟩ at found
    cases prior : ordinary checked with
    | some cert => exact ⟨cert, read_ordinary converts external applications ordinary packets known checked prior⟩
    | none =>
      have storedRead : stored known.functions checked = some (FibreCertificate.ofUnit exactRead) := by
        simp [stored, found]
        rfl
      change ∃ cert, (ordinary checked).orElse (fun _ => (stored known.functions checked).orElse (fun _ => storedApplication packets known checked)) = some cert
      rw [prior, Option.orElse_none, storedRead]
      exact ⟨_, rfl⟩

theorem read_recorded_call (known : ScopeEvidence host site) {function : RawTerm} (step : Operand)
    {packet : Answer host site (step.apply function)}
    (found : packets known (step.apply function) = some packet) :
    ∃ cert, read converts external applications ordinary packets known packet.1 = some cert := by
  have storedRead : storedApplication packets known packet.1 = some packet.2 := by
    simp [storedApplication, found]
  cases prior : ordinary packet.1 with
  | some cert => exact ⟨cert, read_ordinary converts external applications ordinary packets known packet.1 prior⟩
  | none =>
    have available {A : Type (u+2)} (earlier : Option A) (fallback : A) :
        ∃ cert, earlier.orElse (fun _ => some fallback) = some cert := by
      cases earlier <;> exact ⟨_, rfl⟩
    rcases packet with ⟨⟨tree, leaves⟩, exactRead⟩
    cases step <;> cases tree <;> simp only [read, derive, prior, storedCode, Option.orElse_none, storedRead]
    all_goals exact available _ _

abbrev read_recorded_positive (known : ScopeEvidence host site) {function argument : RawTerm}
    {packet : Answer host site (.positiveApply function argument)}
    (found : packets known (.positiveApply function argument) = some packet) :=
  read_recorded_call converts external applications ordinary packets known (.positive argument) found

theorem read_recorded_code (state : ScopeEvidence host site) {address : Nat}
    {checked : Read host site (.variable address)} (found : state.codes.variableAt address = some checked)
    {supported : SupportedSlots state.codes} (hasSupport : state.supported = some supported) :
    ∃ cert, read converts external applications ordinary packets state checked = some cert := by
  have recovered := storedCode_replays state.codes state.supported found hasSupport
  cases prior : ordinary checked with
  | some cert => exact ⟨cert, read_ordinary converts external applications ordinary packets state checked prior⟩
  | none =>
    rcases checked with ⟨tree, leaves⟩
    cases tree <;> simp only [read, derive, prior, Option.orElse_none, recovered, Option.orElse_some]
    all_goals exact ⟨_, rfl⟩

theorem product_available {token : Nat} {domain : Fibrant.{u+1,u} scope.base} {body : RawTerm}
    (selected : host.external.type scope.base token = some domain) (checked : Read host (site.externalBinder domain) body)
    (known : ScopeEvidence host site) (admitted : Admits domain.family.projection)
    {cert : FibreCertificate (P := P) checked.tree.evaluate.endpoint (checked.tree.motions checked.leaves)}
    (found : read converts external applications ordinary packets
      (known.underExternal converts external applications domain admitted) checked = some cert) :
    ∃ productCert, read converts external applications ordinary packets known (Read.product selected checked) = some productCert := by
  cases prior : ordinary (Read.product selected checked) with
  | some ready => exact ⟨ready, read_ordinary converts external applications ordinary packets known (Read.product selected checked) prior⟩
  | none => exact ⟨_, read_product converts external applications ordinary packets selected checked known admitted prior found⟩

end
end NatCubical.Glue.Sections.SignatureNativeScopedGuardCertificates
