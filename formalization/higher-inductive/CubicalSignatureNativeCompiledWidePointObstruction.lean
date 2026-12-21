import CubicalSignatureNativeWidePointObstruction
import CubicalSignatureNativeAutomaticPointQueries

namespace NatCubical.Glue.Sections.SignatureNativeCompiledWidePointObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawSignature checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeWidePointObstruction
  (earlier result openedScope openedSite openedMeaning openedMeaning_endpoint checkedPaths checkedMotions checkedDeclaration
   CheckedLocalization checked_no_weakly_initial)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeFreshExternalUniverseTape (CertifiedExternalFunctions)
open SignatureNativeRawMemberSlotIdentityCompiler (State readAtState guardCertificateAt)
open SignatureNativeRawTapeCompiler (Head Represented Tape Result readHead compile compile_after_head accepted)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} (before : Prefix B) (host : Host.{u})

def written : RawSignature := [.decode (.variable 0)]

private def leaf : Read host (openedSite before) (.variable 0) :=
  Read.known (openedMeaning before host) (checkedMotions before host)

private def certificate : Certificate (P := earlier before) (openedMeaning before host).endpoint (checkedMotions before host) where
  naming := ofExactPaths _ (checkedPaths before host)
  support := (checkedDeclaration before host).support
  terminal := (congrArg (fun entry : Endpoint (openedSite before).input => entry.family (earlier before).terminal.obj)
    (openedMeaning_endpoint before host)).trans (unit_reindex ((result before).map (earlier before).terminal.obj))

private def slots : CodeSlots host (openedSite before) where
  variableAt
    | 0 => some (leaf before host)
    | _ + 1 => none

private def support : SupportedSlots (slots before host) where
  evidence {slot} {value} found := by
    cases slot with
    | zero =>
      have same : leaf before host = value := Option.some.inj found
      subst value
      exact ⟨certificate before host, checkedPaths before host⟩
    | succ _ => cases found

/-- The wide opened scope supplies its actual checked old code and its
native endpoint certificate in the ordinary retained slot table. -/
def state : State host (openedSite before) where
  codes := slots before host
  members := ⟨fun _ => none⟩
  certificates := some (support before host)
  externalCodes := CertifiedExternalFunctions.empty host (openedSite before)
  positiveCodes := SignatureNativeFreshPositiveUniverseTape.Functions.empty host (openedSite before)
  universeSpines := SignatureNativeInstalledUniverseSpines.Functions.empty host (openedSite before)
  decodedSpines := SignatureNativeInstalledDecodedSpines.Functions.empty host (openedSite before)
  codePathSpines := SignatureNativeInstalledCodePathSpines.Functions.empty host (openedSite before)

private def field : Represented host (openedSite before) (.variable 0) :=
  let read := leaf before host
  let boundary := Boundary.unconstrained read.tree.evaluate (read.tree.motions read.leaves)
  ⟨read.tree, read.leaves, boundary, (FibreCertificate.ofUnit (certificate before host)).declaration boundary⟩

def head : Head host (openedSite before) (.decode (.variable 0)) := .represented (field before host)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ profile : Context.{u}, Admits (Map.identityMap profile))

private abbrev choices := SignatureNativeAutomaticPointQueries.choices B host
private abbrev native := SignatureNativeAutomaticPointQueries.native (B := B) (host := host) converts external applications identity

private theorem code_reads : readAtState (choices host) converts external applications (state before host) (.variable 0) =
    some (leaf before host) := rfl

private theorem stored_certificate : guardCertificateAt (choices host) converts external applications (state before host)
    (leaf before host) = some (FibreCertificate.ofUnit (certificate before host)) := by
  have reads := SignatureNativeScopedGuardCertificates.storedCode_replays (slots before host) (some (support before host))
    (read := leaf before host) (known := support before host) rfl rfl
  change SignatureNativeScopedGuardCertificates.storedCode (slots before host) (some (support before host)) (leaf before host) =
    some (FibreCertificate.ofUnit (certificate before host)) at reads
  change (none : Option (FibreCertificate _ _)).orElse (fun _ =>
    (SignatureNativeScopedGuardCertificates.storedCode (slots before host) (some (support before host)) (leaf before host)).orElse
      (fun _ => _)) = _
  rw [Option.orElse_none, reads]
  rfl

/-- The ordinary native resolver installs the actual independent
wide-point declaration from the original written decode. -/
theorem native_head : readHead (native host converts external applications identity) (state before host) (.decode (.variable 0)) =
    some (head before host) := by
  have read : (native host converts external applications identity).represented (state before host) (.variable 0) =
      some (field before host) := by
    change ((readAtState (choices host) converts external applications (state before host) (.variable 0)).bind fun read =>
      (SignatureNativeCodeSlotResolver.representRead (choices host) read).orElse fun _ =>
        (guardCertificateAt (choices host) converts external applications (state before host) read).bind fun cert =>
          ((choices host).boundary read).map fun checked => ⟨read.tree, read.leaves, checked, cert.declaration checked⟩).orElse _ = _
    have missing : SignatureNativeCodeSlotResolver.representRead (choices host) (leaf before host) = none := rfl
    rw [code_reads before host converts external applications, Option.bind_some, missing, Option.orElse_none,
      stored_certificate before host converts external applications]
    rfl
  have ordinary : (SignatureNativeRawMemberSlotIdentityCompiler.resolver (choices host) converts external applications identity).represented
      (state before host) (.variable 0) = some (field before host) := read
  simp only [readHead, ordinary, head]

def compiled : Result (native host converts external applications identity) (openedSite before) written :=
  ⟨(head before host).next, _, (head before host).bound, .cons (head before host) (.nil (head before host).bound),
    (native host converts external applications identity).advance (state before host) (head before host)⟩

theorem compiles : compile (native host converts external applications identity) (openedSite before) (state before host) written =
    some (compiled before host converts external applications identity) :=
  (compile_after_head (native host converts external applications identity) (state before host)
    (native_head before host converts external applications identity) []).trans rfl

theorem checker_accepts : checkSignature host openedScope.{u} written =
    some (compiled before host converts external applications identity).finalScope :=
  accepted _ (compiled before host converts external applications identity)

abbrev compiledLocalization :=
  let last := (compiled before host converts external applications identity).finalPrefix
  Localization.category (D := last.models) last.Marked

/-- The ordinary compiler succeeds, yet its actual marked localization
has no weakly initial object at the declared small result universe. -/
theorem compiled_no_weakly_initial (candidate : (compiledLocalization before host converts external applications identity).Obj)
    (outgoing : ∀ target : (compiledLocalization before host converts external applications identity).Obj,
      Nonempty ((compiledLocalization before host converts external applications identity).Hom candidate target)) : False :=
  checked_no_weakly_initial before host candidate outgoing

section Concrete

private abbrev witnessBase := SignatureNativeWidePointObstruction.parameters.{0}
private abbrev witnessPrefix := Prefix.native witnessBase
private abbrev witnessHost := SignatureNativeRecursiveReplayExample.host
private abbrev witnessConversions : ConversionReplay witnessHost.identity witnessHost.identity :=
  SignatureNativeRecursiveReplayExample.conversions
private abbrev witnessKernel := SignatureNativeRecursiveReplayExample.kernel
private abbrev witnessApplications := SignatureNativeRecursiveReplayExample.applications
private abbrev witnessIdentity (_ : Context.{0}) := True.intro
private abbrev witnessResolver := native (B := witnessBase) witnessHost witnessConversions witnessKernel witnessApplications witnessIdentity

/-- The obstruction has a concrete raw compiler witness with all replay
interfaces supplied and every external substitution admitted. -/
theorem concrete_counterexample :
    ∃ output : Result witnessResolver (openedSite witnessPrefix) written,
      compile witnessResolver (openedSite witnessPrefix) (state witnessPrefix witnessHost) written = some output ∧
      checkSignature witnessHost openedScope.{0} written = some output.finalScope ∧
      let actual := Localization.category (D := output.finalPrefix.models) output.finalPrefix.Marked
      ¬ ∃ candidate : actual.Obj, ∀ target : actual.Obj, Nonempty (actual.Hom candidate target) := by
  refine ⟨compiled witnessPrefix witnessHost witnessConversions witnessKernel witnessApplications witnessIdentity,
    compiles witnessPrefix witnessHost witnessConversions witnessKernel witnessApplications witnessIdentity,
    checker_accepts witnessPrefix witnessHost witnessConversions witnessKernel witnessApplications witnessIdentity, ?_⟩
  let actual := compiledLocalization witnessPrefix witnessHost witnessConversions witnessKernel witnessApplications witnessIdentity
  change ¬ ∃ candidate : actual.Obj, ∀ target : actual.Obj, Nonempty (actual.Hom candidate target)
  rintro ⟨candidate, outgoing⟩
  exact compiled_no_weakly_initial witnessPrefix witnessHost witnessConversions witnessKernel witnessApplications
    witnessIdentity candidate outgoing

end Concrete

end
end NatCubical.Glue.Sections.SignatureNativeCompiledWidePointObstruction
