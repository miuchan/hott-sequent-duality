import CubicalSignatureNativeIndexedExternalApplicationFallback
import CubicalSignatureNativeComputedEndpointRoofAdmission

namespace NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeIndexedExternalApplicationExample (site reached state operand identity operand_inferred)
open SignatureNativeIndexedExternalApplicationFallback (native_reads)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeComputedEndpointIdentityReads (certify head readLine_replays)
open SignatureNativeComputedEndpointRoofAdmission (carrierLineVacant)
open SignatureNativeRawTapeCompiler (Head Tape compile)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeHeadRoofAdmission (Admitted installHead compile_admitted)

noncomputable section

private abbrev Allowed {D C : Context.{0}} (_ : Map D C) : Prop := True
private abbrev conversions : ConversionReplay host.identity host.identity :=
  SignatureNativeRecursiveReplayExample.conversions
private abbrev kernel : Kernel host host Allowed := SignatureNativeExternalKernelExample.kernel
private abbrev initialBase := SignatureNativePathInputRule.Clock.{0}
private abbrev oldPrefix := SignatureNativeMixedPrefixes.Prefix.native initialBase
private abbrev prior : Model oldPrefix :=
  Model.ofInitial (SignatureNativeMixedTelescopeInitiality.native initialBase).initial

private theorem priorVacant
    (value : ((SignatureNativePrefixDisplayPresentation.native oldPrefix.paths).endpoint.family prior.object).family.total.At 0) :
    False :=
  ((SignatureNativeDependentSortDisplays.unpack prior.object).apply value).2.elim

variable (applications : ApplicationReads host host Allowed)

private abbrev driver := native (B := initialBase) conversions kernel applications fun _ => True.intro

/-- The actual automatic compiler installs the computed line over the
    reached native initial model, then replays the original universe
    suffix. Its roof-initial result restricts to the exact earlier model. -/
theorem native_compiles_initial :
    ∃ result, compile (driver applications) site state [identity, .typeUniverse] = some result ∧
      checkSignature host reached [identity, .typeUniverse] = some result.finalScope ∧
      ∃ final : Model result.finalPrefix, result.tape.replay.restriction.functor.obj final.object = prior.object := by
  obtain ⟨read, selected⟩ := Option.isSome_iff_exists.mp operand_inferred
  let first := head (certify read) (certify read)
  let last : Head host first.bound .typeUniverse := .universe
  let tape := Tape.cons first (.cons last (.nil last.bound))
  have accepts : tape.Fits (driver applications) state :=
    ⟨native_reads applications (readLine_replays selected selected), rfl, trivial⟩
  let atFirst := carrierLineVacant read read prior.object priorVacant
  have ready : Admitted host tape prior := .cons atFirst (.cons PUnit.unit (.nil _))
  obtain ⟨result, computed, _, checked, final⟩ := compile_admitted (resolver := driver applications) tape state accepts ready
  exact ⟨result, computed, checked, final⟩

end
end NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationInitiality
