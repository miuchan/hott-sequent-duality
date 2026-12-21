import CubicalSignatureNativeSemanticTableCodeExample
import CubicalSignatureNativeAutomaticPointQueries

namespace NatCubical.Glue.Sections.SignatureNativeSemanticTableCodeFallback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (checkSignature)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExternalKernelExample (host kernel)
open SignatureNativeIndexedExternalApplicationExample (operand reached)
open SignatureNativeSemanticTableCodeExample (site identity readLine finite_misses semantic_line)
open SignatureNativeAutomaticPointQueries (native choices computedOperand computedNamedLine)
open SignatureNativeRawMemberSlotIdentityCompiler (State resolver readAtState)
open SignatureNativeRawTapeCompiler (readHead compile compile_after_head accepted)

noncomputable section

private abbrev base := SignatureNativePathInputRule.Clock.{0}
private abbrev Admitted {D C : Context.{0}} (_ : Map D C) : Prop := True
private abbrev conversions : ConversionReplay host.identity host.identity :=
  SignatureNativeRecursiveReplayExample.conversions

/-- The caller contributes its real table chart, with no recorded
    endpoint or application certificate in any of the retained tables. -/
def state : State host site where
  codes := ⟨fun _ => none⟩
  members := ⟨fun _ => none⟩
  certificates := none
  externalCodes := SignatureNativeFreshExternalUniverseTape.CertifiedExternalFunctions.empty host site
  positiveCodes := SignatureNativeFreshPositiveUniverseTape.Functions.empty host site
  universeSpines := SignatureNativeInstalledUniverseSpines.Functions.empty host site
  decodedSpines := SignatureNativeInstalledDecodedSpines.Functions.empty host site
  codePathSpines := SignatureNativeInstalledCodePathSpines.Functions.empty host site

variable (applications : ApplicationReads host host Admitted)

private abbrev ordinary := resolver (choices base host) conversions kernel applications fun _ => True.intro
private abbrev driver := native (B := base) conversions kernel applications fun _ => True.intro

/-- The actual default reader selects the semantic line of the
    unenumerated table application. -/
theorem semantic_head {found} (actual : readLine = some found) :
    readHead (driver applications) state identity = some (.namedCodeLine found) := by
  have noOrdinary : (ordinary applications).codeLine state operand operand = none := rfl
  have noNamed : (ordinary applications).namedLine state operand operand = none := rfl
  have noStored : readAtState (choices base host) conversions kernel applications state operand = none := rfl
  have noFinite : SignatureNativeComputedEndpointIdentityReads.readOperand host site operand = none := by
    rw [SignatureNativeComputedEndpointIdentityReads.readOperand, finite_misses]
    rfl
  have noBatched : SignatureNativeBatchedComputedIdentity.readOperand (choices base host) conversions kernel applications
      (fun _ => True.intro) state operand = none := rfl
  have noFiniteLine : SignatureNativeComputedEndpointIdentityReads.readLine host site operand operand = none := by
    simp only [SignatureNativeComputedEndpointIdentityReads.readLine, noFinite, Option.bind_eq_bind, Option.bind_none]
  have selectedOperand : computedOperand conversions kernel applications (fun _ => True.intro) state operand =
      SignatureNativeSemanticCodeLineSearch.readOperand host site operand := by
    simp only [computedOperand, noStored, noFinite, noBatched, Option.bind_none, Option.orElse_none]
    cases SignatureNativeSemanticCodeLineSearch.readOperand host site operand <;> rfl
  have computed : computedNamedLine conversions kernel applications (fun _ => True.intro) state operand operand =
      some found := by
    simp only [computedNamedLine, noFiniteLine, Option.orElse_none, selectedOperand]
    exact actual
  simp only [identity, readHead, noOrdinary, noNamed, computed, Option.orElse_none]

/-- The compiler uses the actual returned table line and then reads the
    unchanged universe suffix in its new lexical scope. -/
theorem native_compiles :
    ∃ result, compile (driver applications) site state [identity, .typeUniverse] = some result ∧
      checkSignature host reached [identity, .typeUniverse] = some result.finalScope := by
  obtain ⟨line, source⟩ := Option.isSome_iff_exists.mp semantic_line
  have head := semantic_head applications source
  have compiled : (compile (driver applications) site state [identity, .typeUniverse]).isSome := by
    rw [compile_after_head (driver applications) state head [.typeUniverse]]
    rfl
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp compiled
  exact ⟨result, found, accepted (driver applications) result⟩

end
end NatCubical.Glue.Sections.SignatureNativeSemanticTableCodeFallback
