import CubicalSignatureNativeIndexedExternalApplicationExample
import CubicalSignatureNativeIndexedCodeLineRecipeSearch

namespace NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationFallback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawType checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeIndexedExternalApplicationExample (site reached state operand identity candidate candidate_present line_inferred)
open SignatureNativeAutomaticPointQueries (native choices queries)
open SignatureNativeRawMemberSlotIdentityCompiler (resolver)
open SignatureNativeRawTapeCompiler (Head compile compile_after_head accepted readHead)
open SignatureNativeComputedEndpointIdentityReads (readLine)

noncomputable section

private abbrev Admitted {D C : Context.{0}} (_ : Map D C) : Prop := True
private abbrev conversions : ConversionReplay host.identity host.identity :=
  SignatureNativeRecursiveReplayExample.conversions
private abbrev kernel : Kernel host host Admitted := SignatureNativeExternalKernelExample.kernel
private abbrev initialBase := SignatureNativePathInputRule.Clock.{0}

/-- The same computed name is covered by the original typed recipe
    search using both generated-index witnesses. -/
theorem indexed_recipe :
    (SignatureNativeIndexedCodeLineRecipeSearch.compile
      (queries host (SignatureNativeMixedPrefixes.Prefix.native initialBase)) site identity).isSome :=
  SignatureNativeIndexedCodeLineRecipeSearch.compile_complete _
    (SignatureNativeIndexedCodeLineRecipeSearch.Coverage.ofIndices _ candidate candidate candidate_present candidate_present)

variable (applications : ApplicationReads host host Admitted)

private abbrev ordinary := resolver (choices initialBase host) conversions kernel applications fun _ => True.intro
private abbrev driver := native (B := initialBase) conversions kernel applications fun _ => True.intro

/-- The original automatic resolver takes its indexed fallback at the
    nonvariable external application, because both retained readers miss. -/
theorem native_reads {checked} (inferred : readLine host site operand operand = some checked) :
    readHead (driver applications) state identity = some (.namedCodeLine checked) := by
  have previous : (ordinary applications).namedLine state operand operand = none := rfl
  have before : (ordinary applications).codeLine state operand operand = none := rfl
  exact SignatureNativeAutomaticPointQueries.indexed_code_identity_head conversions kernel applications
    (fun _ => True.intro) state before previous inferred

/-- The real tape compiler installs the computed equality and continues
    at the resulting prefix with the next unmodified written declaration. -/
theorem native_compiles :
    ∃ result, compile (driver applications) site state [identity, .typeUniverse] = some result ∧
      checkSignature host reached [identity, .typeUniverse] = some result.finalScope := by
  obtain ⟨checked, inferred, _⟩ := line_inferred
  have found := native_reads applications inferred
  have next := compile_after_head (driver applications) state found [.typeUniverse]
  have selected : (compile (driver applications) site state [identity, .typeUniverse]).isSome := by
    rw [next]
    rfl
  obtain ⟨result, rendered⟩ := Option.isSome_iff_exists.mp selected
  exact ⟨result, rendered, accepted (driver applications) result⟩

end
end NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationFallback
