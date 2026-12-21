import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativePositiveSlotSupport

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} {code : Term scope.total russellUniverse.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A positive opening keeps each code's original derivation requirements.
    This also applies when the binder opens the selected whole relative path. -/
def supported (chosen : Positive host site written code) (slots : CodeSlots host site)
    (known : SupportedSlots slots) : SupportedSlots (slots.openPositive chosen) where
  evidence {slot} {value} found := by
    cases slot with
    | zero =>
      rw [slots.openPositive_fresh chosen] at found
      cases found
    | succ slot =>
      rw [slots.openPositive_retained chosen slot] at found
      cases atSlot : slots.variableAt slot with
      | none => simp [atSlot] at found
      | some original =>
        rw [atSlot, Option.map_some] at found
        cases Option.some.inj found
        let evidence := known.evidence atSlot
        exact ⟨evidence.inputs, evidence.paths⟩

end
end NatCubical.Glue.Sections.SignatureNativePositiveSlotSupport
