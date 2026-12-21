import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativeExternalSlotSupport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

set_option backward.isDefEq.respectTransparency false in
/-- An external opening keeps each code's lexical address and transports
    its derivation along the actual binder projection. The same leaf
    requirements and exact path requirements certify the transported read. -/
def supported (domain : Fibrant.{u+1,u} scope.base) (slots : CodeSlots host site)
    (known : SupportedSlots slots) : SupportedSlots (slots.external domain) where
  evidence {slot} {value} found := by
    change (slots.variableAt slot).map _ = some value at found
    cases atSlot : slots.variableAt slot with
    | none => simp [atSlot] at found
    | some prior =>
      rw [atSlot, Option.map_some] at found
      cases Option.some.inj found
      let original := known.evidence atSlot
      exact ⟨original.inputs, original.paths⟩

end
end NatCubical.Glue.Sections.SignatureNativeExternalSlotSupport
