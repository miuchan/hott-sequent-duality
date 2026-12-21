import CubicalSignatureNativeNamedCodeIdentityCertificate
import CubicalSignatureNativeRestrictedCodeSlots

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeSlotRetention

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawNamedCodeIdentity (Checked)

universe u

noncomputable section
set_option maxHeartbeats 200000

variable {K : Context.{u}} {P : Prefix K} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (line : Checked host site first last)

abbrev inherited {slot : Nat} (read : Read host site (.variable slot)) :=
  SignatureNativeRestrictedCodeSlots.inherited line.restriction line.coordinates read

abbrev inherited_endpoint {slot : Nat} (read : Read host site (.variable slot)) :=
  SignatureNativeRestrictedCodeSlots.inherited_endpoint line.restriction line.coordinates read

abbrev inheritedMotion {slot : Nat} (read : Read host site (.variable slot)) :=
  SignatureNativeRestrictedCodeSlots.inheritedMotion line.restriction line.coordinates read

private def substitution : Substitution line.bound line.earlierSite :=
  ⟨Morphism.id line.bound.input, baseProjection line.header.type, line.bound_old⟩

/-- The old code is read at the actual ancestor with its old whole motion,
    and shifted along the binder of the original checked code identity. -/
def retained {slot : Nat} (read : Read host site (.variable slot)) : Read host line.bound (.variable (slot+1)) :=
  SignatureNativeRestrictedCodeSlots.retained line.restriction line.coordinates (substitution line)
    (ScopeWeakening.bind scope line.header.type) rfl rfl read

/-- The fresh path occupies position zero; all earlier codes are shifted once. -/
def append (slots : CodeSlots host site) : CodeSlots host line.bound where
  variableAt
    | 0 => none
    | slot+1 => (slots.variableAt slot).map (retained line)

theorem retained_at (slots : CodeSlots host site) {slot : Nat} {read : Read host site (.variable slot)}
    (check : slots.variableAt slot = some read) : (append line slots).variableAt (slot+1) = some (retained line read) := by
  simp only [append, check, Option.map_some]

/-- Complete code lookup stays complete across the actual named code-line bind. -/
theorem complete (slots : CodeSlots host site) (found : slots.Complete) : (append line slots).Complete := by
  intro slot code checks
  cases slot with
  | zero => cases checks
  | succ slot =>
    obtain ⟨before, beforeAt⟩ := CodeSlots.code_before (ScopeWeakening.bind scope line.header.type) checks
    obtain ⟨read, previous⟩ := found beforeAt
    exact ⟨retained line read, retained_at line slots previous⟩

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeSlotRetention
