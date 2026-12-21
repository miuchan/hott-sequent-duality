import CubicalSignatureNativeRawCodeFrontend
import CubicalSignatureNativePrefixDecodedDeclarationCertificates
import CubicalSignatureNativeRawMemberIdentity

namespace NatCubical.Glue.Sections.SignatureNativeRetainedSlotCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource
  (Boundary Declaration next bind weakenSite weakenMeaning weakenMeaning_endpoint weakenMeaning_motions
    retainVariable retainVariable_endpoint retainVariable_motions forgetSlot)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint weakenMotions weakenNaming weakenEndpointSupport)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate Requirements synthesize)
open SignatureNativeRawCodeFrontend (CodeSlots Read)

universe u

noncomputable section
set_option maxHeartbeats 1050000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {installed : RawTerm} {declared : Meaning host site installed} {motion : Motions declared.endpoint}
  {boundary : Boundary declared motion} (head : Declaration declared motion boundary)

section Certificates

variable {source : RawTerm} (earlier : Meaning host site source)
  {earlierMotion : Motions earlier.endpoint} (known : Certificate (P := P) earlier.endpoint earlierMotion)

private def forgetCertificate :
    Certificate (P := next head) (weakenEndpoint boundary.rule head.naming earlier.endpoint)
      (weakenMotions boundary.rule head.naming earlierMotion) :=
  ⟨weakenNaming boundary.rule head.naming known.naming,
    weakenEndpointSupport boundary.rule head.naming head.fibres
      (P.generated_supported site.generated) head.support known.support,
    known.terminal⟩

/-- A certificate stays valid on the actual prior family after
    installing a guarded declaration and forgetting its fresh field. -/
def weaken :
    Certificate (P := next head) (weakenMeaning head earlier).endpoint (weakenMeaning_motions head earlier earlierMotion) :=
  (forgetCertificate head earlier known).changeEndpoint (weakenMeaning_endpoint head earlier).symm

end Certificates

variable {slot : Nat} (earlier : Meaning host site (.variable slot))
  {earlierMotion : Motions earlier.endpoint} (known : Certificate (P := P) earlier.endpoint earlierMotion)

/-- The shifted code retains the original whole path names, matching
    limits and terminal fibre through the actual guard installation. -/
def retained :
    Certificate (P := next head) (retainVariable head earlier).endpoint (retainVariable_motions head earlier earlierMotion) :=
  ((weaken head earlier known).reindex (forgetSlot head).arity
    ((next head).generated_supported (bind head).generated)
    ((next head).generated_supported (weakenSite head site).generated)).changeEndpoint
      (retainVariable_endpoint head earlier).symm

variable (slots : CodeSlots host site)

/-- A previously certified lookup supplies the exact requirements of
    the ordinary successor table. In particular the retained
    interpreted leaf does not require a new semantic certificate. -/
theorem guardedAppend {before : Read host site (.variable slot)} (found : slots.variableAt slot = some before)
    (requires : Requirements before.tree before.leaves) :
    ∃ after, (slots.guardedAppend head).variableAt (slot+1) = some after ∧
      Nonempty (Requirements after.tree after.leaves) := by
  let read := Read.known (retainVariable head before.tree.evaluate)
    (retainVariable_motions head before.tree.evaluate (before.tree.motions before.leaves))
  refine ⟨read, ?_, ⟨retained head before.tree.evaluate (synthesize before.tree before.leaves requires)⟩⟩
  simp only [CodeSlots.guardedAppend, found]
  rfl

section Identity

open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember meaning)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixMemberIdentityTerminal (terminalThin)
open SignatureNativeRawTapeCompiler (Represented)

variable {domain left right : RawTerm} (operand : Meaning host site domain)
  (operandMotion : Motions operand.endpoint) (cert : Certificate (P := P) operand.endpoint operandMotion)
  (first : SectionRead operand operandMotion left) (last : SectionRead operand operandMotion right)
  (writtenBoundary : ∀ (a : SelectedMember operand operandMotion left) (b : SelectedMember operand operandMotion right),
    Boundary (meaning operand operandMotion a b) (meaningPaths operand operandMotion a b cert.naming).1)

private abbrev terminalCertificate :=
  SignatureNativePrefixGuardedEndpointSource.unitTerminal (Boundary.unconstrained operand operandMotion) cert.terminal

/-- Build the original identity declaration at the two selected members
    and the boundary checked at that exact pair. -/
def identityAt (a : SelectedMember operand operandMotion left)
    (b : SelectedMember operand operandMotion right)
    (boundary : Boundary (meaning operand operandMotion a b) (meaningPaths operand operandMotion a b cert.naming).1) :
    Represented host site (.memberIdentity domain left right) :=
  SignatureNativeRawMemberIdentity.represented operand operandMotion a b cert.naming cert.support
    (terminalThin (Boundary.unconstrained operand operandMotion).rule P.terminal.obj
      (terminalCertificate operand operandMotion cert)) boundary

/-- A fully certified operand family supplies the identity's naming,
    matching and terminal-fibre inputs. The query performs both source
    conversions and installs the written boundary at the selected pair. -/
def identityDeclaration : Option (Represented host site (.memberIdentity domain left right)) :=
  match first.select, last.select with
  | some a, some b =>
    some (identityAt operand operandMotion cert a b (writtenBoundary a b))
  | _, _ => none

theorem identityDeclaration_exact :
    (identityDeclaration operand operandMotion cert first last writtenBoundary).isSome ↔
      (host.atMember operand.code first.value.lexical).isSome ∧ (host.atMember operand.code last.value.lexical).isSome := by
  rw [← first.select_exact, ← last.select_exact]
  cases foundFirst : first.select <;> cases foundLast : last.select <;>
    simp [identityDeclaration, foundFirst, foundLast]

end Identity

end
end NatCubical.Glue.Sections.SignatureNativeRetainedSlotCertificates
