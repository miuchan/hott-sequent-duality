import CubicalSignatureNativeRawCodeFrontend
import CubicalSignatureNativeRetainedWrittenBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeRestrictedCodeSlots

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeRawCodeFrontend (CodeSlots Read)

universe u

noncomputable section

variable {K : Context.{u}} {P Q : Prefix K} (r : Restriction P Q) (coordinates : r.Coordinates)
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

abbrev earlier := SignatureNativeRetainedWrittenBoundaries.site r coordinates site

/-- Interpret a stored code at the ancestor of the current model. -/
def inherited {slot : Nat} (read : Read host site (.variable slot)) : Meaning host (earlier (site := site) r coordinates) (.variable slot) :=
  ⟨read.tree.evaluate.code, read.tree.checked, Action.ofEndpoint (earlier (site := site) r coordinates)
    (endpoint r read.tree.evaluate.endpoint) (fun _ => Russell.classify_decodeFibrant _)⟩

theorem inherited_endpoint {slot : Nat} (read : Read host site (.variable slot)) :
    (inherited r coordinates read).endpoint = endpoint r read.tree.evaluate.endpoint :=
  Action.ofEndpoint_exact (earlier (site := site) r coordinates) (endpoint r read.tree.evaluate.endpoint)
    (fun _ => Russell.classify_decodeFibrant _)

abbrev inheritedMotion {slot : Nat} (read : Read host site (.variable slot)) : Motions (inherited r coordinates read).endpoint :=
  (inherited_endpoint r coordinates read).symm ▸ motions r (read.tree.motions read.leaves)

variable {boundScope : Scope.{u}} {bound : Site Q.paths boundScope}
  (sub : Substitution bound (earlier (site := site) r coordinates))
  (weakens : ScopeWeakening scope boundScope) (same : weakens.map = sub.lexical)
  (one : weakens.offset = 1)

/-- A single binder retains the checked code and its entire stored
    trajectory at the shifted address. -/
def retained {slot : Nat} (read : Read host site (.variable slot)) : Read host bound (.variable (slot+1)) :=
  (congrArg (fun offset => RawTerm.variable (slot+offset)) one) ▸
    Read.retain slot sub weakens same (Read.known (inherited r coordinates read) (inheritedMotion r coordinates read))

/-- Add a binder whose new variable is a member or a path, shifting all previous codes. -/
def append (slots : CodeSlots host site) : CodeSlots host bound where
  variableAt
    | 0 => none
    | slot+1 => (slots.variableAt slot).map (retained r coordinates sub weakens same one)

theorem retained_at (slots : CodeSlots host site) {slot : Nat} {read : Read host site (.variable slot)}
    (check : slots.variableAt slot = some read) :
    (append r coordinates sub weakens same one slots).variableAt (slot+1) = some (retained r coordinates sub weakens same one read) := by
  simp only [append, check, Option.map_some]

end
end NatCubical.Glue.Sections.SignatureNativeRestrictedCodeSlots
