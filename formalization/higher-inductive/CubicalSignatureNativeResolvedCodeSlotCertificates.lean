import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeSlotCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeLineCertificates (synthesizePaths)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate synthesize)
open SignatureNativePrefixRestrictions (Restriction identity_motion)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixGuardedEndpoints (weaken weakenEndpoint weakenMotions weakenNaming weakenEndpointSupport)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeCodeSlotResolver (underResolvedEndpoint)
open SignatureNativeRetainedCodeLineCertificates (SupportedRead SupportedSlots singleSlot singleton_lookup)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm} (head : ResolvedEndpoint host site source)

private abbrev ancestry := head.installation.restriction
private abbrev ancestorSite := SignatureNativeRetainedWrittenBoundaries.site (ancestry head) head.installation.coordinates site

private theorem shape_ext {P : Prefix B} {first last : Shape P.paths}
    (spaces : first.space = last.space) (maps : HEq (@first.change) (@last.change))
    (paths : HEq (@first.motion) (@last.motion)) : first = last := by
  cases first
  cases last
  cases spaces
  cases maps
  cases paths
  rfl

/-- The actual endpoint-guard ancestor reads the same earlier shape.
    Its inserted identity at the path apex disappears by the actual
    arity's identity law. -/
theorem retained_shape (input : Shape P.paths) : (ancestry head).shape input = weaken head.rule head.names input := by
  apply shape_ext (first := (ancestry head).shape input) (last := weaken head.rule head.names input) rfl HEq.rfl
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := input) f.old

private theorem endpoint_heq {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (atObjects : HEq first.family last.family)
    (atArrows : HEq (@first.change) (@last.change)) : HEq first last := by
  cases same
  cases first
  cases last
  cases atObjects
  cases atArrows
  rfl

private theorem retained_endpoint (entry : Endpoint site.input) :
    HEq (endpoint (ancestry head) entry) (weakenEndpoint head.rule head.names entry) :=
  endpoint_heq (retained_shape head site.input) HEq.rfl HEq.rfl

private theorem motions_heq {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last)
    {a : Motions first} {b : Motions last} (values : HEq (@a.value) (@b.value)) : HEq a b := by
  cases same
  cases ends
  cases a
  cases b
  cases values
  rfl

private theorem retained_motions {entry : Endpoint site.input} (motion : Motions entry) :
    HEq (motions (ancestry head) motion) (weakenMotions head.rule head.names motion) := by
  refine motions_heq (retained_shape head site.input) (retained_endpoint head entry) ?_
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total entry motion) f.old

private theorem retagPaths {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last) (paths : ExactPaths last) : ExactPaths first := by
  cases same
  cases ends
  exact paths

/-- Exact paths of an earlier interpreted code survive one actual
    resolved endpoint installation, over its original ancestor chart. -/
theorem ancestor_paths {entry : Endpoint site.input} (paths : ExactPaths entry) :
    ExactPaths (endpoint (ancestry head) entry) :=
  retagPaths (retained_shape head site.input) (retained_endpoint head entry)
    ⟨fun f => paths.family f.old, fun f => paths.lower f.old, fun f => paths.upper f.old, fun f => paths.graph f.old⟩

private def retagCertificate {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last)
    {a : Motions first} {b : Motions last} (values : HEq a b)
    (known : Certificate (P := Q) last b) : Certificate (P := Q) first a := by
  cases same
  cases ends
  cases values
  exact known

private def ancestor_certificate {entry : Endpoint site.input} {motion : Motions entry}
    (known : Certificate (P := P) entry motion) :
    Certificate (P := head.next) (endpoint (ancestry head) entry) (motions (ancestry head) motion) :=
  retagCertificate (retained_shape head site.input) (retained_endpoint head entry) (retained_motions head motion)
    ⟨weakenNaming head.rule head.names known.naming,
      weakenEndpointSupport head.rule head.names head.fibres head.supported head.matching known.support,
      known.terminal⟩

private def earlierMeaning {slot : Nat} (value : Read host site (.variable slot)) : Meaning host (ancestorSite head) (.variable slot) :=
  ⟨value.tree.evaluate.code, value.tree.checked, Action.ofEndpoint (ancestorSite head)
    (endpoint (ancestry head) value.tree.evaluate.endpoint) (fun _ => Russell.classify_decodeFibrant _)⟩

private theorem earlierMeaning_endpoint {slot : Nat} (value : Read host site (.variable slot)) :
    (earlierMeaning head value).endpoint = endpoint (ancestry head) value.tree.evaluate.endpoint :=
  Action.ofEndpoint_exact (ancestorSite head) (code := value.tree.evaluate.code)
    (endpoint (ancestry head) value.tree.evaluate.endpoint) (fun _ => Russell.classify_decodeFibrant _)

private theorem present (slot : Nat) (value : Read host site (.variable slot)) :
    ((underResolvedEndpoint head (singleSlot slot value)).variableAt (slot+1)).isSome = true := by
  simp only [underResolvedEndpoint, singleton_lookup, Option.map_some, Option.isSome_some]

/-- Probe the original resolved successor's code read. -/
def appended (slot : Nat) (value : Read host site (.variable slot)) : Read host head.bound (.variable (slot+1)) :=
  ((underResolvedEndpoint head (singleSlot slot value)).variableAt (slot+1)).get (present head slot value)

theorem appended_reads (slots : CodeSlots host site) {slot : Nat} {value : Read host site (.variable slot)}
    (found : slots.variableAt slot = some value) :
    (underResolvedEndpoint head slots).variableAt (slot+1) = some (appended head slot value) := by
  simp only [appended, underResolvedEndpoint, found, singleton_lookup, Option.map_some, Option.get_some]

/-- The retained read on the actual bound site keeps the earlier native
    certificate. The slot's checked argument already determines reindexing. -/
def appended_support {slot : Nat} (value : Read host site (.variable slot)) (known : SupportedRead value) :
    SupportedRead (appended head slot value) := by
  unfold appended
  simp only [underResolvedEndpoint, singleton_lookup, Option.map_some, Option.get_some]
  refine ⟨(ancestor_certificate head (synthesize value.tree value.leaves known.inputs)).changeEndpoint
    (earlierMeaning_endpoint head value).symm, ?_⟩
  change ExactPaths (earlierMeaning head value).endpoint
  exact (earlierMeaning_endpoint head value).symm ▸ ancestor_paths head (synthesizePaths value.tree known.paths)

/-- Preserve stored code-line evidence through the actual resolved
    endpoint guard, even when its input argument varies. -/
def resolvedSupport (slots : CodeSlots host site) (known : SupportedSlots slots) :
    SupportedSlots (underResolvedEndpoint head slots) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases before : slots.variableAt slot with
      | none =>
        simp only [underResolvedEndpoint, before, Option.map_none] at found
        cases found
      | some previous =>
        have same := Option.some.inj (found.symm.trans (appended_reads head slots before))
        subst value
        exact appended_support head previous (known.evidence before)

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeSlotCertificates
