import CubicalSignatureNativeEndpointCertificateDescent

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointCertificateReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeEndpointCertificateDescent (Comparison)
open SignatureNativeRawComputedJInstallation (Checked)
open SignatureNativeComputedEndpointIdentityReads (line)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)

/-- The exact downstairs geometry consists of a literal Cartesian
    comparison and recovery of the chosen family at the selected
    section. No strictness of the selected section is assumed. -/
structure Geometry where
  endpoint : Endpoint site.input
  motion : Motions endpoint
  comparison : Comparison point.resolution.toArgument motion point.motion
  selected : ∀ X, ((point.endpoint.family X).reindex (point.select X)) = endpoint.family X

variable {point} (geometry : Geometry point)

private def reindexComparison {E : Endpoint site.input} (motion : Motions E)
    {old : Endpoint point.resolution.arity} {moves : Motions old}
    (same : reindex E point.resolution.toArgument = old)
    (exactMotion : HEq (reindexMotions E point.resolution.toArgument motion) moves) :
    Comparison point.resolution.toArgument motion moves := by
  cases same
  cases eq_of_heq exactMotion
  exact Comparison.reindexed point.resolution.toArgument motion

/-- Exact reindexing of the whole interpreted endpoint, including its
    chosen operations and motion, gives the chart directly. It is weaker
    than asking the producing program's terminal argument to descend. -/
def Geometry.ofReindex (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)
    {E : Endpoint site.input} (motion : Motions E)
    (same : reindex E point.resolution.toArgument = point.endpoint)
    (exactMotion : HEq (reindexMotions E point.resolution.toArgument motion) point.motion) : Geometry point where
  endpoint := E
  motion := motion
  comparison := reindexComparison motion same exactMotion
  selected X :=
    (congrArg (fun family : Endpoint point.resolution.arity => (family.family X).reindex (point.select X)) same.symm).trans
      (((E.family X).reindex_compose (point.resolution.toArgument.map X) (point.select X)).trans
        ((congrArg (E.family X).reindex (point.selects X)).trans (E.family X).reindex_identity))

theorem original_names (X : P.models.Obj) :
    (geometry.endpoint.family X).classify = (site.chart X).thenMap point.code.name :=
  (congrArg Fibrant.classify ((geometry.selected X).symm.trans (point.decodes X))).trans
    (Russell.classify_decodeFibrant _)

private def meaning : Meaning host site written :=
  ⟨point.code, point.checked, Action.ofEndpoint site geometry.endpoint (original_names geometry)⟩

private theorem meaning_endpoint : (meaning geometry).endpoint = geometry.endpoint :=
  Action.ofEndpoint_exact site geometry.endpoint (original_names geometry)

/-- Recover all of the original certificate from the localized one, via
    reflection across the exact endpoint chart. The caller's arity support
    is obtained from its actual generated shape. -/
def certificate : FibreCertificate (P := P) geometry.endpoint geometry.motion :=
  geometry.comparison.reflect point.resolution (P.generated_supported site.generated) point.certificate

/-- The original code is eligible for a named code identity as soon as
    its exact localized geometry has a Cartesian chart on the caller.
    The named-identity reader needs no original terminal argument map. -/
def operand : Checked host site written := by
  let moves : Motions (meaning geometry).endpoint := (meaning_endpoint geometry).symm ▸ geometry.motion
  exact ⟨Read.known (meaning geometry) moves, (certificate geometry).changeEndpoint (meaning_endpoint geometry).symm⟩

theorem operand_endpoint : (operand geometry).1.tree.evaluate.endpoint = geometry.endpoint :=
  meaning_endpoint geometry

theorem operand_motion : HEq ((operand geometry).1.tree.motions (operand geometry).1.leaves) geometry.motion :=
  eqRec_heq _ _

theorem operand_code : (operand geometry).1.tree.evaluate.code = point.code := rfl

/-- Test an original endpoint chart by exact equality of the localized
    reindexing and by equality of the original model motion. The test
    uses no terminal-program argument or independent certificate. -/
def checkReindex (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)
    {E : Endpoint site.input} (motion : Motions E) : Option (Checked host site written) := by
  classical
  exact if exact : reindex E point.resolution.toArgument = point.endpoint ∧
      HEq (reindexMotions E point.resolution.toArgument motion) point.motion then
    some (operand (Geometry.ofReindex point motion exact.1 exact.2))
  else none

theorem checkReindex_replays {E : Endpoint site.input} (motion : Motions E)
    (same : reindex E point.resolution.toArgument = point.endpoint)
    (exactMotion : HEq (reindexMotions E point.resolution.toArgument motion) point.motion) :
    checkReindex point motion = some (operand (Geometry.ofReindex point motion same exactMotion)) := by
  classical
  simp only [checkReindex, dite_eq_left (And.intro same exactMotion)]

theorem checkReindex_exact {E : Endpoint site.input} (motion : Motions E) :
    (checkReindex point motion).isSome ↔
      reindex E point.resolution.toArgument = point.endpoint ∧
        HEq (reindexMotions E point.resolution.toArgument motion) point.motion := by
  classical
  unfold checkReindex
  split <;> simp_all

section Identity

variable {first last : RawTerm} {lower : SignatureNativeLocalizedDecodedPoint.Checked host site first}
  {upper : SignatureNativeLocalizedDecodedPoint.Checked host site last}
  (firstChart : Geometry lower) (lastChart : Geometry upper)

/-- Two independently localized endpoint replays can determine the
    original named code line, even over different auxiliary resolutions. -/
def originalLine : SignatureNativeRawNamedCodeIdentity.Checked host site first last :=
  line (operand firstChart) (operand lastChart)

theorem originalLine_checks :
    RawType.elaborate host scope (.codeIdentity first last) = some (originalLine firstChart lastChart).header.type :=
  (originalLine firstChart lastChart).accepts

theorem originalLine_end (side : Bool) :
    (originalLine firstChart lastChart).ends side =
      (if side then lastChart.endpoint else firstChart.endpoint) := by
  cases side
  · exact operand_endpoint firstChart
  · exact operand_endpoint lastChart

end Identity

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointCertificateReplay
