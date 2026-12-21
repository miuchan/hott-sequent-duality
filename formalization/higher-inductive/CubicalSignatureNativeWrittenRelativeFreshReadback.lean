import CubicalSignatureNativeWrittenRelativeBinderChart
import CubicalSignatureNativePositiveRelativeFresh

namespace NatCubical.Glue.Sections.SignatureNativeWrittenRelativeFreshReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativeWrittenBinderCharts (SiteChart nativeCarrierChart)
open SignatureNativeWrittenRelativeBinderChart
  (EndpointReads relativeChart raw wholeArgument reads_line)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePositiveRelativeFresh (sectionValue section_line unpackLine rawValue)
open SignatureNativePathInputExactness (verticalLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written lower upper : RawTerm} (code : CodeRead host site written)
  (first : Endpoint code lower) (last : Endpoint code upper) (X : P.models.Obj)
  (original : SiteChart site code.index (rawSeed (entry := (native P.paths).endpoint) X))
  (names : EndpointReads code first last X original)

private abbrev active := nativeCarrierChart (P := P.paths) (X := X)

/-- Read the entire original relative argument in native coordinates,
including the actual line at every generalized cubical probe. -/
theorem raw_line :
    (((relativeChart code first last X original names).comparison.cells.forward.thenMap
      ((wholeArgument code first last X original names).value (rawSeed (entry := (native P.paths).endpoint) X)).val).thenMap
        (verticalLine (rawSeed (entry := (native P.paths).endpoint) X).project)).thenMap
      (applyPaths (active X).cells.backward) =
      ((SignatureNativePositiveRelativeFresh.line code first last).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (active X).cells.backward.apply (reads_line code first last X original names point)).trans
    ((active X).cells.backward_forward point.val.2)

/-- The original bound proof term, read by the actual lexical checker
at de Bruijn slot zero, computes to the raw whole path projection.
No fresh proof comparison or endpoint equation is assumed here. -/
theorem fresh_reads :
    (((relativeChart code first last X original names).comparison.cells.forward.thenMap
      ((wholeArgument code first last X original names).value (rawSeed (entry := (native P.paths).endpoint) X)).val).thenMap
        (verticalLine (rawSeed (entry := (native P.paths).endpoint) X).project)).thenMap
      (applyPaths (active X).cells.backward) =
      ((rawValue code first last).native.map X).thenMap ((unpackLine code first last).map X) :=
  (raw_line code first last X original names).trans
    (congrArg (fun move => move.map X) (section_line code first last)).symm

theorem fresh_checked :
    RawTerm.elaborate host (scope.decoded (SignatureNativePrefixSourceIdentity.sourceType code first last))
      (.variable 0) = some (rawValue code first last).lexical :=
  (rawValue code first last).checked

end
end NatCubical.Glue.Sections.SignatureNativeWrittenRelativeFreshReadback
