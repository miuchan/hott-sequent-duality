import CubicalSignatureNativeVaryingMarkedLineSpans
import CubicalSignatureMarkedRoofTransformation
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeStructuralCodeLineComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativeVaryingEndpointSemantics (structuralDiagram)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeVaryingCodeLineSpans (endpointComparison endpointComparisonInverse totalFunctor
  endpointFunctor endpointTransformation endpointMarked)
open SignatureNativeVaryingMarkedLineSpans (totalMap_marked)
open SignatureGraphRoofPostcomparison (render)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : CodeDerivation host site first) (upper : CodeDerivation host site last)

private abbrev ends := lineEnds lower.evaluate upper.evaluate

variable (lowerStructural : Structural lower) (upperStructural : Structural upper)

include lowerStructural upperStructural in
theorem endpointMarks : ∀ side, Preserves (P := P) (ends lower upper side)
  | false => (structuralDiagram lower lowerStructural).marked
  | true => (structuralDiagram upper upperStructural).marked

/-- Original structurally generated endpoint codes are naturally
    isomorphic on the localization of their actual varying code lines.
    The two comparisons are the original marked whole-lift projections. -/
def comparison :=
  endpointComparison (endpointMarks lower upper lowerStructural upperStructural)

def comparisonInverse (X : Model (ends lower upper)) :
    Inverse ((comparison lower upper lowerStructural upperStructural).component X) :=
  endpointComparisonInverse (endpointMarks lower upper lowerStructural upperStructural) X

private abbrev Target := P.adjoinUniverse site.input

private abbrev keepSpan {X Y : Model (ends lower upper)} (f : Arrow X Y)
    (mark : Marked P (ends lower upper) f) : (Target (site := site)).Marked ((totalFunctor (ends lower upper)).map f) :=
  totalMap_marked f mark

include lowerStructural upperStructural in
private theorem keepEnd (side : Bool) {X Y : Model (ends lower upper)} (f : Arrow X Y)
    (mark : Marked P (ends lower upper) f) : (Target (site := site)).Marked ((endpointFunctor (ends lower upper) side).map f) :=
  ⟨mark.1, endpointMarks lower upper lowerStructural upperStructural side f.native.old mark.1⟩

/-- The endpoint comparison is coherent on the actual varying-prefix
    roof nerves. At any sign, the middle span is rendered and then
    postcomposed at the target, whereas the signed display is rendered
    and then pulled back at the source. Their natural homotopy retains
    the original apex and both original triangle equations. -/
def roofHomotopy (side : Bool) (X Y : Model (ends lower upper)) :=
  SignatureMarkedRoofTransformation.homotopy (Marked P (ends lower upper)) (Target (site := site)).Marked
    (Target (site := site)).hypercovers (F := totalFunctor (ends lower upper))
    (G := endpointFunctor (ends lower upper) side) (fun f mark => keepSpan lower upper f mark)
    (fun f mark => keepEnd lower upper lowerStructural upperStructural side f mark) (endpointTransformation side) X Y


end
end NatCubical.Glue.Sections.SignatureNativeStructuralCodeLineComparison
