import CubicalSignatureNativeStrongSpanHammockSaturation
import SyntacticCwFHammockMarkedFactorActions

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanWholeActions

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeStrongSpanHammockSaturation (original)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection.Localization (MarkedFactor)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory (Zigzag)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

private theorem earlierOfOriginal {X Y : JointSpan ends} (f : (spans ends).Hom X Y)
    (marked : (original ends).weak f) : (coarse ends).weak f :=
  marked.1

variable (fills : RelativeEndpointFills ends)

/-- An earlier-marked varying span arrow has the actual strict
    reversal factor with two originally marked span projections. -/
def originalFactor {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (coarse ends).weak f) :
    MarkedFactor (original ends).weak f :=
  let parts := SignatureNativeStrongSpanHammockSaturation.factor ends fills f marked
  ⟨parts.apex, parts.graph, parts.left, parts.right, parts.graph_left, parts.graph_right,
    parts.left_marked.1, parts.right_marked.1⟩

include fills in
private theorem known {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (coarse ends).weak f) :
    Nonempty (Inverse ((Components.inclusion (original ends)).map f)) :=
  ⟨Components.inverseFromWords (original ends) f (originalFactor ends fills f marked).inverse⟩

include fills in
/-- Original and earlier markings on the varying joint span category
    have literally the same saturated predicate. -/
theorem saturations :
    SaturatedRoofs.marking (original ends) = SaturatedRoofs.marking (coarse ends) :=
  MarkingComparison.saturation_eq (original ends) (coarse ends) (earlierOfOriginal ends) (known ends fills)

def saturatedHammockInverse (X Y : JointSpan ends) :=
  MarkingComparison.saturatedInverse (original ends) (coarse ends) (earlierOfOriginal ends) (known ends fills) X Y

variable {X Y : JointSpan ends} (f : (spans ends).Hom X Y) (marked : (coarse ends).weak f)

/-- An actual backward-forward original hammock inverts the earlier
    marked forward arrow under left and right action. -/
abbrev reversePoint := MarkedFactorActions.reversePoint (original ends) f (originalFactor ends fills f marked)

theorem postZigzags (Z : JointSpan ends) :
    Zigzag ((postPoint (original ends) Z (forward (original ends) f)).thenMap
      (postPoint (original ends) Z (reversePoint ends fills f marked)))
      (Simplicial.Map.identity (mappingSpace (original ends) Z X)) ∧
    Zigzag ((postPoint (original ends) Z (reversePoint ends fills f marked)).thenMap
      (postPoint (original ends) Z (forward (original ends) f)))
      (Simplicial.Map.identity (mappingSpace (original ends) Z Y)) :=
  MarkedFactorActions.postZigzags (original ends) f (originalFactor ends fills f marked) Z

theorem preZigzags (Z : JointSpan ends) :
    Zigzag ((prePoint (original ends) Z (reversePoint ends fills f marked)).thenMap
      (prePoint (original ends) Z (forward (original ends) f)))
      (Simplicial.Map.identity (mappingSpace (original ends) X Z)) ∧
    Zigzag ((prePoint (original ends) Z (forward (original ends) f)).thenMap
      (prePoint (original ends) Z (reversePoint ends fills f marked)))
      (Simplicial.Map.identity (mappingSpace (original ends) Y Z)) :=
  MarkedFactorActions.preZigzags (original ends) f (originalFactor ends fills f marked) Z

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanWholeActions
