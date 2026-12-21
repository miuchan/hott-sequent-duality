import CubicalSignatureNativeDerivedHammockComparison
import CubicalSignatureNativeLineRoofLocality
import CubicalSignatureNativeSpanRoofLocality
import SyntacticCwFHammockCoherentSection
import SyntacticCwFHammockCoherentCells
import SyntacticCwFHammockShortZeroLift
import SyntacticCwFHammockMovingCutBoundary

namespace NatCubical.Glue.Sections.SignatureNativeCoherentHammockSections

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks spanMarks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open DerivedRoofEntrance (Entrance entrance)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev eval := nativeRealization.functor

/-- The strict extension over all represented vertices and their
    degeneracies is already available on every varying line source. -/
def lineZeroExtension (fills : RelativeEndpointFills ends) (X : Model ends) :
    CoherentSection.ZeroExtension (lineMarks ends) X (entrance (lineMarks ends) X) :=
  CoherentSection.zeroExtension (lineMarks ends) X _
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked)

/-- The same exact zero-skeleton extension for every varying joint
    span source with its original marks. -/
def spanZeroExtension (fills : RelativeEndpointFills ends) (X : JointSpan ends) :
    CoherentSection.ZeroExtension (spanMarks ends) X (entrance (spanMarks ends) X) :=
  CoherentSection.zeroExtension (spanMarks ends) X _
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked)

/-- The actual moving-cut ladders from a varying line source lift into
    its original entrance test, with the literal identity-tail read. -/
def lineMovingCutLift (fills : RelativeEndpointFills ends) (X : Model ends) :
    MovingCutLift.Lift (lineMarks ends) X (entrance (lineMarks ends) X) :=
  MovingCutLift.lift (lineMarks ends) X _
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked)

/-- The same all-degree relative lift from a varying joint span source
    with the original span marks and arbitrary marked moving columns. -/
def spanMovingCutLift (fills : RelativeEndpointFills ends) (X : JointSpan ends) :
    MovingCutLift.Lift (spanMarks ends) X (entrance (spanMarks ends) X) :=
  MovingCutLift.lift (spanMarks ends) X _
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked)

/-- A single coherent right section for a varying line source gives
    the inverse of its canonical original entrance at every target. -/
def lineEntranceInverse (fills : RelativeEndpointFills ends) (X : Model ends)
    (d : Entrance (lineMarks ends) X) (s : CoherentSection.Section (lineMarks ends) X d) (Y : Model ends) :
    Inverse (eval.map ((d.maps (lineMarks ends) X).component Y)) :=
  CoherentSection.inverseOfSection (lineMarks ends) X d
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked) s Y

/-- A single coherent right section for a varying span source gives
    the inverse of its canonical original entrance at every target. -/
def spanEntranceInverse (fills : RelativeEndpointFills ends) (X : JointSpan ends)
    (d : Entrance (spanMarks ends) X) (s : CoherentSection.Section (spanMarks ends) X d) (Y : JointSpan ends) :
    Inverse (eval.map ((d.maps (spanMarks ends) X).component Y)) :=
  CoherentSection.inverseOfSection (spanMarks ends) X d
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked) s Y

/-- For the full original line-to-span hammock comparison, it suffices
    to construct one coherent right section at each of the two actual
    source diagrams. Neither section depends on the target object. -/
def realizedInverse (fills : RelativeEndpointFills ends) (X Y : Model ends)
    (line : CoherentSection.Section (lineMarks ends) X (entrance (lineMarks ends) X))
    (span : CoherentSection.Section (spanMarks ends) ((transport ends).obj X)
      (entrance (spanMarks ends) ((transport ends).obj X))) :
    Inverse (eval.map (SignatureNativeHammockComponentComparison.map ends X Y)) :=
  SignatureNativeDerivedHammockComparison.realizedInverseOfEntrances ends X Y fills _ _
    (lineEntranceInverse ends fills X _ line Y)
    (spanEntranceInverse ends fills ((transport ends).obj X) _ span ((transport ends).obj Y))

/-- Discharge the original varying comparison from the two strict
    graph extension problems. Their top rows are supplied by
    `CoherentSection.graphLift` for the original graphs. -/
def realizedInverseOfGraphExtensions (fills : RelativeEndpointFills ends) (X Y : Model ends)
    (line : CoherentSection.GraphExtension (lineMarks ends) X (entrance (lineMarks ends) X))
    (span : CoherentSection.GraphExtension (spanMarks ends) ((transport ends).obj X)
      (entrance (spanMarks ends) ((transport ends).obj X))) :
    Inverse (eval.map (SignatureNativeHammockComponentComparison.map ends X Y)) :=
  realizedInverse ends fills X Y (CoherentSection.GraphExtension.toSection _ _ _ line)
    (CoherentSection.GraphExtension.toSection _ _ _ span)

/-- The original comparison reduces to the transported boundaries
    of the actual positive-dimensional generators of its two source
    hammocks. Both zero lifts are already fixed. -/
def realizedInverseOfFibreTests (fills : RelativeEndpointFills ends) (X Y : Model ends)
    (line : CoherentCells.PositiveFibreTests (lineMarks ends) X (entrance (lineMarks ends) X))
    (span : CoherentCells.PositiveFibreTests (spanMarks ends) ((transport ends).obj X)
      (entrance (spanMarks ends) ((transport ends).obj X))) :
    Inverse (eval.map (SignatureNativeHammockComponentComparison.map ends X Y)) :=
  realizedInverseOfGraphExtensions ends fills X Y
    (CoherentCells.extensionOfFibreTests _ _ _ (lineZeroExtension ends fills X) line).val
    (CoherentCells.extensionOfFibreTests _ _ _ (spanZeroExtension ends fills ((transport ends).obj X)) span).val

/-- It is enough to fill the transported boundaries outside the
    marked short-roof chart in the two original source diagrams. Both
    charts and all zero-dimensional generators are already lifted. -/
def realizedInverseOfRemainingTests (fills : RelativeEndpointFills ends) (X Y : Model ends)
    (line : ShortZeroLift.RemainingFibreTests (lineMarks ends) X (entrance (lineMarks ends) X))
    (span : ShortZeroLift.RemainingFibreTests (spanMarks ends) ((transport ends).obj X)
      (entrance (spanMarks ends) ((transport ends).obj X))) :
    Inverse (eval.map (SignatureNativeHammockComponentComparison.map ends X Y)) :=
  realizedInverseOfGraphExtensions ends fills X Y
    (ShortZeroLift.extensionOfRemainingTests _ _ _
      (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked) line)
    (ShortZeroLift.extensionOfRemainingTests _ _ _
      (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills ((transport ends).obj X) f marked) span)

end
end NatCubical.Glue.Sections.SignatureNativeCoherentHammockSections
