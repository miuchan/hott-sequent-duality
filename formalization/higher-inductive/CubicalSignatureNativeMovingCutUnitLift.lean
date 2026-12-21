import CubicalSignatureNativeCoherentHammockSections
import SyntacticCwFHammockMovingCutUnitLift

namespace NatCubical.Glue.Sections.SignatureNativeMovingCutUnitLift

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills lineMarks spanMarks)
open SyntacticCwF.Hammock
open DerivedRoofEntrance (entrance)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

/-- The actual reduced moving line chart has both exact unit faces. -/
def line (fills : RelativeEndpointFills ends) (X : Model ends) :
    MovingCutUnitLift.ImageLift (lineMarks ends) X (entrance (lineMarks ends) X) :=
  MovingCutUnitLift.imageLift (lineMarks ends) X _
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked)

/-- The same unit-preserving lift for the original joint span chart. -/
def span (fills : RelativeEndpointFills ends) (X : JointSpan ends) :
    MovingCutUnitLift.ImageLift (spanMarks ends) X (entrance (spanMarks ends) X) :=
  MovingCutUnitLift.imageLift (spanMarks ends) X _
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked)

end
end NatCubical.Glue.Sections.SignatureNativeMovingCutUnitLift
