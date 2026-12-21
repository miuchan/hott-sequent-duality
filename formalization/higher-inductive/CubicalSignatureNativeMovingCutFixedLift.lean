import CubicalSignatureNativeCoherentHammockSections
import SyntacticCwFHammockMovingCutFixedWeightLift

namespace NatCubical.Glue.Sections.SignatureNativeMovingCutFixedLift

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

/-- The original moving line diagram extends the fixed-forward lift
    over the full two-column prefix subweight and every vertex. -/
def line (fills : RelativeEndpointFills ends) (X : Model ends) :=
  MovingCutFixedWeightLift.liftWithZero (lineMarks ends) X (entrance (lineMarks ends) X)
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked)

/-- The corresponding relative lift for the original joint span diagram. -/
def span (fills : RelativeEndpointFills ends) (X : JointSpan ends) :=
  MovingCutFixedWeightLift.liftWithZero (spanMarks ends) X (entrance (spanMarks ends) X)
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked)

end
end NatCubical.Glue.Sections.SignatureNativeMovingCutFixedLift
