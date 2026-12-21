import CubicalSignatureMarkedRoofOverComma
import CubicalSignatureNativeTransportComma
import CubicalSignatureNativeSignedLineRefinementInverse
import CubicalSignatureQuillenRealizedEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeFixedTransportRoofEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeReedyEndpointSpans (transport transportRoofs)
open SignatureNativeFixedCodeLineTransportMarks (transportMove_marked)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

/-- The strict comma contraction yields the auxiliary comparison of
    the ordinary nerves of fixed signed lines and Reedy spans. -/
def ordinaryInverse :
    Inverse (nativeRealization.nerveFunctor.map (transport ends)) :=
  SignatureQuillenDoubleNerve.realizedInverse (transport ends) nativeRealization
    (fun X => SignatureNativeTransportComma.contraction X)

set_option maxHeartbeats 1000000 in
/-- The actual fixed-endpoint transport is an equivalence on the
    realized original marked roof nerves for every pair of signed lines.
    No thinness, contractibility or uniform absolute projection is
    required of either prescribed endpoint family. -/
def roofInverse (X Y : Line ends) :
    Inverse (nativeRealization.nerveFunctor.map (transportRoofs ends X Y)) :=
  SignatureMarkedRoofOverComma.realizedRoofInverse
    (C := SignatureNativeFixedCodeLineTransport.category ends)
    (D := SignatureNativeEndpointSpanReedyFunctor.category ends)
    SignatureNativeFixedCodeLineHypercovers.marks X
    (SignatureNativeReedyEndpointSpans.marks ends) (transport ends)
    (fun f marked => transportMove_marked f marked) Y
    (SignatureNativeFixedCodeLineHypercovers.hypercovers ends) (SignatureNativeReedyEndpointSpans.hypercovers ends)
    (fun f => SignatureNativeSignedLineRefinementInverse.inverse f)
    (fun f => SignatureNativeReedySpanMarkedFactor.refinementInverse f)
    (ordinaryInverse ends)

end
end NatCubical.Glue.Sections.SignatureNativeFixedTransportRoofEquivalence
