import CubicalSignatureNativeJointSpanHypercovers
import CubicalSignatureFiniteMarkedCoverCone
import CubicalSignatureNativeVaryingMarkedTransportRows

namespace NatCubical.Glue.Sections.SignatureNativeCoarsePullbackBothLegs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeJointSpanMatching (category JointMarked)
open SignatureNativeVaryingMarkedTransportRows (spanMarks)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i)) (fills : RelativeEndpointFills ends)
  {X Y Z : JointSpan ends} (a : category.Hom X Z) (b : category.Hom Y Z)

/-- The right projection of the actual strong pullback has the old
    coarse mark when the other leg already has that old mark. This
    uses the inherited marked pullbacks on the earlier prefix. -/
theorem right_coarse (leftMark : (spanMarks ends).weak a) (rightMark : JointMarked b) :
    (spanMarks ends).weak (SignatureNativeJointSpanHypercovers.right arity endpoints fills a b rightMark) :=
  SignatureFiniteMarkedCoverCone.right_marked P.Marked P.hypercovers leftMark rightMark.1.1

end
end NatCubical.Glue.Sections.SignatureNativeCoarsePullbackBothLegs
