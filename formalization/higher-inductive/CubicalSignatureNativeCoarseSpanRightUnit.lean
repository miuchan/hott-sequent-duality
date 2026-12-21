import CubicalSignatureNativeCoarseSpanBackwardFusion
import SyntacticCwFHammockCoarseBackwardPaddedUnit

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanRightUnit

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeCoarseSpanBackwardFusion (replacement strongPullbacks)
open SignatureSimplicialRealization (Simplicial)
open SignatureBisimplicialSkeletalAttachment (representable)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends) (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i))

private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends
private abbrev strong := SignatureNativeJointSpanMatching.marks ends
private abbrev ambient := SaturatedRoofs.marking (SignatureNativeMarkedTransportRowLifts.spanMarks ends)
private abbrev C := SignatureNativeVaryingReedySpans.category ends

private theorem coarseMark {X Y : JointSpan ends} (f : (C ends).Hom X Y) (marked : (strong ends).weak f) :
    (coarse ends).weak f := marked.1.1
private theorem ambientMark {X Y : JointSpan ends} (f : (C ends).Hom X Y) (marked : (strong ends).weak f) :
    (ambient ends).weak f := SaturatedRoofs.includesOriginal (SignatureNativeMarkedTransportRowLifts.spanMarks ends) f marked.1
private theorem cancel {X Y Z : JointSpan ends} (f : (C ends).Hom X Y) (g : (C ends).Hom Y Z)
    (marked : (ambient ends).weak g) (both : (ambient ends).weak ((C ends).thenDo f g)) : (ambient ends).weak f :=
  SaturatedRoofs.cancel_right (SignatureNativeMarkedTransportRowLifts.spanMarks ends) marked both

variable (X Y : JointSpan ends)

/-- The actual native two-cell for the literal right-unit case of
    the chosen coarse-fusion corridor, on all moving frames. -/
def fill : Simplicial.Map (simplicialProduct
    (CoarseBackwardRightUnitTriangle.frames (coarse ends) (strong ends) (ambient ends) X Y) (SignatureBisimplicialSkeletalAttachment.representable.{u+1} 2))
    (CoarseBackwardRightUnitTriangle.targetSpace (strong ends) (ambient ends) X Y) :=
  CoarseBackwardRightUnitTriangle.fill (coarse ends) (strong ends) (ambient ends)
    (replacement ends fills) (strongPullbacks ends fills arity endpoints) (coarseMark ends) (ambientMark ends) (cancel ends) X Y


/-- The pre-normalization native two-cell joining the local literal
    identity graph to the two-step chosen pullback path in the actual
    strong-horizontal, saturated-vertical hammock. -/
def paddedFill : Simplicial.Map (simplicialProduct
    (CoarseBackwardRightUnitTriangle.frames (coarse ends) (strong ends) (ambient ends) X Y)
    (SignatureBisimplicialSkeletalAttachment.representable.{u+1} 2))
    (CoarseBackwardRightUnitTriangle.targetSpace (strong ends) (ambient ends) X Y) :=
  CoarseBackwardPaddedUnit.fill (coarse ends) (strong ends) (ambient ends)
    (replacement ends fills) (strongPullbacks ends fills arity endpoints) (ambientMark ends) (cancel ends) X Y

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanRightUnit
