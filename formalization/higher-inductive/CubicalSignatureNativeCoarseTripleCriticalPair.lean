import CubicalSignatureNativeCoarseSpanBackwardFusion
import SyntacticCwFHammockCoarseTripleCriticalPair

namespace NatCubical.Glue.Sections.SignatureNativeCoarseTripleCriticalPair

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeCoarseSpanBackwardFusion (replacement strongPullbacks)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends) (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i))

abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends
abbrev strong := SignatureNativeJointSpanMatching.marks ends
abbrev ambient := SaturatedRoofs.marking (SignatureNativeMarkedTransportRowLifts.spanMarks ends)
private abbrev C := SignatureNativeVaryingReedySpans.category ends

private theorem keep {X Y : JointSpan ends} (f : (C ends).Hom X Y) (marked : (strong ends).weak f) :
    (ambient ends).weak f := SaturatedRoofs.includesOriginal (SignatureNativeMarkedTransportRowLifts.spanMarks ends) f marked.1
private theorem cancelRight {X Y Z : JointSpan ends} (f : (C ends).Hom X Y) (g : (C ends).Hom Y Z)
    (marked : (ambient ends).weak g) (both : (ambient ends).weak ((C ends).thenDo f g)) : (ambient ends).weak f :=
  SaturatedRoofs.cancel_right (SignatureNativeMarkedTransportRowLifts.spanMarks ends) marked both
private theorem cancelLeft {X Y Z : JointSpan ends} (f : (C ends).Hom X Y) (g : (C ends).Hom Y Z)
    (marked : (ambient ends).weak f) (both : (ambient ends).weak ((C ends).thenDo f g)) : (ambient ends).weak g :=
  SaturatedRoofs.cancel_left (SignatureNativeMarkedTransportRowLifts.spanMarks ends) marked both

variable {J : SortCategory.{u+1,u+1}} (K : Marking J) {A B D E : Functor J (C ends)}
  (a : CoarseTripleCriticalPair.MarkedArrow (coarse ends) B A)
  (b : CoarseTripleCriticalPair.MarkedArrow (coarse ends) D B)
  (c : CoarseTripleCriticalPair.MarkedArrow (coarse ends) E D)
  (markA : ∀ {i j} (f : J.Hom i j), K.weak f → (ambient ends).weak (A.map f))
  (markE : ∀ {i j} (f : J.Hom i j), K.weak f → (ambient ends).weak (E.map f))
  (X Y : JointSpan ends)

/-- The actual native overlap pentagon for three arbitrary moving
    coarse arrows. It retains the original strong horizontal marks
    and allows the original saturated exterior vertical changes. -/
def framed : Simplicial.Map (simplicialProduct
    (CompressionCriticalPair.frames (strong ends) (ambient ends) K markA markE X Y)
    (Simplicial.nerve TripleCompressionPolygon.stages.{u+1})) (CompressionCriticalPair.into (strong ends) (ambient ends) X Y) :=
  CoarseTripleCriticalPair.framed (coarse ends) (strong ends) (ambient ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) K (keep ends) (cancelRight ends) (cancelLeft ends) a b c markA markE X Y

end
end NatCubical.Glue.Sections.SignatureNativeCoarseTripleCriticalPair
