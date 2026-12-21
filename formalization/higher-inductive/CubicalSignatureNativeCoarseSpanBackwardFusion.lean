import CubicalSignatureNativeUnrestrictedSpanArrowReplacement
import CubicalSignatureNativeJointSpanHypercovers
import SyntacticCwFHammockCoarseFusionCompression
import SyntacticCwFHammockSaturatedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanBackwardFusion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeJointSpanHypercovers (hypercovers)
open SignatureNativeUnrestrictedSpanArrowReplacement
  (diagram backNatural toNatural graphNatural graph_back graph_to back_jointMarked to_jointMarked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SyntacticCwF.Hammock.MovingRoofs (Replacement)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)

private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends
private abbrev strong := SignatureNativeJointSpanMatching.marks ends

def replacement : Replacement (strong ends) (coarse ends) where
  selected := diagram ends fills
  cover := toNatural ends fills
  exit := backNatural ends fills
  graph := graphNatural ends fills
  coverMarked := to_jointMarked ends fills
  exitMarked := back_jointMarked ends fills
  graph_cover := graph_to ends fills
  graph_exit := graph_back ends fills

variable (arity : P.Supported S) (endpoints : ∀ i, EndpointSupport P (ends i))

abbrev strongPullbacks := hypercovers arity endpoints fills

/-- The full moving coarse pair and all of its strict side squares
    compare to the fused choice through the four actual strong
    roof transformations. The middle strong pullback uses the
    original paired endpoint profile. -/
theorem strongFusion :
    GuardedHomotopyZigzags.SimplicialZigzag
      (CoarseBackwardFusion.direct (coarse ends) (strong ends) (replacement ends fills))
      (CoarseBackwardFusion.composite (coarse ends) (strong ends)
        (replacement ends fills) (strongPullbacks ends fills arity endpoints)) :=
  CoarseBackwardFusion.normalizedFusion (coarse ends) (strong ends) (fun _ h => h.1.1)
    (replacement ends fills) (strongPullbacks ends fills arity endpoints)

section Hammock

open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureSimplicialHomotopyCategory (Zigzag)

private abbrev ambient := SaturatedRoofs.marking (SignatureNativeMarkedTransportRowLifts.spanMarks ends)

private theorem strongToAmbient {X Y : JointSpan ends}
    (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y) (mark : (strong ends).weak f) :
    (ambient ends).weak f :=
  SaturatedRoofs.includesOriginal (SignatureNativeMarkedTransportRowLifts.spanMarks ends) f mark.1

private theorem ambientCancellations {X Y Z : JointSpan ends}
    (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (g : (SignatureNativeVaryingReedySpans.category ends).Hom Y Z)
    (next : (ambient ends).weak g)
    (both : (ambient ends).weak ((SignatureNativeVaryingReedySpans.category ends).thenDo f g)) :
    (ambient ends).weak f :=
  SaturatedRoofs.cancel_right (SignatureNativeMarkedTransportRowLifts.spanMarks ends) next both

private theorem ambientCancelLeft {X Y Z : JointSpan ends}
    (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
    (g : (SignatureNativeVaryingReedySpans.category ends).Hom Y Z)
    (first : (ambient ends).weak f)
    (both : (ambient ends).weak ((SignatureNativeVaryingReedySpans.category ends).thenDo f g)) :
    (ambient ends).weak g :=
  SaturatedRoofs.cancel_left (SignatureNativeMarkedTransportRowLifts.spanMarks ends) first both

variable (A B : JointSpan ends)

private abbrev rendered :=
  CoarseFusionComparison.rendered (coarse ends) (strong ends) (ambient ends)
    (strongToAmbient ends) (ambientCancellations ends) A B

/-- Coarse backward fusion has an actual all-degree comparison in the
    strongly marked horizontal subcomplex with saturated vertical
    arrows, inside any original moving exterior contexts. -/
theorem hammockFusion :
    Zigzag ((rendered ends A B) (CoarseFusionComparison.directFamily (coarse ends) (strong ends) (replacement ends fills)))
      ((rendered ends A B) (CoarseFusionComparison.compositeFamily (coarse ends) (strong ends)
        (replacement ends fills) (strongPullbacks ends fills arity endpoints))) :=
  CoarseFusionComparison.fusionComparison (coarse ends) (strong ends) (ambient ends)
    (fun _ h => h.1.1) (strongToAmbient ends) (ambientCancellations ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) A B


include arity endpoints in
/-- The chosen reversal of the fused coarse arrow and the literal
    concatenation of the two separately chosen reversals agree by
    an actual simplicial zigzag with strong horizontal labels. -/
theorem expandedHammockFusion :
    Zigzag ((rendered ends A B) (CoarseFusionComparison.directFamily (coarse ends) (strong ends) (replacement ends fills)))
      (CoarseFusionColumns.concatenationMap (coarse ends) (strong ends) (ambient ends)
        (strongToAmbient ends) (ambientCancellations ends) (ambientCancelLeft ends) (replacement ends fills) A B) :=
  CoarseFusionCompression.expandedFusion (coarse ends) (strong ends) (ambient ends)
    (strongToAmbient ends) (ambientCancellations ends) (ambientCancelLeft ends) (replacement ends fills)
    (strongPullbacks ends fills arity endpoints) A B (fun _ h => h.1.1)

end Hammock

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanBackwardFusion
