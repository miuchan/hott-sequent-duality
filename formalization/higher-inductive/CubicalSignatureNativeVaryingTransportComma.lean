import CubicalSignatureNativeVaryingSpanPathTransposition
import CubicalSignatureQuillenRealizedEquivalence
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTransportComma

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanLineSampling (centerChoice)
open SignatureNativeVaryingSignedPathFunctor (paths lower upper)
open SignatureNativeVaryingSpanPathTransposition
  (transpose crossing half crossing_target half_target crossing_center crossing_half half_original)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open SignatureTransportCommaContraction (Comma RouteLift)
open SignatureCocycleNerveInitiality (Contraction)
open GuardedCarrierReflection RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X : JointSpan ends)

private def first : RouteLift (transport ends) X (paths ends) where
  route Y := transpose (crossing Y.route)
  natural move := (crossing_target _ move.val).symm.trans
    (congrArg (fun f => transpose (crossing f)) move.property)

private def next : RouteLift (transport ends) X (paths ends) where
  route Y := transpose (half Y.route)
  natural move := (half_target _ move.val).symm.trans
    (congrArg (fun f => transpose (half f)) move.property)

private abbrev middle := (first X).endpoint (lower ends)

private def original : RouteLift (transport ends) X (Nerve.identity _) :=
  ⟨MarkedComma.Object.route, fun move => move.property⟩

private def fromCrossingToCentre :
    Transformation (first X).functor (centerChoice X).atCenter.functor :=
  (first X).project (centerChoice X).atCenter (upper ends) fun Y => crossing_center Y.route

private def fromCrossingToHalf :
    Transformation (first X).functor (middle X).functor :=
  (first X).project (middle X) (lower ends) fun _ => rfl

private def fromHalfToMiddle :
    Transformation (next X).functor (middle X).functor :=
  (next X).project (middle X) (lower ends) fun Y => (crossing_half Y.route).symm

private def fromHalfToOriginal :
    Transformation (next X).functor (Nerve.identity (Comma (transport ends) X)) :=
  (next X).project (original X) (upper ends) fun Y => half_original Y.route

/-- Every strict comma of the actual varying Reedy transport functor
    contracts in all simplicial degrees. The arrows in the comma may
    change the earlier model by an arbitrary strict native arrow. -/
def contraction : Contraction (Comma (transport ends) X) :=
  ⟨(centerChoice X).center,
    .trans (.reverse (.step (Nerve.transformationHomotopy (fromHalfToOriginal X))))
      (.trans (.step (Nerve.transformationHomotopy (fromHalfToMiddle X)))
        (.trans (.reverse (.step (Nerve.transformationHomotopy (fromCrossingToHalf X))))
          (.trans (.step (Nerve.transformationHomotopy (fromCrossingToCentre X)))
            (.reverse (.step (Nerve.transformationHomotopy (centerChoice X).centerTransformation))))))⟩

/-- The comparison at the ordinary nerves is already inverted by the
    original native realization, using the actual varying comma contractions. -/
def realizedTransport (ends : Bool → Endpoint S) :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (transport ends))) :=
  SignatureQuillenDoubleNerve.realizedInverse (transport ends) nativeRealization (fun X => contraction X)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTransportComma
