import CubicalSignatureNativeCoherentHammockSections
import SyntacticCwFHammockCoherentPrefixExtension

namespace NatCubical.Glue.Sections.SignatureNativeOriginalHammockEquivalence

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
open DerivedRoofEntrance (entrance)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)

def lineExtension (X : Model ends) :
    CoherentSection.GraphExtension (lineMarks ends) X (entrance (lineMarks ends) X) :=
  CoherentPrefixExtension.graphExtension (lineMarks ends) X _
    (fun f marked => SignatureNativeLineRoofLocality.originalInverse ends fills X f marked)

def spanExtension (X : JointSpan ends) :
    CoherentSection.GraphExtension (spanMarks ends) X (entrance (spanMarks ends) X) :=
  CoherentPrefixExtension.graphExtension (spanMarks ends) X _
    (fun f marked => SignatureNativeSpanRoofLocality.originalInverse fills X f marked)

/-- An inverse after Kan completion on the actual original reduced
    mapping spaces, allowing all lengths, degrees and moving endpoints. -/
def nativeHammockInverse (X Y : Model ends) :
    Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map ends X Y)) :=
  SignatureNativeCoherentHammockSections.realizedInverseOfGraphExtensions ends fills X Y
    (lineExtension ends fills X) (spanExtension ends fills ((transport ends).obj X))

include fills in
/-- Dwyer--Kan comparison for the original native relative marks. -/
theorem nativeComparison :
    (∀ X Y : Model ends, Nonempty
      (Inverse (nativeRealization.functor.map (SignatureNativeHammockComponentComparison.map ends X Y)))) ∧
    (∀ X : JointSpan ends, ∃ Y : Model ends,
      ∃ f : (Components.category (spanMarks ends)).Hom X ((SignatureNativeHammockComponentComparison.componentMap ends).obj Y),
        Nonempty (Inverse f)) :=
  ⟨fun X Y => ⟨nativeHammockInverse ends fills X Y⟩, SignatureNativeHammockComponentComparison.essentiallySurjective ends⟩

end
end NatCubical.Glue.Sections.SignatureNativeOriginalHammockEquivalence
