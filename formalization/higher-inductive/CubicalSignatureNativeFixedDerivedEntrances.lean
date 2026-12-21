import CubicalSignatureNativeConnectedEndpointUniform
import SyntacticCwFHammockDerivedSaturationInversion

namespace NatCubical.Glue.Sections.SignatureNativeFixedDerivedEntrances

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line transportSpan)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open SignatureSimplicialFunctorialHornCompletion (completeStrict)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open DerivedRoofEntrance (Entrance)
open SaturatedDerivedAgreement (saturationMap comparisonInverse originalEntranceInverse)

universe u
noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category
private abbrev spans := SignatureNativeFixedSpanHammockEntrance.originalMarks ends
private abbrev lines := SignatureNativeFixedLineHammockEntrance.originalMarks ends

/-- Every coherent original entrance for a fixed joint Reedy span
    is inverted after the actual completed saturation map. -/
def spanCompositeInverse (X Y : ReedySpan ends) (d : Entrance (spans ends) X) :
    Inverse (K.thenDo (R.map ((d.maps (spans ends) X).component Y))
      (R.map (completeStrict (saturationMap (spans ends) X Y)))) :=
  comparisonInverse (spans ends) X Y d (SignatureNativeFixedSpanHammockEntrance.entranceInverse ends X Y)

/-- If both endpoints are uniform, any coherent original entrance
    for fixed signed lines lands by an equivalence in the actual
    completed original hammock. -/
def uniformLineEntranceInverse
    (fills : ∀ side, UniformFillers (over := (ends side).family.projection) Cofibrations.original)
    (X Y : Line ends) (d : Entrance (lines ends) X) :
    Inverse (R.map ((d.maps (lines ends) X).component Y)) :=
  originalEntranceInverse (lines ends) X Y d
    (SignatureNativeFixedUniformLineTerminal.entranceInverse ends fills X Y)
    (SignatureNativeFixedUniformLineTerminal.saturationInclusionInverse ends fills X Y)

/-- A marked transport span supplies the other endpoint uniformity
    from either signed endpoint, so one uniform endpoint suffices for
    the equivalence into the original completed line hammock. -/
def lineEntranceInverseOfOneUniformSide (side : Bool)
    (uniform : UniformFillers (over := (ends side).family.projection) Cofibrations.original)
    (X Y : Line ends) (d : Entrance (lines ends) X) :
    Inverse (R.map ((d.maps (lines ends) X).component Y)) :=
  uniformLineEntranceInverse ends
    (SignatureNativeConnectedEndpointUniform.fills (transportSpan ends X) side uniform) X Y d

end
end NatCubical.Glue.Sections.SignatureNativeFixedDerivedEntrances
