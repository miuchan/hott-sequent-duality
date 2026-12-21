import CubicalSignatureNativeSignedSpanGlueRoundTrip
import CubicalSignatureNativeMappingPathFibreExtension
import CubicalSignatureNativeLineVariableClockLocalization
import CubicalSignatureNativeVariableClockHomotopy
import CubicalSignatureNativeFixedCodeLineHypercovers
import CubicalSignatureNativeSignedMappingPathFactor
import CubicalUnglueEquivalence
import CubicalGlueExtensionPullback

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueRoundTripLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeUniverseRoofs (Model Arrow Marked hypercovers)
open SignatureNativeFixedCodeLineTransport (Line category transportSpan)
open SignatureNativeFixedCodeLineHypercovers (marks)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativeSignedSpanGlueFibreExtension (extension)
open SignatureNativeSignedSpanGlueLine (newLineToRaw newLineToRaw_over)
open SignatureNativeSignedSpanGlueData (faceTest sign_presented)
open SignatureNativeSignedSpanGlueRoundTrip (raw recovered comparison)
open SignatureNativeLineVariableClockEvaluation (ambient evaluate)
open SignatureNativeLineVariableClockLocalization (evaluateInverse maps)
open SignatureNativeVariableClockTransport (Localized)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open SignatureNativeUniverseMappingPaths (last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (includeMaps)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X : Line ends)

private abbrev span := transportSpan ends X
private abbrev extensionOf := extension (span X) (sections (span X)) (section_leg (span X))
private abbrev chart := newLineToRaw (span X) (sections (span X)) (extensionOf X)

def unglue : Arrow (recovered X).whole (ambient X) :=
  ⟨(chart X).forward.thenMap (raw X).unglue, fun point =>
    ((chart X).forward.apply point).2.base_at.trans
      (congrArg (fun map => map.apply point) (newLineToRaw_over (span X) (sections (span X)) (extensionOf X)))⟩

private def fibreChart : Data.GlueComparison (Data.fullFibreData (unglue X)) (Data.unglueData.{u+1,0} (raw X))
    (Map.identityMap (Cylinder A)) where
  face _ := Iff.rfl
  base := FamilyMap.identityFamily (ambient X).family.projection
  part := ⟨(chart X).forward, fun point =>
    congrArg (fun map => map.apply point) (newLineToRaw_over (span X) (sections (span X)) (extensionOf X))⟩
  forward _ := rfl

private def partLift : (fibreChart X).part.Lift where
  lift _ point _ := (chart X).backward.apply point
  lift_parameter _ point over := by
    have reads := (fibreChart X).part.over ((chart X).backward.apply point)
    exact reads.symm.trans
      ((congrArg (raw X).contextMap.apply ((chart X).forward_backward point)).trans over)
  lift_value _ point _ := (chart X).forward_backward point
  ext _ agrees := ((chart X).backward_forward _).symm.trans
    ((congrArg (chart X).backward.apply agrees).trans ((chart X).backward_forward _))

/-- The original CCHM extension of the unglue fibres transports through
    the exact small whole-line chart. -/
def unglueExtension : Data.FibreExtension (data := Data.fullFibreData (unglue X)) (cof := Cofibrations.original) :=
  (fibreChart X).liftExtension (FamilyMap.identityLift _) (partLift X)
    (Data.unglueFibreExtension.{u+1,0} (raw X) (faceTest A) (ambient X).kan
      (fun parameter => (sign_presented A parameter).elim (fun formula same => ⟨formula, same.symm⟩)) (extensionOf X))

def unglueInverse : Inverse (E := Localized A) ((maps A).map (unglue X)) :=
  SignatureNativeMappingPathFibreExtension.inverse (unglue X) (unglueExtension X)

theorem comparison_factors : (unglue X).thenFamily (evaluate X) = (comparison X).whole := rfl

/-- The exact signed comparison has a cubical quasi-inverse over the
    cylinder, obtained from the two actual factors of its whole map. -/
def comparisonQuasiInverse : QuasiInverse (comparison X).whole :=
  comparison_factors X ▸ (QuasiInverse.ofLastUniform
    (SignatureNativeMappingPathFibreExtension.lastUniform (unglue X) (unglueExtension X))).thenMap
    (SignatureNativeVariableClockHomotopy.evaluateQuasiInverse X)

/-- The last leg of the small native mapping path of the comparison has
    original uniform lifts, even for a variable clock in the base. -/
def comparisonLastUniform : UniformFillers (over := (last (comparison X).whole).value) Cofibrations.original :=
  (comparisonQuasiInverse X).lastUniform

/-- Both factors invert at the original family marks. This is a
    statement at the actual native whole-family localization. -/
def comparisonInverse : Inverse (E := Localized A) ((maps A).map (comparison X).whole) :=
  ((maps A).map_comp (unglue X) (evaluate X)).symm.trans
    (congrArg (maps A).map (comparison_factors X)) ▸ composeInverse (unglueInverse X) (evaluateInverse X)

def comparisonRoofInverse (source : Model (Cylinder A)) :=
  SignatureRoofPostLocalization.ofInverse (C := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked source
    (hypercovers (Cylinder A)) (comparison X).whole (comparisonInverse X)

/-- The exact round trip is invertible with both original signed endpoints
    fixed, by a factorization through two originally marked signed maps. -/
def signedComparisonInverse : Inverse ((includeMaps (D := category ends) marks).map (comparison X)) :=
  SignatureNativeSignedMappingPathFactor.inverse (comparison X) (comparisonLastUniform X)

/-- Postcomposition by the comparison has an inverse on the actual
    fixed-signed roof nerves, with simplicial zigzags in every degree. -/
def signedComparisonRoofInverse (source : Line ends) :=
  SignatureRoofPostLocalization.ofInverse (C := category ends) marks source
    (SignatureNativeFixedCodeLineHypercovers.hypercovers ends) (comparison X) (signedComparisonInverse X)

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueRoundTripLocalization
