import CubicalSignatureNativeSpanGlueApexComparison
import CubicalSignatureNativeReedySpanMarkedFactor

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanGlueComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeMarkedSpanGlueRealization (realize comparison)
open SignatureNativeReedyEndpointSpans (marks transport)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeSpanGlueApexComparison (apexLastUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (S : ReedySpan ends)

def realizeLine : Line ends := realize S.span

/-- Both legs remain the prescribed original endpoints in the
    comparison to the transport of the realized signed line. -/
def unit : (category ends).Hom S ((transport ends).obj (realizeLine S)) := comparison S.span

/-- Every jointly fibrant span is equivalent to the transport span of
    a signed line, in the actual localization at original apex marks. -/
def unitInverse : Inverse ((includeMaps (D := category ends) (marks ends)).map (unit S)) :=
  SignatureNativeReedySpanMarkedFactor.inverse (unit S) (apexLastUniform S.span)

/-- The object comparison induces homotopy equivalences of the full
    target roof nerves in every degree. -/
def unitRoofInverse (source : ReedySpan ends) :=
  SignatureNativeReedySpanMarkedFactor.roofInverse (unit S) (apexLastUniform S.span) source

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanGlueComparison
