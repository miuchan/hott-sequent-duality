import CubicalSignatureNativeMarkedSpanGlueRealization
import CubicalSignatureNativeRelativeMappingPathContraction

namespace NatCubical.Glue.Sections.SignatureNativeSpanGlueApexComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (EndpointSpan transportSpan)
open SignatureNativeMarkedSpanGlueRealization (realize compareApex compareApex_leg)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open SignatureNativeUniverseMappingPaths (last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends)

/-- The apex comparison is a cubical homotopy equivalence over the
    earlier base. Its triangle at the lower endpoint consists of the
    two original uniformly marked legs. -/
def apexQuasiInverse : QuasiInverse (compareApex span) :=
  QuasiInverse.ofUniformTriangle
    ((compareApex_leg span false).symm ▸ Classical.choice (span.cover false))
    (Classical.choice ((transportSpan ends (realize span)).cover false))

/-- The actual ambient mapping path of the apex comparison has
    original uniform fillers on its upper projection. -/
def apexLastUniform : UniformFillers (over := (last (compareApex span)).value) Cofibrations.original :=
  (apexQuasiInverse span).lastUniform

end
end NatCubical.Glue.Sections.SignatureNativeSpanGlueApexComparison
