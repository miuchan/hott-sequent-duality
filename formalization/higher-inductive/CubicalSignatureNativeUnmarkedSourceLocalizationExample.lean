import CubicalSignatureRoofSourceLocalization
import CubicalSignatureNativeRoofRefinementUnmarked

namespace NatCubical.Glue.Sections.SignatureNativeUnmarkedSourceLocalizationExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeRoofRefinementUnmarked (labelsRoof refinement narrowMarks refinement_not_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection.Localization (includeMaps)
open SignatureRoofSourceLocalization (inverseOfSection)

noncomputable section

variable {B : Context.{0}} (P : Prefix B) (old : P.models.Obj)

/-- The actual native section selecting the false label has its
    original marked roof left leg as localization inverse. -/
def refinementInverse : Inverse ((includeMaps (narrowMarks P).weak).map (refinement P old).value) :=
  inverseOfSection (narrowMarks P).weak (refinement P old).value (labelsRoof P old).left
    (labelsRoof P old).cover (refinement P old).left

/-- The same native refinement is not a mark on its original varying
    spans, yet it is inverted by their original marked localization. -/
theorem genuinelyUnmarked :
    ¬ (narrowMarks P).weak (refinement P old).value ∧
      Nonempty (Inverse ((includeMaps (narrowMarks P).weak).map (refinement P old).value)) :=
  ⟨refinement_not_marked P old, ⟨refinementInverse P old⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeUnmarkedSourceLocalizationExample
