import CubicalSignatureNativePrefixGeneratedUniformity
import CubicalSignatureNativeCompatibilityWeakEquivalenceObstruction

namespace NatCubical.Glue.Sections.SignatureNativePrefixCompatibilityUniformityObstruction

open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration endpoint collapse collapse_marked change_not_uniform generated)
open SignatureNativePrefixCompatibleUniformity (compatibleUniform compatibleUniformLeft)
open SignatureNativePrefixRelativeInputUniformity (matchingMap)
open SignatureNativePrefixGeneratedUniformity (Native Requirements)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

/-- The failed local square is a relative matching square of the actual
    endpoint, even though the prefix collapse is marked. -/
theorem right_matching_fails :
    ¬ Nonempty (UniformFillers (over := matchingMap (endpoint true) collapse) Cofibrations.original) := by
  rintro ⟨chosen⟩
  let base := Native.ofMarked collapse (declaration.next.coreMarked collapse_marked)
  exact change_not_uniform ⟨compatibleUniform (endpoint false) (endpoint true) collapse base.index chosen⟩

theorem left_matching_fails :
    ¬ Nonempty (UniformFillers (over := matchingMap (endpoint false) collapse) Cofibrations.original) := by
  rintro ⟨chosen⟩
  let base := Native.ofMarked collapse (declaration.next.coreMarked collapse_marked)
  exact change_not_uniform ⟨compatibleUniformLeft (endpoint false) (endpoint true) collapse chosen base.index⟩

/-- Neither orientation supplies the compatibility test for the actual
    empty-to-inhabited example. -/
theorem no_requirements : ¬ Nonempty (Requirements collapse generated) := by
  rintro ⟨chosen⟩
  rcases chosen with ⟨_, right⟩ | ⟨left, _⟩
  · exact right_matching_fails ⟨right⟩
  · exact left_matching_fails ⟨left⟩

end NatCubical.Glue.Sections.SignatureNativePrefixCompatibilityUniformityObstruction
