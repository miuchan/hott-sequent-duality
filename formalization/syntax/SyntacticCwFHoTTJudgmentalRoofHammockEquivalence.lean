import SyntacticCwFHammockRoofComparisonOfInsertions
import SyntacticCwFHoTTJudgmentalUnpaddedLowReadback
import SyntacticCwFHoTTSequentRoofTransport

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

noncomputable section

/-- The original contextual weak-roof map into the full reduced
    Dwyer–Kan hammock is invertible after native Kan completion. -/
def contextualWeakRoofInverse (X Y : TelescopeContext) :
    Inverse (nativeRealization.functor.map (weakToHammock X Y)) :=
  contextualWeakRoofInverseOfPositiveInsertions X Y (fun k suffix =>
    LowCompression.Unpadded.realizedPositiveInsertionOfList k X Y suffix)

/-- The same comparison uses the original acyclic-display roofs,
    retaining their exact denominators on entrance. -/
def contextualAcyclicRoofInverse (X Y : TelescopeContext) :
    Inverse (nativeRealization.functor.map (acyclicToHammock X Y)) :=
  Classical.choice ((realizedRoofComparison_iff nativeRealization X Y).mpr
    ⟨contextualWeakRoofInverse X Y⟩)

end
end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

namespace SyntacticCwF.HoTTSequent.JudgmentalHammock

open HoTTComprehension (TelescopeContext)
open JudgmentalContexts (TuplePresentation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

noncomputable section

/-- The contextual roof equivalence presents the full hammock space in
    either actual written syntax. Its comparison is compatible with
    compilation by `roofInPresentation_compile`. -/
def writtenRoofInverse (S : TuplePresentation) (X Y : TelescopeContext) :
    Inverse (nativeRealization.functor.map (roofInPresentation S X Y)) :=
  roofInPresentationInverse nativeRealization S X Y
    (HoTTComprehension.Judgmental.HammockRoofWords.contextualWeakRoofInverse X Y)

end
end SyntacticCwF.HoTTSequent.JudgmentalHammock
