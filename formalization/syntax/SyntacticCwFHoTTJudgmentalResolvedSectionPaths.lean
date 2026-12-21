import SyntacticCwFHoTTJudgmentalSectionDiagonalFibre
import CubicalSignatureSimplicialResolvedNamedFibre
import CubicalSignatureSimplicialIteratedPathComparison

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialProductRealization (diagonal)

noncomputable section

variable {Γ : TelescopeContext} (A : Family Γ) (a b : Member A)

private abbrev KanHom := SignatureSimplicialKanHomotopyCategory.category

/-- The functorial form of the diagonal path space at the original
    two written sections of the original section hammock. -/
abbrev ResolvedSectionPaths := SignatureSimplicialIteratedPathComparison.pathSpace
  (writtenMemberHammock A a) (writtenMemberHammock A b)

private abbrev intoResolved := SignatureSimplicialResolvedNamedFibre.compare
  (diagonal (sectionHammock (familyRepresentative A))) (sectionPairPoint A a b)

/-- The internal written identity computes this precise resolved
    path space. Its first map is the original identity-section
    roof comparison and its endpoints are the two written sections. -/
def identityToResolvedSectionPaths := KanHom.thenDo
  (KanHom.thenDo (nativeRealization.functor.map (identityResolvedHammockFibre A a b))
    (KanHom.thenDo (compareEndpointFibreInverse A a b).inv
      (nativeRealization.functor.map (compareDiagonalFibre A a b))))
  (nativeRealization.functor.map (intoResolved A a b))

def identityToResolvedSectionPathsInverse : Inverse (E := KanHom) (identityToResolvedSectionPaths A a b) :=
  composeInverse
    (composeInverse (realizedIdentityResolvedHammockFibre A a b) (endpointDiagonalEquivalence A a b))
    (SignatureSimplicialResolvedNamedFibre.realizedInverse
      (diagonal (sectionHammock (familyRepresentative A))) (sectionPairPoint A a b))

/-- The same comparison uses the actual last two sections of any
    finite tower of written identity families. -/
def Boundary.resolvedSectionPathInverse {n : Nat} {T : Family Γ} (tower : Boundary Γ (n + 1) T) :
    match tower with
    | .next (A := prior) _ left right => Inverse (E := KanHom) (identityToResolvedSectionPaths prior left right) := by
  cases tower with
  | next _ left right => exact identityToResolvedSectionPathsInverse _ left right

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
