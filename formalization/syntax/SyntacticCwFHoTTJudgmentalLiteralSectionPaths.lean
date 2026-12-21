import CubicalSignatureSimplicialFibreFromBaseVertex
import CubicalSignatureSimplicialLiteralPaths
import SyntacticCwFHoTTJudgmentalSectionDiagonalFibre

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialMappingObject (productMap)
open SignatureSimplicialProductRealization (diagonal productInverse)
open SignatureSimplicialProductRealization renaming pair → simplicialPair
open SignatureSimplicialKanHomotopyCategory (complete unit)
open SignatureSimplicialNamedHomotopyFibre (fibre targetInverse)
open SignatureSimplicialLiteralPaths (constantPath constantPathInverse constantPath_ends endpointKan pathSpace pathSpaceKan)
open SignatureSimplicialLiteralPaths renaming endpointPair → pathEndpoints
open SignatureSimplicialFibreFromBaseVertex (realizedPullAnodyne realizedStrictToHomotopy strictToHomotopy vertexUnit)
open SignatureSimplicialHornCompletion (factorizes left_lifts)

noncomputable section

variable {Γ : TelescopeContext} (A : Family Γ) (a b : Member A)

private abbrev M := sectionHammock (familyRepresentative A)

/-- The original section hammock, with its actual horn completion. -/
abbrev completedSections := (complete (M A)).val

/-- The chosen endpoint names retain the original written sections. -/
def completedSectionPair :=
  simplicialPair ((writtenMemberHammock A a).thenMap (unit (M A))) ((writtenMemberHammock A b).thenMap (unit (M A)))

/-- All simplices of the literal Δ¹ path space in a single completed
    section hammock, with the two original written endpoints. -/
abbrev LiteralSectionPaths := pathSpace (completedSections A) (completedSectionPair A a b)

def literalSectionPathsKan : SignatureSimplicialHorn.Kan (Simplicial.point (LiteralSectionPaths A a b)) :=
  pathSpaceKan (completedSections A) (Classical.choice (complete (M A)).property) (completedSectionPair A a b)

private def bothCompleted := productMap (unit (M A)) (unit (M A))

private def enterPaths := (unit (M A)).thenMap (constantPath (completedSections A))

private theorem constantEndpoints :
    (enterPaths A).thenMap (pathEndpoints (completedSections A)) = (diagonal (M A)).thenMap (bothCompleted A) := by
  change (unit (M A)).thenMap ((constantPath (completedSections A)).thenMap (pathEndpoints (completedSections A))) = _
  rw [constantPath_ends]
  rfl

private def endpointMotion :
    Simplicial.Homotopy ((enterPaths A).thenMap (pathEndpoints (completedSections A)))
      ((diagonal (M A)).thenMap (bothCompleted A)) where
  value x _ := ((enterPaths A).thenMap (pathEndpoints (completedSections A))).apply x
  zero _ := rfl
  one x := congrArg (fun map => map.apply x) (constantEndpoints A)
  natural shape x _ := ((enterPaths A).thenMap (pathEndpoints (completedSections A))).natural shape x

private abbrev commonFibre := fibre (pathEndpoints (completedSections A)) (completedSectionPair A a b)

/-- Compare the original simplex of the diagonal fibre with its
    completed constant path, at the exact two completed endpoint names. -/
def diagonalToCompletedPathFibre : Simplicial.Map (SectionDiagonalFibre A a b) (commonFibre A a b) :=
  SignatureSimplicialFibreComparison.map (diagonal (M A)) (pathEndpoints (completedSections A))
    (enterPaths A) (bothCompleted A) (endpointMotion A) (sectionPairPoint A a b)

def diagonalToCompletedPathFibreInverse :
    Inverse (nativeRealization.functor.map (diagonalToCompletedPathFibre A a b)) :=
  SignatureSimplicialFibreComparison.realizedMapInverse (diagonal (M A)) (pathEndpoints (completedSections A))
    (enterPaths A) (bothCompleted A) (endpointMotion A) (sectionPairPoint A a b)
    (nativeRealization.composed (targetInverse (Y := M A)) (constantPathInverse (completedSections A)))
    (productInverse nativeRealization (unit (M A)) (unit (M A)) targetInverse targetInverse)

/-- Include the literal fixed-endpoint paths in the selected Kan homotopy fibre. -/
def literalToCompletedPathFibre : Simplicial.Map (LiteralSectionPaths A a b) (commonFibre A a b) :=
  strictToHomotopy (pathEndpoints (completedSections A)) (completedSectionPair A a b)

def literalToCompletedPathFibreInverse :
    Inverse (nativeRealization.functor.map (literalToCompletedPathFibre A a b)) := by
  let f := pathEndpoints (completedSections A)
  let points := completedSectionPair A a b
  exact realizedStrictToHomotopy f points (realizedPullAnodyne f (vertexUnit points) (factorizes points)
    (endpointKan (completedSections A) (Classical.choice (complete (M A)).property))
    (fun test kan => left_lifts points test kan))

private abbrev H := SignatureSimplicialKanHomotopyCategory.category

/-- The original endpoint hammock Kan fibre computes the literal
    path space between the two written sections of one mapping space. -/
def endpointToLiteralSectionPaths :=
  H.thenDo
    (H.thenDo (compareEndpointFibreInverse A a b).inv (nativeRealization.functor.map (compareDiagonalFibre A a b)))
    (H.thenDo (nativeRealization.functor.map (diagonalToCompletedPathFibre A a b))
      (literalToCompletedPathFibreInverse A a b).inv)

def endpointToLiteralSectionPathsInverse : Inverse (E := H) (endpointToLiteralSectionPaths A a b) :=
  composeInverse (endpointDiagonalEquivalence A a b)
    (composeInverse (diagonalToCompletedPathFibreInverse A a b)
      ⟨_, (literalToCompletedPathFibreInverse A a b).inv_forward, (literalToCompletedPathFibreInverse A a b).forward_inv⟩)

/-- The actual nerve of original identity-section roofs computes that
    literal path space. The map first uses the original identity-to-hammock
    comparison, and the endpoints remain the two written members. -/
def identityToLiteralSectionPaths :=
  H.thenDo (nativeRealization.functor.map (identityResolvedHammockFibre A a b)) (endpointToLiteralSectionPaths A a b)

def identityToLiteralSectionPathsInverse : Inverse (E := H) (identityToLiteralSectionPaths A a b) :=
  composeInverse (realizedIdentityResolvedHammockFibre A a b) (endpointToLiteralSectionPathsInverse A a b)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
