import CubicalSignatureSimplicialFunctorialDerivedPullback

namespace NatCubical.Glue.Sections.SignatureSimplicialResolvedNamedFibre

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialNamedHomotopyFibre (fibre boundary completed projection pathFactor factorInverse targetInverse)
open SignatureSimplicialFunctorialDerivedPullback (Cospan resolved completedLeg factored factorUnit atBase)
open SignatureSimplicialFunctorialHornCompletion (Move completeStrict_reads map_left map_right)
open SignatureSimplicialHornCompletion (stages right_kan left_lifts)
open SignatureSimplicialKanFibreInvariant (mapFibre realizedMapFibre)
open SignatureSimplicialDependentSections (pullMap)
open SignatureSimplicialRightProperInversion (realizedPullInverted)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

variable {A B : Simplicial.{u}} (f : Simplicial.Map A B) (p : Simplicial.Map Simplicial.Point B)

/-- A point calculates the same homotopy fibre as a cospan with
    that point as the entire parameter. -/
def diagram : Cospan := ⟨A, B, Simplicial.Point, f, p⟩

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

private def square : Move (X := stages (completed f) 0) (Y := stages (completedLeg (diagram f p)) 0)
    (Simplicial.Map.identity _) := ⟨unit A, completeStrict_reads f⟩

private abbrev factorMap := SignatureSimplicialFunctorialHornCompletion.map (square f p)

private def factorMapInverse : Inverse (R.map (factorMap f p)) := by
  let entering := factorUnit (diagram f p)
  let both := R.map (unit A)
  have lower : Inverse (R.map entering) := SignatureSimplicialCompletionInversion.inverseFromLifts
    entering basicProducts (fun test witness => left_lifts (completedLeg (diagram f p)) test (Classical.choice witness))
  have commutes : K.thenDo both (R.map entering) = K.thenDo (R.map (pathFactor f)) (R.map (factorMap f p)) :=
    (R.map_comp _ _).symm.trans ((congrArg R.map (map_left (square f p)).symm).trans (R.map_comp _ _))
  exact GuardedCarrierReflection.InvertibleSquare.bottom commutes (factorInverse f) lower targetInverse

private abbrev fibreMap := mapFibre (boundary p) (factorMap f p) (map_right (square f p))

private abbrev finish := pullMap (factored (diagram f p)) (unit Simplicial.Point) (completeStrict_reads p)

/-- The actual named fibre maps to the functorial cospan resolution.
    The original named point and relative horn generators are retained. -/
def compare : Simplicial.Map (fibre f p) (resolved (diagram f p)) :=
  (fibreMap f p).thenMap (finish f p)

/-- The two precise constructions of a chosen homotopy fibre agree.
    First replace the source over the same completed base. Then pull
    the completion of the parameter point back along the Kan leg. -/
def realizedInverse : Inverse (R.map (compare f p)) :=
  nativeRealization.composed
    (realizedMapFibre (factorMap f p) (map_right (square f p)) (boundary p)
      (right_kan (completed f)) (right_kan (completedLeg (diagram f p))) (factorMapInverse f p))
    (realizedPullInverted (factored (diagram f p)) (unit Simplicial.Point) (completeStrict_reads p)
      (right_kan (completedLeg (diagram f p))) targetInverse)

end
end NatCubical.Glue.Sections.SignatureSimplicialResolvedNamedFibre
