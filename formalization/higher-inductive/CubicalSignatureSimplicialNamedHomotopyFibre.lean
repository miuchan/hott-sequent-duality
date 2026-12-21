import CubicalSignatureSimplicialFibrantReduction
import CubicalSignatureSimplicialTrivialExtension

namespace NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (constantTime)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (pullback)
open SignatureSimplicialKanHomotopyCategory (complete unit)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialHornCompletion (replaced factorizes left_lifts right_kan)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

variable {X Y S : Simplicial.{u}} (f : Simplicial.Map X Y)
  (point : Simplicial.Map Simplicial.Point Y)

abbrev target := (complete Y).val
abbrev completed := f.thenMap (unit Y)

abbrev pathFactor := SignatureSimplicialHornCompletion.left (completed f)
abbrev projection := SignatureSimplicialHornCompletion.right (completed f)
abbrev boundary := point.thenMap (unit Y)

/-- The fibre of the actual Kan factorization over the chosen point
    of the completed target. The original map into the factor is
    inverted by its literal horn extension construction. -/
abbrev fibre := pullback (projection f) (boundary point)

def factorInverse : Inverse (nativeRealization.functor.map (pathFactor f)) :=
  SignatureSimplicialCompletionInversion.inverseFromLifts (pathFactor f) basicProducts
    (fun test witness => left_lifts (completed f) test (Classical.choice witness))

def targetInverse : Inverse (nativeRealization.functor.map (unit Y)) :=
  SignatureSimplicialCompletionInversion.inverseFromLifts (unit Y) basicProducts
    (fun test witness => left_lifts (Simplicial.point Y) test (Classical.choice witness))

def fibreKan : SignatureSimplicialHorn.Kan (Simplicial.point (fibre f point)) :=
  SignatureSimplicialDependentSections.baseChangeKan (projection f) (boundary point) (right_kan (completed f))

private def empty : Subobject S :=
  ⟨fun _ => False, fun _ _ impossible => impossible⟩

variable (enter : Simplicial.Map S X)
  (motion : Simplicial.Homotopy (enter.thenMap f) ((Simplicial.point S).thenMap point))

private def request : EndpointBoundary (projection f) (empty (S := S)) false where
  base := homotopyMap (postcompose motion (unit Y))
  cap := enter.thenMap (pathFactor f)
  wall := ⟨fun value => value.1.property.elim, fun _ value => value.1.property.elim⟩
  agrees value := value.property.elim
  capProject value :=
    (congrArg (fun map : Simplicial.Map X (target (Y := Y)) => map.apply (enter.apply value)) (factorizes (completed f))).trans
      ((congrArg (unit Y).apply (motion.zero value)).symm)
  wallProject value _ := value.property.elim

/-- The actual lift of the entire given homotopy, starting at the
    original selected anodyne factor, with exact lower and upper reads. -/
def liftMotion := (request f point enter motion).lift (right_kan (completed f))

private abbrev clock := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

private def endpointName (side : Bool) : Simplicial.Map S (SignatureSimplicialMappingObject.product S clock) :=
  ⟨fun point => (point, ⟨constantTime _ side⟩), fun _ _ => rfl⟩

def liftedEndpoint (side : Bool) : Simplicial.Map S (replaced (completed f)) :=
  (endpointName side).thenMap (liftMotion f point enter motion).line

theorem liftedEndpoint_lower :
    liftedEndpoint f point enter motion false = enter.thenMap (pathFactor f) :=
  Simplicial.Map.ext fun value => (liftMotion f point enter motion).readsCap value

theorem liftedEndpoint_upper :
    (liftedEndpoint f point enter motion true).thenMap (projection f) =
      (Simplicial.point S).thenMap (boundary point) := by
  apply Simplicial.Map.ext
  intro n value
  have lifts := congrArg (fun map : Simplicial.Map _ (target (Y := Y)) =>
    map.apply (value, ⟨constantTime n true⟩)) (liftMotion f point enter motion).project
  exact lifts.trans (congrArg (unit Y).apply (motion.one value))

/-- A named homotopy cone gives a strict simplicial map into the
    chosen Kan fibre, by taking the endpoint of its actual lift. -/
def enterFibre : Simplicial.Map S (fibre f point) where
  apply value := ⟨((liftedEndpoint f point enter motion true).apply value, PUnit.unit),
    congrArg (fun map : Simplicial.Map S (target (Y := Y)) => map.apply value)
      (liftedEndpoint_upper f point enter motion)⟩
  natural shape value := Subtype.ext (Prod.ext ((liftedEndpoint f point enter motion true).natural shape value) rfl)

theorem enterFibre_value :
    (enterFibre f point enter motion).thenMap (SignatureSimplicialDependentSections.left (projection f) (boundary point)) =
      liftedEndpoint f point enter motion true := rfl

end
end NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre
