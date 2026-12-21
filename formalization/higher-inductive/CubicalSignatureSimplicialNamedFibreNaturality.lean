import CubicalSignatureSimplicialMovingFibreCap
import CubicalSignatureSimplicialStrictFibreNaturality

namespace NatCubical.Glue.Sections.SignatureSimplicialNamedFibreNaturality

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialFibreLiftIndependence (Lift endpoint)
open SignatureSimplicialMovingFibreCap (endpointHomotopy)
open SignatureSimplicialFibreComparison (map lifted movedFactor movedFactor_upper movedFactor_over)
open SignatureSimplicialNamedHomotopyFibre (completed projection pathFactor liftMotion enterFibre boundary)
open SignatureSimplicialStrictFibreNaturality (stationary)
open SignatureSimplicialKanHomotopyCategory (unit completeMap completeMap_reads)
open SignatureSimplicialHornCompletion (right_kan)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialKanFibrationInversion (homotopyMap)

universe u
noncomputable section

variable {D X Y X' Y' : Simplicial.{u}}
  (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  (s : Simplicial.Map X X') (t : Simplicial.Map Y Y') (commutes : s.thenMap g = f.thenMap t)
  (p : Simplicial.Map Simplicial.Point Y) (enter : Simplicial.Map D X)
  (motion : Simplicial.Homotopy (enter.thenMap f) ((Simplicial.point D).thenMap p))

/-- Postcompose the original entire boundary motion by the strict
    base square, retaining the same original named source cone. -/
def movedMotion : Simplicial.Homotopy ((enter.thenMap s).thenMap g)
    ((Simplicial.point D).thenMap (p.thenMap t)) where
  value x time := t.apply (motion.value x time)
  zero x := (congrArg t.apply (motion.zero x)).trans (congrArg (fun map => map.apply (enter.apply x)) commutes.symm)
  one x := congrArg t.apply (motion.one x)
  natural a x time :=
    (congrArg t.apply (motion.natural a x time)).trans (t.natural a (motion.value x time))

private abbrev request := homotopyMap (postcompose (movedMotion f g s t commutes p enter motion) (unit Y'))
private abbrev sameSquare := stationary f g s t commutes
private abbrev move := movedFactor f g s t (sameSquare f g s t commutes)
private abbrev left := (enter.thenMap s).thenMap (pathFactor g)
private abbrev right := (enter.thenMap (pathFactor f)).thenMap (move f g s t commutes)

private def direct : Lift (p := projection g) (request f g s t commutes p enter motion) (left g s enter) where
  line := (liftMotion g (p.thenMap t) (enter.thenMap s) (movedMotion f g s t commutes p enter motion)).line
  project := (liftMotion g (p.thenMap t) (enter.thenMap s) (movedMotion f g s t commutes p enter motion)).project
  lower := (liftMotion g (p.thenMap t) (enter.thenMap s) (movedMotion f g s t commutes p enter motion)).readsCap

private def continued : Lift (p := projection g) (request f g s t commutes p enter motion) (right f g s t commutes enter) where
  line := (liftMotion f p enter motion).line.thenMap (move f g s t commutes)
  project := by
    apply Simplicial.Map.ext
    intro n x
    let original := (liftMotion f p enter motion).line.apply x
    have first := congrArg (fun map => map.apply original) (movedFactor_over f g s t (sameSquare f g s t commutes))
    have second := congrArg (fun map => (completeMap t).apply (map.apply x)) (liftMotion f p enter motion).project
    have third := congrArg (fun map => map.apply (motion.value x.1 x.2.down)) (completeMap_reads t)
    exact first.trans (second.trans third)
  lower x := congrArg (move f g s t commutes).apply ((liftMotion f p enter motion).readsCap x)

private def caps : Simplicial.Homotopy (left g s enter) (right f g s t commutes enter) where
  value x time := (lifted f g s t (sameSquare f g s t commutes)).line.apply (enter.apply x, ⟨time⟩)
  zero x := (lifted f g s t (sameSquare f g s t commutes)).readsCap (enter.apply x)
  one x := congrArg (fun map => map.apply (enter.apply x))
    (movedFactor_upper f g s t (sameSquare f g s t commutes)).symm
  natural a x time :=
    (congrArg (fun y => (lifted f g s t (sameSquare f g s t commutes)).line.apply (y, ⟨a.comp time⟩))
      (enter.natural a x)).trans ((lifted f g s t (sameSquare f g s t commutes)).line.natural a (enter.apply x, ⟨time⟩))

private theorem caps_over {n : Nat} (x : D.grade n) (time : _) :
    (projection g).apply ((caps f g s t commutes enter).value x time) =
      (request f g s t commutes p enter motion).apply (x, ⟨constantTime n false⟩) := by
  have first := congrArg (fun map => map.apply (enter.apply x, ⟨time⟩))
    (lifted f g s t (sameSquare f g s t commutes)).project
  change (projection g).apply ((caps f g s t commutes enter).value x time) =
    (unit Y').apply ((s.thenMap g).apply (enter.apply x)) at first
  have second := congrArg (fun y => (unit Y').apply (t.apply y)) (motion.zero x).symm
  have middle := congrArg (fun map : Simplicial.Map X Y' => (unit Y').apply (map.apply (enter.apply x))) commutes
  exact first.trans (middle.trans second)

/-- The actual chosen named fibre comparison is natural up to a
    homotopy over the original target vertex. It uses the stationary
    comparison on the commuting square and the entire transported
    original cone motion, with no coherence assumption on fillers. -/
def natural :
    Simplicial.Homotopy
      (enterFibre g (p.thenMap t) (enter.thenMap s) (movedMotion f g s t commutes p enter motion))
      ((enterFibre f p enter motion).thenMap (map f g s t (sameSquare f g s t commutes) p)) := by
  let top := boundary (p.thenMap t)
  let upper {n : Nat} (x : D.grade n) :=
    (postcompose (movedMotion f g s t commutes p enter motion) (unit Y')).one x
  let h := endpointHomotopy top upper (direct f g s t commutes p enter motion)
    (continued f g s t commutes p enter motion) (caps f g s t commutes enter)
    (caps_over f g s t commutes p enter motion) (right_kan (completed g))
  exact h

end
end NatCubical.Glue.Sections.SignatureSimplicialNamedFibreNaturality
