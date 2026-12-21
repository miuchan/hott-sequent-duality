import CubicalSignatureSimplicialFibreComparison
import CubicalSignatureSimplicialFibreLiftIndependence

namespace NatCubical.Glue.Sections.SignatureSimplicialStrictFibreNaturality

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialDependentSections (left)
open SignatureSimplicialFibreFromBaseVertex (strictFibre strictToHomotopy)
open SignatureSimplicialFibreLiftIndependence (Lift endpointHomotopy)
open SignatureSimplicialNamedHomotopyFibre (completed projection boundary pathFactor)
open SignatureSimplicialHornCompletion (right_kan factorizes)
open SignatureSimplicialFibreComparison (lifted movedFactor movedFactor_upper map)

universe u
noncomputable section

variable {X Y X' Y' : Simplicial.{u}} (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  (s : Simplicial.Map X X') (t : Simplicial.Map Y Y')
  (commutes : s.thenMap g = f.thenMap t) (point : Simplicial.Map Simplicial.Point Y)

/-- Read a strictly commuting square as a stationary comparison of
    its two routes. -/
def stationary : Simplicial.Homotopy (s.thenMap g) (f.thenMap t) where
  value x _ := (s.thenMap g).apply x
  zero _ := rfl
  one x := congrArg (fun map => map.apply x) commutes
  natural a x _ := (s.thenMap g).natural a x

/-- The exact change of both a strict fibre point and its named base. -/
def strictMap : Simplicial.Map (strictFibre f point) (strictFibre g (point.thenMap t)) where
  apply x := ⟨(s.apply x.val.1, x.val.2),
    (congrArg (fun map => map.apply x.val.1) commutes).trans (congrArg t.apply x.property)⟩
  natural a x := Subtype.ext (Prod.ext (s.natural a x.val.1) rfl)

private abbrev S := strictFibre f point
private abbrev clock : Simplicial.{u} := SignatureBisimplicialSkeletalAttachment.representable 1
private abbrev constantBase : Simplicial.Map (product (S f point) clock) (SignatureSimplicialNamedHomotopyFibre.target (Y := Y')) :=
  (Simplicial.point _).thenMap (boundary (point.thenMap t))

private def cap : Simplicial.Map (S f point) (SignatureSimplicialHornCompletion.replaced (completed g)) :=
  ((left f point).thenMap s).thenMap (pathFactor g)

private def straight : Lift (p := projection g) (constantBase f t point) (cap f g s point) where
  line := ⟨fun x => (cap f g s point).apply x.1, fun a x => (cap f g s point).natural a x.1⟩
  project := Simplicial.Map.ext fun x =>
    (congrArg (fun map => map.apply (s.apply x.1.val.1)) (factorizes (completed g))).trans
      (congrArg (SignatureSimplicialKanHomotopyCategory.unit Y').apply
        ((congrArg (fun map => map.apply x.1.val.1) commutes).trans (congrArg t.apply x.1.property)))
  lower _ := rfl

private def chosen : Lift (p := projection g) (constantBase f t point) (cap f g s point) where
  line := ⟨fun x => (lifted f g s t (stationary f g s t commutes)).line.apply (x.1.val.1, x.2),
    fun a x => (lifted f g s t (stationary f g s t commutes)).line.natural a (x.1.val.1, x.2)⟩
  project := Simplicial.Map.ext fun x =>
    (congrArg (fun map => map.apply (x.1.val.1, x.2)) (lifted f g s t (stationary f g s t commutes)).project).trans
      (congrArg (SignatureSimplicialKanHomotopyCategory.unit Y').apply
        ((congrArg (fun map => map.apply x.1.val.1) commutes).trans (congrArg t.apply x.1.property)))
  lower x := (lifted f g s t (stationary f g s t commutes)).readsCap x.val.1

/-- Inclusion of a strict fibre into its chosen Kan homotopy fibre
    respects any strictly commuting square up to an actual homotopy
    inside the target fibre. The cap and both named vertices remain
    fixed across the comparison of the two chosen factorizations. -/
def comparison : Simplicial.Homotopy
    ((strictMap f g s t commutes point).thenMap (strictToHomotopy g (point.thenMap t)))
    ((strictToHomotopy f point).thenMap (map f g s t (stationary f g s t commutes) point)) := by
  let basePoint := boundary (point.thenMap t)
  let upper : ∀ {n : Nat} (x : (S f point).grade n),
      (constantBase f t point).apply (x, ⟨constantTime n true⟩) = basePoint.apply PUnit.unit :=
    fun _ => rfl
  let fixed := straight f g s t commutes point
  let moving := chosen f g s t commutes point
  let motion := endpointHomotopy basePoint upper fixed moving (right_kan (completed g))
  have reads : SignatureSimplicialFibreLiftIndependence.endpoint basePoint upper moving =
      (strictToHomotopy f point).thenMap (map f g s t (stationary f g s t commutes) point) := by
    apply Simplicial.Map.ext
    intro n x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun map => map.apply x.val.1) (movedFactor_upper f g s t
      (stationary f g s t commutes)).symm) (show (_ : PUnit) = _ from Subsingleton.elim _ _)
  exact reads ▸ motion

end
end NatCubical.Glue.Sections.SignatureSimplicialStrictFibreNaturality
