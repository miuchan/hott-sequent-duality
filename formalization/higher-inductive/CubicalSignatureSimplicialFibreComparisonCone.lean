import CubicalSignatureSimplicialStrictFibreNaturality

namespace NatCubical.Glue.Sections.SignatureSimplicialFibreComparisonCone

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialDependentSections (left)
open SignatureSimplicialFibreFromBaseVertex (strictFibre strictToHomotopy)
open SignatureSimplicialFibreLiftIndependence (Lift endpoint endpointHomotopy)
open SignatureSimplicialNamedHomotopyFibre (completed projection boundary pathFactor liftMotion enterFibre)
open SignatureSimplicialKanHomotopyCategory (unit)
open SignatureSimplicialHornCompletion (right_kan)
open SignatureSimplicialFibreComparison (lifted movedFactor_upper map)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialKanFibrationInversion (homotopyMap)

universe u
noncomputable section

variable {D X Y X' Y' : Simplicial.{u}}
  (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  (s : Simplicial.Map X X') (t : Simplicial.Map Y Y')
  (motion : Simplicial.Homotopy (s.thenMap g) (f.thenMap t))
  (point : Simplicial.Map Simplicial.Point Y)
  (cone : Simplicial.Map D (strictFibre f point))

private abbrev source := cone.thenMap (left f point)

/-- The entire original square motion at the simplex cone. The upper
    face now lies at the actual selected target point. -/
def coneMotion :
    Simplicial.Homotopy (((source f point cone).thenMap s).thenMap g)
      ((Simplicial.point D).thenMap (point.thenMap t)) where
  value x time := motion.value ((source f point cone).apply x) time
  zero x := motion.zero ((source f point cone).apply x)
  one x := (motion.one ((source f point cone).apply x)).trans
    ((congrArg t.apply (cone.apply x).property).trans
      (congrArg (point.thenMap t).apply (show (_ : PUnit) = _ from Subsingleton.elim _ _)))
  natural a x time :=
    (congrArg (fun value => motion.value value (a.comp time)) ((source f point cone).natural a x)).trans
      (motion.natural a ((source f point cone).apply x) time)

private abbrev enter := (source f point cone).thenMap s
private abbrev base := homotopyMap (postcompose (coneMotion f g s t motion point cone) (unit Y'))
private abbrev cap := (enter f s point cone).thenMap (pathFactor g)

private def routed : Lift (p := projection g) (base f g s t motion point cone) (cap f g s point cone) where
  line := ⟨fun x => (lifted f g s t motion).line.apply ((source f point cone).apply x.1, x.2),
    fun a x =>
      (congrArg (fun value => (lifted f g s t motion).line.apply
        (value, (SignatureBisimplicialSkeletalAttachment.representable 1).restrict a x.2))
        ((source f point cone).natural a x.1)).trans
        ((lifted f g s t motion).line.natural a ((source f point cone).apply x.1, x.2))⟩
  project := Simplicial.Map.ext fun x =>
    congrArg (fun map => map.apply ((source f point cone).apply x.1, x.2)) (lifted f g s t motion).project
  lower x := (lifted f g s t motion).readsCap ((source f point cone).apply x)

private def direct : Lift (p := projection g) (base f g s t motion point cone) (cap f g s point cone) where
  line := (liftMotion g (point.thenMap t) (enter f s point cone) (coneMotion f g s t motion point cone)).line
  project := (liftMotion g (point.thenMap t) (enter f s point cone) (coneMotion f g s t motion point cone)).project
  lower := (liftMotion g (point.thenMap t) (enter f s point cone) (coneMotion f g s t motion point cone)).readsCap

private theorem upperReads {n : Nat} (x : D.grade n) :
    (base f g s t motion point cone).apply (x, ⟨constantTime n true⟩) =
      (boundary (point.thenMap t)).apply PUnit.unit :=
  (postcompose (coneMotion f g s t motion point cone) (unit Y')).one x

/-- On a cone that starts in the strict named fibre, comparison across
    a moving square agrees up to homotopy with the one direct lift of
    the same entire boundary motion. Both lifts have exactly the same
    cap in the target factor and the same named resulting endpoint. -/
def comparison : Simplicial.Homotopy
    ((cone.thenMap (strictToHomotopy f point)).thenMap (map f g s t motion point))
    (enterFibre g (point.thenMap t) (enter f s point cone) (coneMotion f g s t motion point cone)) := by
  let endpointPoint := boundary (point.thenMap t)
  let exactUpper {n : Nat} (x : D.grade n) := upperReads f g s t motion point cone x
  let first := routed f g s t motion point cone
  let next := direct f g s t motion point cone
  let hom := endpointHomotopy endpointPoint exactUpper first next (right_kan (completed g))
  have reads : endpoint endpointPoint exactUpper first =
      (cone.thenMap (strictToHomotopy f point)).thenMap (map f g s t motion point) := by
    apply Simplicial.Map.ext
    intro n x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun map => map.apply ((source f point cone).apply x))
      (movedFactor_upper f g s t motion).symm) (show (_ : PUnit) = _ from Subsingleton.elim _ _)
  exact reads ▸ hom

end
end NatCubical.Glue.Sections.SignatureSimplicialFibreComparisonCone
