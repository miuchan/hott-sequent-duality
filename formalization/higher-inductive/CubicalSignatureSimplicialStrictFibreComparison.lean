import CubicalSignatureSimplicialRightProperInversion
import CubicalSignatureSimplicialFibreFromBaseVertex

namespace NatCubical.Glue.Sections.SignatureSimplicialStrictFibreComparison

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Filler Square)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (pullback left right pullMap baseChangeKan)
open SignatureSimplicialNamedHomotopyFibre (fibre pathFactor projection completed boundary target factorInverse targetInverse)
open SignatureSimplicialKanHomotopyCategory (unit completeMap completeMap_reads)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHornCompletion (factorizes left_lifts right_kan replaced)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanFibreInvariant (mapFibre realizedMapFibre)
open SignatureSimplicialRightProperInversion (realizedPullInverted)

universe u
noncomputable section

variable {X Y X' Y' : Simplicial.{u}}
  (f : Simplicial.Map X Y) (g : Simplicial.Map X' Y')
  (source : Simplicial.Map X X') (targetMap : Simplicial.Map Y Y')
  (square : source.thenMap g = f.thenMap targetMap)

private abbrev finished := completeMap targetMap

include square in
private theorem topFits :
    (source.thenMap (pathFactor g)).thenMap (projection g) =
      (pathFactor f).thenMap ((projection f).thenMap (finished targetMap)) := by
  apply Simplicial.Map.ext
  intro n point
  have lhs := congrArg (fun map => map.apply (source.apply point)) (factorizes (completed g))
  have names := congrArg (fun map : Simplicial.Map X Y' => (unit Y').apply (map.apply point)) square
  have rhs := congrArg (fun map => map.apply point) (factorizes (completed f))
  have target := congrArg (fun map => map.apply (f.apply point)) (completeMap_reads targetMap)
  exact lhs.trans (names.trans (target.symm.trans (congrArg (finished targetMap).apply rhs).symm))

private def extension : Filler
    (⟨source.thenMap (pathFactor g), (projection f).thenMap (finished targetMap), topFits f g source targetMap square⟩ :
      Square (pathFactor f) (projection g)) :=
  left_lifts (completed f) (projection g) (right_kan (completed g))
    ⟨source.thenMap (pathFactor g), (projection f).thenMap (finished targetMap), topFits f g source targetMap square⟩

/-- For a strict square use the exact original cap in both factorizations. -/
def movedFactor : Simplicial.Map (replaced (completed f)) (replaced (completed g)) :=
  (extension f g source targetMap square).map

theorem movedFactor_over :
    (movedFactor f g source targetMap square).thenMap (projection g) =
      (projection f).thenMap (finished targetMap) :=
  (extension f g source targetMap square).readsBottom

theorem movedFactor_reads :
    (pathFactor f).thenMap (movedFactor f g source targetMap square) = source.thenMap (pathFactor g) :=
  (extension f g source targetMap square).readsTop

private def completeMapInverse (inv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (finished targetMap)) := by
  let eval := nativeRealization
  let r := eval.functor
  have factorSquare :=
    (r.map_comp targetMap (unit Y')).symm.trans
      ((congrArg r.map (completeMap_reads targetMap).symm).trans (r.map_comp (unit Y) (finished targetMap)))
  exact InvertibleSquare.bottom factorSquare (targetInverse (Y := Y)) (targetInverse (Y := Y')) inv

private def movedInverse (sourceInv : Inverse (nativeRealization.functor.map source)) :
    Inverse (nativeRealization.functor.map (movedFactor f g source targetMap square)) := by
  let r := nativeRealization.functor
  have decomposition := (r.map_comp source (pathFactor g)).symm.trans
    ((congrArg r.map (movedFactor_reads f g source targetMap square).symm).trans
      (r.map_comp (pathFactor f) (movedFactor f g source targetMap square)))
  exact InvertibleSquare.bottom decomposition (factorInverse f) (factorInverse g) sourceInv

private abbrev pulled := pullback (projection g) (finished targetMap)

private def overLift : Simplicial.Map (replaced (completed f)) (pulled g targetMap) where
  apply x := ⟨((movedFactor f g source targetMap square).apply x, (projection f).apply x),
    congrArg (fun q => q.apply x) (movedFactor_over f g source targetMap square)⟩
  natural a x := Subtype.ext (Prod.ext ((movedFactor f g source targetMap square).natural a x)
    ((projection f).natural a x))

private def forgetIdentityPullback {E K : Simplicial.{u}} (q : Simplicial.Map E K) :
    Inverse (E := Simplicial.category) (left q (Simplicial.Map.identity K)) :=
  ⟨⟨fun x => ⟨(x, q.apply x), rfl⟩, fun a x => Subtype.ext (Prod.ext rfl (q.natural a x))⟩,
    Simplicial.Map.ext fun x => Subtype.ext (Prod.ext rfl x.property), rfl⟩

private def realizedLeft (targetInv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (left (projection g) (finished targetMap))) := by
  let lower := projection g
  let identity := Simplicial.Map.identity (target (Y := Y'))
  let read := forgetIdentityPullback lower
  have first := realizedPullInverted lower (g := finished targetMap) (h := identity) (finished targetMap) rfl
    (right_kan (completed g)) (completeMapInverse targetMap targetInv)
  have next := nativeRealization.strictInverse _ read.inv read.forward_inv read.inv_forward
  have coordinates : (pullMap lower (finished targetMap) (h := identity) rfl).thenMap (left lower identity) =
      left lower (finished targetMap) := rfl
  exact coordinates ▸ nativeRealization.composed first next

private def realizedOverLift (sourceInv : Inverse (nativeRealization.functor.map source))
    (targetInv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (overLift f g source targetMap square)) := by
  let r := nativeRealization.functor
  let K := SignatureSimplicialKanHomotopyCategory.category
  have reads : (overLift f g source targetMap square).thenMap (left (projection g) (finished targetMap)) =
      movedFactor f g source targetMap square := rfl
  have factorSquare :=
    (r.map_comp (overLift f g source targetMap square) (left (projection g) (finished targetMap))).symm.trans
      ((congrArg r.map reads).trans (K.then_id _).symm)
  exact InvertibleSquare.top factorSquare (movedInverse f g source targetMap square sourceInv) (realizedLeft g targetMap targetInv)
    ⟨_, K.id_then _, K.id_then _⟩

variable (point : Simplicial.Map Simplicial.Point Y)

private theorem pointRead :
    (boundary point).thenMap (finished targetMap) = boundary (point.thenMap targetMap) :=
  congrArg point.thenMap (completeMap_reads targetMap)

private def flatten : Simplicial.Map (pullback (right (projection g) (finished targetMap)) (boundary point))
    (fibre g (point.thenMap targetMap)) where
  apply x := ⟨(x.val.1.val.1, x.val.2),
    x.val.1.property.trans ((congrArg (finished targetMap).apply x.property).trans
      (congrArg (fun map => map.apply x.val.2) (pointRead targetMap point)))⟩
  natural _ _ := rfl

private def nest : Simplicial.Map (fibre g (point.thenMap targetMap))
    (pullback (right (projection g) (finished targetMap)) (boundary point)) where
  apply x := ⟨(⟨(x.val.1, (boundary point).apply x.val.2), x.property.trans
    (congrArg (fun map => map.apply x.val.2) (pointRead targetMap point)).symm⟩, x.val.2), rfl⟩
  natural a x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ((boundary point).natural a x.val.2))) rfl)

private def flattenInverse : Inverse (E := Simplicial.category) (flatten g targetMap point) :=
  ⟨nest g targetMap point, Simplicial.Map.ext fun x =>
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl x.property.symm)) rfl), rfl⟩

def map : Simplicial.Map (fibre f point) (fibre g (point.thenMap targetMap)) :=
  (mapFibre (boundary point) (overLift f g source targetMap square) rfl).thenMap (flatten g targetMap point)

theorem map_total :
    (map f g source targetMap square point).thenMap
      (left (projection g) (boundary (point.thenMap targetMap))) =
    (left (projection f) (boundary point)).thenMap (movedFactor f g source targetMap square) := rfl

set_option maxHeartbeats 1000000 in
/-- A strictly commuting square of inverted source and target maps
    induces an inverted map on the actual named Kan homotopy fibres. -/
def realizedMapInverse (sourceInv : Inverse (nativeRealization.functor.map source))
    (targetInv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (map f g source targetMap square point)) := by
  let comparison := flattenInverse g targetMap point
  exact nativeRealization.composed
    (realizedMapFibre (overLift f g source targetMap square) rfl (boundary point) (right_kan (completed f))
      (baseChangeKan (projection g) (finished targetMap) (right_kan (completed g)))
      (realizedOverLift f g source targetMap square sourceInv targetInv))
    (nativeRealization.strictInverse _ comparison.inv comparison.forward_inv comparison.inv_forward)

/-- The induced map on the literal strict fibres, using the two maps
    in the given square. -/
def strictMap :
    Simplicial.Map (SignatureSimplicialFibreFromBaseVertex.strictFibre f point)
      (SignatureSimplicialFibreFromBaseVertex.strictFibre g (point.thenMap targetMap)) where
  apply x := ⟨(source.apply x.val.1, x.val.2),
    (congrArg (fun map => map.apply x.val.1) square).trans (congrArg targetMap.apply x.property)⟩
  natural shape x := Subtype.ext (Prod.ext (source.natural shape x.val.1) rfl)

/-- The chosen homotopy-fibre comparison agrees strictly on the
    entire original strict fibres and on their named points. -/
theorem strict_commutes :
    (SignatureSimplicialFibreFromBaseVertex.strictToHomotopy f point).thenMap (map f g source targetMap square point) =
      (strictMap f g source targetMap square point).thenMap
        (SignatureSimplicialFibreFromBaseVertex.strictToHomotopy g (point.thenMap targetMap)) :=
  Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply x.val.1) (movedFactor_reads f g source targetMap square)) rfl)

section NamedPoint

variable {nextPoint : Simplicial.Map Simplicial.Point Y'} (names : point.thenMap targetMap = nextPoint)

/-- Use the same map over a separately written but strictly equal
    target vertex. -/
def mapAt : Simplicial.Map (fibre f point) (fibre g nextPoint) :=
  names ▸ map f g source targetMap square point

def strictMapAt :
    Simplicial.Map (SignatureSimplicialFibreFromBaseVertex.strictFibre f point)
      (SignatureSimplicialFibreFromBaseVertex.strictFibre g nextPoint) :=
  names ▸ strictMap f g source targetMap square point

theorem strictMapAt_reads {n : Nat} (value : (SignatureSimplicialFibreFromBaseVertex.strictFibre f point).grade n) :
    ((strictMapAt f g source targetMap square point names).apply value).val =
      (source.apply value.val.1, value.val.2) := by
  cases names
  rfl

theorem strict_commutesAt :
    (SignatureSimplicialFibreFromBaseVertex.strictToHomotopy f point).thenMap
      (mapAt f g source targetMap square point names) =
      (strictMapAt f g source targetMap square point names).thenMap
        (SignatureSimplicialFibreFromBaseVertex.strictToHomotopy g nextPoint) := by
  cases names
  exact strict_commutes f g source targetMap square point

def realizedAtInverse (sourceInv : Inverse (nativeRealization.functor.map source))
    (targetInv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (mapAt f g source targetMap square point names)) := by
  cases names
  exact realizedMapInverse f g source targetMap square point sourceInv targetInv

end NamedPoint

end
end NatCubical.Glue.Sections.SignatureSimplicialStrictFibreComparison
