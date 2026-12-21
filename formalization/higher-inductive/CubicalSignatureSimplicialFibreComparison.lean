import CubicalSignatureSimplicialRightProperInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialFibreComparison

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
  (motion : Simplicial.Homotopy (source.thenMap g) (f.thenMap targetMap))

private abbrev finished := completeMap targetMap

private def empty : Subobject X := ⟨fun _ => False, fun _ _ impossible => impossible⟩

private def request : EndpointBoundary (projection g) (empty (X := X)) false where
  base := homotopyMap (postcompose motion (unit Y'))
  cap := source.thenMap (pathFactor g)
  wall := ⟨fun p => p.1.property.elim, fun _ p => p.1.property.elim⟩
  agrees p := p.property.elim
  capProject p :=
    (congrArg (fun move : Simplicial.Map X' (target (Y := Y')) => move.apply (source.apply p))
      (factorizes (completed g))).trans ((congrArg (unit Y').apply (motion.zero p)).symm)
  wallProject p _ := p.property.elim

/-- The literal whole chosen lift, with its original source cap. -/
def lifted := (request f g source targetMap motion).lift (right_kan (completed g))

private def upper : Simplicial.Map X (replaced (completed g)) where
  apply p := (lifted f g source targetMap motion).line.apply (p, ⟨constantTime _ true⟩)
  natural a p := (lifted f g source targetMap motion).line.natural a (p, ⟨constantTime _ true⟩)

private theorem upper_over :
    (upper f g source targetMap motion).thenMap (projection g) =
      (pathFactor f).thenMap ((projection f).thenMap (finished targetMap)) := by
  apply Simplicial.Map.ext
  intro n p
  have liftedRead := congrArg (fun q : Simplicial.Map _ (target (Y := Y')) =>
    q.apply (p, ⟨constantTime n true⟩)) (lifted f g source targetMap motion).project
  have baseRead := congrArg (fun q : Simplicial.Map X (target (Y := Y)) => q.apply p) (factorizes (completed f))
  have targetRead := congrArg (fun q : Simplicial.Map Y (target (Y := Y')) => q.apply (f.apply p)) (completeMap_reads targetMap)
  exact liftedRead.trans ((congrArg (unit Y').apply (motion.one p)).trans
    (targetRead.symm.trans ((congrArg (finished targetMap).apply baseRead).symm)))

private def extension : Filler
    (⟨upper f g source targetMap motion, (projection f).thenMap (finished targetMap), upper_over f g source targetMap motion⟩ :
      Square (pathFactor f) (projection g)) :=
  left_lifts (completed f) (projection g) (right_kan (completed g))
    ⟨upper f g source targetMap motion, (projection f).thenMap (finished targetMap), upper_over f g source targetMap motion⟩

/-- The actual chosen map of factored total spaces over the completed
    target. Its restriction to the original source reads the lifted end. -/
def movedFactor : Simplicial.Map (replaced (completed f)) (replaced (completed g)) :=
  (extension f g source targetMap motion).map

theorem movedFactor_over :
    (movedFactor f g source targetMap motion).thenMap (projection g) =
      (projection f).thenMap (finished targetMap) :=
  (extension f g source targetMap motion).readsBottom

theorem movedFactor_upper :
    (pathFactor f).thenMap (movedFactor f g source targetMap motion) = upper f g source targetMap motion :=
  (extension f g source targetMap motion).readsTop

/-- This comparison still reads the entire chosen base motion, with
    original cap and selected endpoint, before taking its fibre. -/
def liftedMotion :
    Simplicial.Homotopy (source.thenMap (pathFactor g))
      ((pathFactor f).thenMap (movedFactor f g source targetMap motion)) where
  value x time := (lifted f g source targetMap motion).line.apply (x, ⟨time⟩)
  zero x := (lifted f g source targetMap motion).readsCap x
  one x := congrArg (fun q => q.apply x) (movedFactor_upper f g source targetMap motion).symm
  natural a x time := (lifted f g source targetMap motion).line.natural a (x, ⟨time⟩)

private def completeMapInverse (inv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (finished targetMap)) := by
  let eval := nativeRealization
  let r := eval.functor
  have square :=
    (r.map_comp targetMap (unit Y')).symm.trans
      ((congrArg r.map (completeMap_reads targetMap).symm).trans (r.map_comp (unit Y) (finished targetMap)))
  exact InvertibleSquare.bottom square (targetInverse (Y := Y)) (targetInverse (Y := Y')) inv

private def movedInverse (sourceInv : Inverse (nativeRealization.functor.map source)) :
    Inverse (nativeRealization.functor.map (movedFactor f g source targetMap motion)) := by
  let eval := nativeRealization
  let r := eval.functor
  have square : r.map (source.thenMap (pathFactor g)) =
      r.map ((pathFactor f).thenMap (movedFactor f g source targetMap motion)) :=
    eval.homotopy (liftedMotion f g source targetMap motion)
  have decomposition :=
    (r.map_comp source (pathFactor g)).symm.trans
      (square.trans (r.map_comp (pathFactor f) (movedFactor f g source targetMap motion)))
  exact InvertibleSquare.bottom decomposition (factorInverse f) (factorInverse g) sourceInv

private abbrev pulled := pullback (projection g) (finished targetMap)

private def overLift : Simplicial.Map (replaced (completed f)) (pulled g targetMap) where
  apply x := ⟨((movedFactor f g source targetMap motion).apply x, (projection f).apply x),
    congrArg (fun q => q.apply x) (movedFactor_over f g source targetMap motion)⟩
  natural a x := Subtype.ext (Prod.ext ((movedFactor f g source targetMap motion).natural a x)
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
    Inverse (nativeRealization.functor.map (overLift f g source targetMap motion)) := by
  let r := nativeRealization.functor
  let K := SignatureSimplicialKanHomotopyCategory.category
  have reads : (overLift f g source targetMap motion).thenMap (left (projection g) (finished targetMap)) =
      movedFactor f g source targetMap motion := rfl
  have square :=
    (r.map_comp (overLift f g source targetMap motion) (left (projection g) (finished targetMap))).symm.trans
      ((congrArg r.map reads).trans (K.then_id _).symm)
  exact InvertibleSquare.top square (movedInverse f g source targetMap motion sourceInv) (realizedLeft g targetMap targetInv)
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

/-- The comparison between the actual chosen Kan fibres. It is built
    by lifting the original homotopy and extending through the
    original source factor, keeping the exact named boundary. -/
def map : Simplicial.Map (fibre f point) (fibre g (point.thenMap targetMap)) :=
  (mapFibre (boundary point) (overLift f g source targetMap motion) rfl).thenMap (flatten g targetMap point)

theorem map_total :
    (map f g source targetMap motion point).thenMap
      (left (projection g) (boundary (point.thenMap targetMap))) =
    (left (projection f) (boundary point)).thenMap (movedFactor f g source targetMap motion) := rfl

set_option maxHeartbeats 1000000 in
/-- A homotopy-commuting square of inverted source and target maps
    induces an inverted map on the actual named Kan homotopy fibres. -/
def realizedMapInverse (sourceInv : Inverse (nativeRealization.functor.map source))
    (targetInv : Inverse (nativeRealization.functor.map targetMap)) :
    Inverse (nativeRealization.functor.map (map f g source targetMap motion point)) := by
  let comparison := flattenInverse g targetMap point
  exact nativeRealization.composed
    (realizedMapFibre (overLift f g source targetMap motion) rfl (boundary point) (right_kan (completed f))
      (baseChangeKan (projection g) (finished targetMap) (right_kan (completed g)))
      (realizedOverLift f g source targetMap motion sourceInv targetInv))
    (nativeRealization.strictInverse _ comparison.inv comparison.forward_inv comparison.inv_forward)

end
end NatCubical.Glue.Sections.SignatureSimplicialFibreComparison
