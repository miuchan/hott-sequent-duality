import CubicalSignatureNativeFibrantPullbacks
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureNativeDependentKanPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow matchingTarget matchingMap category)
open SignatureNativeFibrantPullbacks (presheafPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration (pullbackKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B} (a : Arrow X Z) (b : Arrow Y Z)
  (indexKan : Kan Cofibrations.original b.index.value) (relativeKan : Kan Cofibrations.original (matchingMap b))

abbrev indexPullback := SignatureNativeFibrantPullbacks.chosenPullback a.index b.index indexKan

/-- Forgetting the relative match uses the base change of the original index Kan map. -/
def totalKan : Kan Cofibrations.original b.total.value :=
  DependentSum.composedKan (pullbackKan b.index.value Z.projection.value indexKan) relativeKan

abbrev totalPullback := SignatureNativeFibrantPullbacks.chosenPullback a.total b.total (totalKan b indexKan relativeKan)

set_option hygiene false in
local notation "Index" => indexPullback a b indexKan
set_option hygiene false in
local notation "Total" => totalPullback a b indexKan relativeKan

private theorem indexSquare :
    ((Total).left.thenFamily X.projection).thenFamily a.index = ((Total).right.thenFamily Y.projection).thenFamily b.index :=
  FamilyMap.equal_of_value_eq fun point =>
    (a.commutes_at ((Total).left.value.apply point)).trans
      ((congrArg (fun arrow => Z.projection.value.apply (arrow.value.apply point)) (Total).square).trans
        (b.commutes_at ((Total).right.value.apply point)).symm)

/-- The actual total pullback maps to the actual index pullback by the two original projections. -/
def projection : SignatureNativeUniverseRoofs.Arrow (Total).apex (Index).apex :=
  (Index).lift ((Total).left.thenFamily X.projection) ((Total).right.thenFamily Y.projection)
    (indexSquare a b indexKan relativeKan)

theorem projection_left : (projection a b indexKan relativeKan).thenFamily (Index).left = (Total).left.thenFamily X.projection :=
  (Index).lift_left _ _ _

theorem projection_right : (projection a b indexKan relativeKan).thenFamily (Index).right = (Total).right.thenFamily Y.projection :=
  (Index).lift_right _ _ _

section Matching

abbrev leftTarget := (Index).left.value.pullback X.projection.value

def leftMatching : Map (Total).apex.family.total (leftTarget a b indexKan) where
  apply point := ⟨((Total).left.value.apply point, (projection a b indexKan relativeKan).value.apply point),
    congrArg (fun arrow => arrow.value.apply point) (projection_left a b indexKan relativeKan)⟩
  natural point sub := Subtype.ext (Prod.ext ((Total).left.value.natural point sub)
    ((projection a b indexKan relativeKan).value.natural point sub))

def matchingChange : Map (leftTarget a b indexKan) (matchingTarget b) where
  apply point := ⟨(a.total.value.apply point.val.1, (Index).right.value.apply point.val.2),
    ((congrArg (fun arrow => arrow.value.apply point.val.2) (Index).square).symm.trans
      (congrArg a.index.value.apply point.property)).trans (a.commutes_at point.val.1)⟩
  natural point sub := Subtype.ext (Prod.ext (a.total.value.natural point.val.1 sub)
    ((Index).right.value.natural point.val.2 sub))

abbrev literalMatching := (matchingMap b).pullback (matchingChange a b indexKan)

private def packMatching : Map (Total).apex.family.total (literalMatching a b indexKan) where
  apply point := ⟨((leftMatching a b indexKan relativeKan).apply point, (Total).right.value.apply point),
    Subtype.ext (Prod.ext (congrArg (fun arrow => arrow.value.apply point) (Total).square.symm)
      (congrArg (fun arrow => arrow.value.apply point) (projection_right a b indexKan relativeKan).symm))⟩
  natural point sub := Subtype.ext (Prod.ext ((leftMatching a b indexKan relativeKan).natural point sub)
    ((Total).right.value.natural point sub))

private def literalLeft : Map (literalMatching a b indexKan) X.total.family.total :=
  ⟨fun point => point.val.1.val.1, fun _ _ => rfl⟩

private def literalRight : Map (literalMatching a b indexKan) Y.total.family.total :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private theorem literal_agrees : (literalLeft a b indexKan).thenMap a.total.value = (literalRight a b indexKan).thenMap b.total.value :=
  Map.equal_of_apply_eq fun point => (congrArg (fun matchPoint => matchPoint.val.1) point.property).symm

private def unpackMatching : Map (literalMatching a b indexKan) (Total).apex.family.total :=
  (presheafPullback a.total b.total).lift (literalLeft a b indexKan) (literalRight a b indexKan) (literal_agrees a b indexKan)

private theorem unpack_left {d : Nat} (point : (literalMatching a b indexKan).At d) :
    (Total).left.value.apply ((unpackMatching a b indexKan relativeKan).apply point) = point.val.1.val.1 :=
  congrArg (fun map => map.apply point) ((presheafPullback a.total b.total).lift_left _ _ (literal_agrees a b indexKan))

private theorem unpack_right {d : Nat} (point : (literalMatching a b indexKan).At d) :
    (Total).right.value.apply ((unpackMatching a b indexKan relativeKan).apply point) = point.val.2 :=
  congrArg (fun map => map.apply point) ((presheafPullback a.total b.total).lift_right _ _ (literal_agrees a b indexKan))

private theorem unpack_index {d : Nat} (point : (literalMatching a b indexKan).At d) :
    (projection a b indexKan relativeKan).value.apply ((unpackMatching a b indexKan relativeKan).apply point) = point.val.1.val.2 := by
  let named := (unpackMatching a b indexKan relativeKan).apply point
  apply (presheafPullback a.index b.index).ext_at
  · exact (congrArg (fun arrow => arrow.value.apply named) (projection_left a b indexKan relativeKan)).trans
      ((congrArg X.projection.value.apply (unpack_left a b indexKan relativeKan point)).trans point.val.1.property.symm)
  · exact (congrArg (fun arrow => arrow.value.apply named) (projection_right a b indexKan relativeKan)).trans
      ((congrArg Y.projection.value.apply (unpack_right a b indexKan relativeKan point)).trans
        (congrArg (fun matchPoint => matchPoint.val.2) point.property))

/-- The left relative matching map is isomorphic to the literal base change of the original
    right-hand matching map, with its two chosen projections. -/
def matchingIso : Iso (Total).apex.family.total (literalMatching a b indexKan) where
  forward := packMatching a b indexKan relativeKan
  backward := unpackMatching a b indexKan relativeKan
  backward_forward point := (presheafPullback a.total b.total).ext_at
    (unpack_left a b indexKan relativeKan ((packMatching a b indexKan relativeKan).apply point))
    (unpack_right a b indexKan relativeKan ((packMatching a b indexKan relativeKan).apply point))
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (unpack_left a b indexKan relativeKan point) (unpack_index a b indexKan relativeKan point)))
    (unpack_right a b indexKan relativeKan point))

theorem matchingIso_over : (matchingIso a b indexKan relativeKan).over (leftMatching a b indexKan relativeKan) =
    (matchingMap b).pullbackProjection (matchingChange a b indexKan) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (unpack_left a b indexKan relativeKan point) (unpack_index a b indexKan relativeKan point))

def matchingKan : Kan Cofibrations.original (leftMatching a b indexKan relativeKan) :=
  (matchingIso a b indexKan relativeKan).readKan _ ((matchingIso_over a b indexKan relativeKan).symm ▸
    pullbackKan (matchingMap b) (matchingChange a b indexKan) relativeKan)

end Matching

section Apex

private def swappedTarget : Iso (leftTarget a b indexKan) (X.projection.value.pullback (Index).left.value) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def leftTargetProjection : Map (leftTarget a b indexKan) (Index).apex.family.total :=
  (Index).left.value.pullbackForget X.projection.value

private def targetKan : Kan Cofibrations.original (leftTargetProjection a b indexKan) :=
  (swappedTarget a b indexKan).readKan (leftTargetProjection a b indexKan)
    (pullbackKan X.projection.value (Index).left.value X.kan)

/-- Compose the left matching Kan lift with the pullback of the original projection over the
    new index model. The result is the actual relative operation of the pullback model. -/
def projectionKan : Kan Cofibrations.original (projection a b indexKan relativeKan).value :=
  DependentSum.composedKan (first := leftTargetProjection a b indexKan)
    (second := leftMatching a b indexKan relativeKan) (targetKan a b indexKan) (matchingKan a b indexKan relativeKan)

def model : Model B := ⟨(Index).apex, (Total).apex, projection a b indexKan relativeKan, projectionKan a b indexKan relativeKan⟩

def left : Arrow (model a b indexKan relativeKan) X :=
  ⟨(Index).left, (Total).left, projection_left a b indexKan relativeKan⟩

def right : Arrow (model a b indexKan relativeKan) Y :=
  ⟨(Index).right, (Total).right, projection_right a b indexKan relativeKan⟩

def leftIndexKan : Kan Cofibrations.original (left a b indexKan relativeKan).index.value :=
  SignatureNativeFibrantPullbacks.legKan a.index b.index indexKan

def leftTotalKan : Kan Cofibrations.original (left a b indexKan relativeKan).total.value :=
  SignatureNativeFibrantPullbacks.legKan a.total b.total (totalKan b indexKan relativeKan)

def leftMatchingKan : Kan Cofibrations.original (matchingMap (left a b indexKan relativeKan)) :=
  matchingKan a b indexKan relativeKan

end Apex

section Universal

variable {probe : Model B} (p : Arrow probe X) (q : Arrow probe Y) (agrees : p.thenMap a = q.thenMap b)

def lift : Arrow probe (model a b indexKan relativeKan) := by
  let lower := congrArg Arrow.index agrees
  let upper := congrArg Arrow.total agrees
  let onIndex := (Index).lift p.index q.index lower
  let onTotal := (Total).lift p.total q.total upper
  refine ⟨onIndex, onTotal, FamilyMap.equal_of_value_eq ?_⟩
  intro d point
  let inputIndex := probe.projection.value.apply point
  let movedTotal := onTotal.value.apply point
  apply (presheafPullback a.index b.index).ext_at
  · have atIndex := congrArg (fun arrow => arrow.value.apply inputIndex) ((Index).lift_left p.index q.index lower)
    have atTotal := congrArg (fun arrow => arrow.value.apply point) ((Total).lift_left p.total q.total upper)
    exact atIndex.trans ((p.commutes_at point).trans ((congrArg X.projection.value.apply atTotal).symm.trans
      (congrArg (fun arrow => arrow.value.apply movedTotal) (projection_left a b indexKan relativeKan)).symm))
  · have atIndex := congrArg (fun arrow => arrow.value.apply inputIndex) ((Index).lift_right p.index q.index lower)
    have atTotal := congrArg (fun arrow => arrow.value.apply point) ((Total).lift_right p.total q.total upper)
    exact atIndex.trans ((q.commutes_at point).trans ((congrArg Y.projection.value.apply atTotal).symm.trans
      (congrArg (fun arrow => arrow.value.apply movedTotal) (projection_right a b indexKan relativeKan)).symm))

theorem lift_left : (lift a b indexKan relativeKan p q agrees).thenMap (left a b indexKan relativeKan) = p :=
  Arrow.ext ((Index).lift_left p.index q.index (congrArg Arrow.index agrees))
    ((Total).lift_left p.total q.total (congrArg Arrow.total agrees))

theorem lift_right : (lift a b indexKan relativeKan p q agrees).thenMap (right a b indexKan relativeKan) = q :=
  Arrow.ext ((Index).lift_right p.index q.index (congrArg Arrow.index agrees))
    ((Total).lift_right p.total q.total (congrArg Arrow.total agrees))

theorem lift_unique (other : Arrow probe (model a b indexKan relativeKan))
    (namedLeft : other.thenMap (left a b indexKan relativeKan) = p)
    (namedRight : other.thenMap (right a b indexKan relativeKan) = q) :
    other = lift a b indexKan relativeKan p q agrees :=
  Arrow.ext ((Index).unique p.index q.index (congrArg Arrow.index agrees) other.index
    (congrArg Arrow.index namedLeft) (congrArg Arrow.index namedRight))
    ((Total).unique p.total q.total (congrArg Arrow.total agrees) other.total
      (congrArg Arrow.total namedLeft) (congrArg Arrow.total namedRight))

end Universal

/-- The Kan pullback has the strict universal property of the actual two-sort category. -/
def chosenPullback : Pullback (D := category B) a b where
  apex := model a b indexKan relativeKan
  left := left a b indexKan relativeKan
  right := right a b indexKan relativeKan
  square := Arrow.ext (Index).square (Total).square
  lift := lift a b indexKan relativeKan
  lift_left := lift_left a b indexKan relativeKan
  lift_right := lift_right a b indexKan relativeKan
  unique := lift_unique a b indexKan relativeKan

open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

def presheafIndex : TotalPullback a.index.value b.index.value
    (chosenPullback a b indexKan relativeKan).left.index.value (chosenPullback a b indexKan relativeKan).right.index.value :=
  presheafPullback a.index b.index

def presheafTotal : TotalPullback a.total.value b.total.value
    (chosenPullback a b indexKan relativeKan).left.total.value (chosenPullback a b indexKan relativeKan).right.total.value :=
  presheafPullback a.total b.total

end
end NatCubical.Glue.Sections.SignatureNativeDependentKanPullbacks
