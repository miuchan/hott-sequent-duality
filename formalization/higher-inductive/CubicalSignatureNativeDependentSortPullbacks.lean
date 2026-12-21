import CubicalSignatureNativeDependentSorts
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeDependentSortPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked matchingTarget matchingMap category)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration (pullbackKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B} (a : Arrow X Z) (b : Arrow Y Z)
  (indexWitness : UniformFillers (over := b.index.value) Cofibrations.original)
  (matchingWitness : UniformFillers (over := matchingMap b) Cofibrations.original)

abbrev indexPullback := SignatureNativeUniverseRoofs.chosenPullback a.index b.index indexWitness

def totalWitness : UniformFillers (over := b.total.value) Cofibrations.original :=
  matchingWitness.compose (indexWitness.pullback Z.projection.value)

abbrev totalPullback := SignatureNativeUniverseRoofs.chosenPullback a.total b.total (totalWitness b indexWitness matchingWitness)

set_option hygiene false in
local notation "Index" => indexPullback a b indexWitness
set_option hygiene false in
local notation "Total" => totalPullback a b indexWitness matchingWitness

private theorem indexSquare :
    ((Total).left.thenFamily X.projection).thenFamily a.index = ((Total).right.thenFamily Y.projection).thenFamily b.index := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (a.commutes_at ((Total).left.value.apply point)).trans
    ((congrArg (fun arrow => Z.projection.value.apply (arrow.value.apply point)) (Total).square).trans
      (b.commutes_at ((Total).right.value.apply point)).symm)

/-- The actual total pullback projects to the actual index pullback
    through the two original projections of the dependent sorts. -/
def projection : SignatureNativeUniverseRoofs.Arrow (Total).apex (Index).apex :=
  (Index).lift ((Total).left.thenFamily X.projection) ((Total).right.thenFamily Y.projection)
    (indexSquare a b indexWitness matchingWitness)

theorem projection_left : (projection a b indexWitness matchingWitness).thenFamily (Index).left =
    (Total).left.thenFamily X.projection :=
  (Index).lift_left _ _ _

theorem projection_right : (projection a b indexWitness matchingWitness).thenFamily (Index).right =
    (Total).right.thenFamily Y.projection :=
  (Index).lift_right _ _ _

private theorem pairedExt {A C D : SignatureNativeUniverseRoofs.Model B}
    (f : SignatureNativeUniverseRoofs.Arrow A D) (g : SignatureNativeUniverseRoofs.Arrow C D)
    (witness : UniformFillers (over := g.value) Cofibrations.original)
    {d : Nat} {first next : (SignatureNativeUniverseRoofs.chosenPullback f g witness).apex.family.total.At d}
    (left : (SignatureNativeUniverseRoofs.chosenPullback f g witness).left.value.apply first =
      (SignatureNativeUniverseRoofs.chosenPullback f g witness).left.value.apply next)
    (right : (SignatureNativeUniverseRoofs.chosenPullback f g witness).right.value.apply first =
      (SignatureNativeUniverseRoofs.chosenPullback f g witness).right.value.apply next) : first = next :=
  (SignatureNativeUniverseRoofs.unpack_pack f g first).symm.trans
    ((congrArg (SignatureNativeUniverseRoofs.unpack f g).apply (Subtype.ext (Prod.ext left right))).trans
      (SignatureNativeUniverseRoofs.unpack_pack f g next))

section Matching

/-- The actual matching target for the left projection at the dependent sort. -/
abbrev leftTarget := (Index).left.value.pullback X.projection.value

def leftMatching : Map (Total).apex.family.total (leftTarget a b indexWitness) where
  apply point := ⟨((Total).left.value.apply point, (projection a b indexWitness matchingWitness).value.apply point),
    congrArg (fun arrow => arrow.value.apply point) (projection_left a b indexWitness matchingWitness)⟩
  natural point sub := Subtype.ext (Prod.ext ((Total).left.value.natural point sub)
    ((projection a b indexWitness matchingWitness).value.natural point sub))

def matchingChange : Map (leftTarget a b indexWitness) (matchingTarget b) where
  apply point := ⟨(a.total.value.apply point.val.1, (Index).right.value.apply point.val.2),
    ((congrArg (fun arrow => arrow.value.apply point.val.2) (Index).square).symm.trans
      (congrArg a.index.value.apply point.property)).trans (a.commutes_at point.val.1)⟩
  natural point sub := Subtype.ext (Prod.ext (a.total.value.natural point.val.1 sub)
    ((Index).right.value.natural point.val.2 sub))

abbrev literalMatching := (matchingMap b).pullback (matchingChange a b indexWitness)

private def packMatching : Map (Total).apex.family.total (literalMatching a b indexWitness) where
  apply point := ⟨((leftMatching a b indexWitness matchingWitness).apply point, (Total).right.value.apply point),
    Subtype.ext (Prod.ext
      (congrArg (fun arrow => arrow.value.apply point) (Total).square.symm)
      (congrArg (fun arrow => arrow.value.apply point) (projection_right a b indexWitness matchingWitness).symm))⟩
  natural point sub := Subtype.ext (Prod.ext ((leftMatching a b indexWitness matchingWitness).natural point sub)
    ((Total).right.value.natural point sub))

private def readTotal : Map (literalMatching a b indexWitness) (SignatureNativeUniverseRoofs.literal a.total b.total) where
  apply point := ⟨(point.val.1.val.1, point.val.2), congrArg (fun image => image.val.1) point.property⟩
  natural _ _ := rfl

private def unpackMatching : Map (literalMatching a b indexWitness) (Total).apex.family.total :=
  (readTotal a b indexWitness).thenMap (SignatureNativeUniverseRoofs.unpack a.total b.total)

private theorem unpack_left {d : Nat} (point : (literalMatching a b indexWitness).At d) :
    (Total).left.value.apply ((unpackMatching a b indexWitness matchingWitness).apply point) = point.val.1.val.1 :=
  congrArg (fun data => data.val.1) (SignatureNativeUniverseRoofs.pack_unpack a.total b.total ((readTotal a b indexWitness).apply point))

private theorem unpack_right {d : Nat} (point : (literalMatching a b indexWitness).At d) :
    (Total).right.value.apply ((unpackMatching a b indexWitness matchingWitness).apply point) = point.val.2 :=
  congrArg (fun data => data.val.2) (SignatureNativeUniverseRoofs.pack_unpack a.total b.total ((readTotal a b indexWitness).apply point))

private theorem unpack_index {d : Nat} (point : (literalMatching a b indexWitness).At d) :
    (projection a b indexWitness matchingWitness).value.apply ((unpackMatching a b indexWitness matchingWitness).apply point) = point.val.1.val.2 := by
  let named := (unpackMatching a b indexWitness matchingWitness).apply point
  apply pairedExt a.index b.index indexWitness
  · exact (congrArg (fun arrow => arrow.value.apply named) (projection_left a b indexWitness matchingWitness)).trans
      ((congrArg X.projection.value.apply (unpack_left a b indexWitness matchingWitness point)).trans point.val.1.property.symm)
  · exact (congrArg (fun arrow => arrow.value.apply named) (projection_right a b indexWitness matchingWitness)).trans
      ((congrArg Y.projection.value.apply (unpack_right a b indexWitness matchingWitness point)).trans
        (congrArg (fun data => data.val.2) point.property))

/-- The relative matching map of the left projection pulls back the
    specified uniform lifts of the original right-hand matching map. -/
def matchingUniform : UniformFillers (over := leftMatching a b indexWitness matchingWitness) Cofibrations.original :=
  UniformFillers.retract (larger := (matchingMap b).pullbackProjection (matchingChange a b indexWitness)) {
    intoDomain := packMatching a b indexWitness matchingWitness
    backDomain := unpackMatching a b indexWitness matchingWitness
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Subtype.ext (Prod.ext (unpack_left a b indexWitness matchingWitness point)
      (unpack_index a b indexWitness matchingWitness point))
    domainCancel point := SignatureNativeUniverseRoofs.unpack_pack a.total b.total point
    baseCancel _ := rfl } (matchingWitness.pullback (matchingChange a b indexWitness))

end Matching

section Apex

private def swapMatching : Iso (leftTarget a b indexWitness) (X.projection.value.pullback (Index).left.value) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def leftTargetProjection : Map (leftTarget a b indexWitness) (Index).apex.family.total :=
  (Index).left.value.pullbackForget X.projection.value

private def targetKan : Kan Cofibrations.original (leftTargetProjection a b indexWitness) :=
  (swapMatching a b indexWitness).readKan (leftTargetProjection a b indexWitness)
    (pullbackKan X.projection.value (Index).left.value X.kan)

/-- The actual chosen relative Kan operation is the composition of the
    lifted matching operation and the reindexed source projection. -/
def projectionKan : Kan Cofibrations.original (projection a b indexWitness matchingWitness).value :=
  DependentSum.composedKan (first := leftTargetProjection a b indexWitness)
    (second := leftMatching a b indexWitness matchingWitness)
    (targetKan a b indexWitness) (matchingUniform a b indexWitness matchingWitness).kan

def model : Model B := ⟨(Index).apex, (Total).apex, projection a b indexWitness matchingWitness,
  projectionKan a b indexWitness matchingWitness⟩

def left : Arrow (model a b indexWitness matchingWitness) X :=
  ⟨(Index).left, (Total).left, projection_left a b indexWitness matchingWitness⟩

def right : Arrow (model a b indexWitness matchingWitness) Y :=
  ⟨(Index).right, (Total).right, projection_right a b indexWitness matchingWitness⟩

theorem left_marked : Marked (left a b indexWitness matchingWitness) :=
  ⟨⟨SignatureNativeUniverseRoofs.pullbackUniform a.index b.index indexWitness⟩,
    ⟨matchingUniform a b indexWitness matchingWitness⟩⟩

end Apex

section Universal

variable {probe : Model B} (p : Arrow probe X) (q : Arrow probe Y) (agrees : p.thenMap a = q.thenMap b)

def lift : Arrow probe (model a b indexWitness matchingWitness) := by
  let indexCmp := congrArg Arrow.index agrees
  let totalCmp := congrArg Arrow.total agrees
  let onIndex := (Index).lift p.index q.index indexCmp
  let onTotal := (Total).lift p.total q.total totalCmp
  refine ⟨onIndex, onTotal, ?_⟩
  apply FamilyMap.equal_of_value_eq
  intro d point
  let inputIndex := probe.projection.value.apply point
  let movedTotal := onTotal.value.apply point
  apply pairedExt a.index b.index indexWitness
  · have atIndex := congrArg (fun arrow => arrow.value.apply inputIndex) ((Index).lift_left p.index q.index indexCmp)
    have atTotal := congrArg (fun arrow => arrow.value.apply point) ((Total).lift_left p.total q.total totalCmp)
    exact atIndex.trans ((p.commutes_at point).trans ((congrArg X.projection.value.apply atTotal).symm.trans
      (congrArg (fun arrow => arrow.value.apply movedTotal) (projection_left a b indexWitness matchingWitness)).symm))
  · have atIndex := congrArg (fun arrow => arrow.value.apply inputIndex) ((Index).lift_right p.index q.index indexCmp)
    have atTotal := congrArg (fun arrow => arrow.value.apply point) ((Total).lift_right p.total q.total totalCmp)
    exact atIndex.trans ((q.commutes_at point).trans ((congrArg Y.projection.value.apply atTotal).symm.trans
      (congrArg (fun arrow => arrow.value.apply movedTotal) (projection_right a b indexWitness matchingWitness)).symm))

theorem lift_left : (lift a b indexWitness matchingWitness p q agrees).thenMap (left a b indexWitness matchingWitness) = p :=
  Arrow.ext ((Index).lift_left p.index q.index (congrArg Arrow.index agrees))
    ((Total).lift_left p.total q.total (congrArg Arrow.total agrees))

theorem lift_right : (lift a b indexWitness matchingWitness p q agrees).thenMap (right a b indexWitness matchingWitness) = q :=
  Arrow.ext ((Index).lift_right p.index q.index (congrArg Arrow.index agrees))
    ((Total).lift_right p.total q.total (congrArg Arrow.total agrees))

theorem lift_unique (other : Arrow probe (model a b indexWitness matchingWitness))
    (namedLeft : other.thenMap (left a b indexWitness matchingWitness) = p)
    (namedRight : other.thenMap (right a b indexWitness matchingWitness) = q) :
    other = lift a b indexWitness matchingWitness p q agrees :=
  Arrow.ext ((Index).unique p.index q.index (congrArg Arrow.index agrees) other.index
    (congrArg Arrow.index namedLeft) (congrArg Arrow.index namedRight))
    ((Total).unique p.total q.total (congrArg Arrow.total agrees) other.total
      (congrArg Arrow.total namedLeft) (congrArg Arrow.total namedRight))

end Universal

def chosenPullback : Pullback (D := category B) a b where
  apex := model a b indexWitness matchingWitness
  left := left a b indexWitness matchingWitness
  right := right a b indexWitness matchingWitness
  square := Arrow.ext (Index).square (Total).square
  lift := lift a b indexWitness matchingWitness
  lift_left := lift_left a b indexWitness matchingWitness
  lift_right := lift_right a b indexWitness matchingWitness
  unique := lift_unique a b indexWitness matchingWitness

def hypercovers (B : Context.{u}) : HypercoverSystem (D := category B) Marked where
  identities := Marked.identity
  composition first next := Marked.thenMap _ _ first next
  isomorphisms found := found.elim Marked.ofInverse
  baseChange a b covered :=
    let index := Classical.choice covered.1
    let fibre := Classical.choice covered.2
    ⟨chosenPullback a b index fibre, left_marked a b index fibre⟩

def roofs (X Y : Model B) := Cocycle.category (D := category B) Marked X Y

end
end NatCubical.Glue.Sections.SignatureNativeDependentSortPullbacks
