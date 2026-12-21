import CubicalSignatureNativeUniverseRoofs

namespace NatCubical.Glue.Sections.SignatureNativeDependentSorts

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)

universe u

noncomputable section

/-- A varying index and a small fibrant total sort with its actual relative composition. -/
structure Model (B : Context.{u}) where
  index : SignatureNativeUniverseRoofs.Model B
  total : SignatureNativeUniverseRoofs.Model B
  projection : SignatureNativeUniverseRoofs.Arrow total index
  kan : Kan Cofibrations.original projection.value

variable {B : Context.{u}} {X Y Z : Model B}

/-- A strict map preserves the projection to the actual index. -/
structure Arrow (source target : Model B) where
  index : SignatureNativeUniverseRoofs.Arrow source.index target.index
  total : SignatureNativeUniverseRoofs.Arrow source.total target.total
  commutes : source.projection.thenFamily index = total.thenFamily target.projection

namespace Arrow

theorem ext {first next : Arrow X Y} (index : first.index = next.index) (total : first.total = next.total) :
    first = next := by
  cases first
  cases next
  cases index
  cases total
  rfl

theorem commutes_at (move : Arrow X Y) {d : Nat} (point : X.total.family.total.At d) :
    move.index.value.apply (X.projection.value.apply point) =
      Y.projection.value.apply (move.total.value.apply point) :=
  congrArg (fun arrow => arrow.value.apply point) move.commutes

def id (model : Model B) : Arrow model model :=
  ⟨FamilyMap.identityFamily model.index.family.projection, FamilyMap.identityFamily model.total.family.projection,
    FamilyMap.equal_of_value_eq fun _ => rfl⟩

def thenMap (one : Arrow X Y) (two : Arrow Y Z) : Arrow X Z :=
  ⟨one.index.thenFamily two.index, one.total.thenFamily two.total,
    FamilyMap.equal_of_value_eq fun point =>
      (congrArg two.index.value.apply (one.commutes_at point)).trans
        (two.commutes_at (one.total.value.apply point))⟩

end Arrow

def category (B : Context.{u}) : SortCategory where
  Obj := Model B
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl) (FamilyMap.equal_of_value_eq fun _ => rfl)
  then_id _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl) (FamilyMap.equal_of_value_eq fun _ => rfl)
  assoc _ _ _ := Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl) (FamilyMap.equal_of_value_eq fun _ => rfl)

def indexFunctor (B : Context.{u}) : Functor (category B) (SignatureNativeUniverseRoofs.category B) where
  obj model := model.index
  map arrow := arrow.index
  map_id _ := rfl
  map_comp _ _ := rfl

def totalFunctor (B : Context.{u}) : Functor (category B) (SignatureNativeUniverseRoofs.category B) where
  obj model := model.total
  map arrow := arrow.total
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev matchingTarget (move : Arrow X Y) := move.index.value.pullback Y.projection.value

def matchingMap (move : Arrow X Y) : Map X.total.family.total (matchingTarget move) where
  apply point := ⟨(move.total.value.apply point, X.projection.value.apply point), move.commutes_at point⟩
  natural point sub := Subtype.ext (Prod.ext (move.total.value.natural point sub) (X.projection.value.natural point sub))

private abbrev HasUniform {U V : Context.{u}} (move : Map U V) :=
  UniformFillers (over := move) Cofibrations.original

/-- The mark checks the base and the relative matching map of the sort. -/
def Marked (move : Arrow X Y) : Prop :=
  SignatureNativeUniverseRoofs.Marked move.index ∧ Nonempty (HasUniform (matchingMap move))

theorem Marked.total {move : Arrow X Y} (covered : Marked move) : SignatureNativeUniverseRoofs.Marked move.total := by
  obtain ⟨⟨index⟩, ⟨matching⟩⟩ := covered
  exact ⟨matching.compose (index.pullback Y.projection.value)⟩

section Composition

variable (one : Arrow X Y) (two : Arrow Y Z)

def matchingChange : Map (matchingTarget (one.thenMap two)) (matchingTarget two) where
  apply point := ⟨(point.val.1, one.index.value.apply point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl (one.index.value.natural point.val.2 sub))

private abbrev compositePullback := (matchingMap two).pullback (matchingChange one two)

private def packMatching : Map (matchingTarget one) (compositePullback one two) where
  apply point :=
    ⟨(⟨(two.total.value.apply point.val.1, point.val.2),
        (congrArg two.index.value.apply point.property).trans (two.commutes_at point.val.1)⟩, point.val.1),
      Subtype.ext (Prod.ext rfl point.property.symm)⟩
  natural point sub := Subtype.ext
    (Prod.ext (Subtype.ext (Prod.ext (two.total.value.natural point.val.1 sub) rfl)) rfl)

private def unpackMatching : Map (compositePullback one two) (matchingTarget one) where
  apply point := ⟨(point.val.2, point.val.1.val.2), (congrArg (fun item => item.val.2) point.property).symm⟩
  natural _ _ := rfl

private def packMatchingUniform : HasUniform (packMatching one two) := by
  refine UniformFillers.retract (larger := Map.identityMap (compositePullback one two)) ?_
    (UniformFillers.identity _ _)
  exact {
    intoDomain := packMatching one two
    backDomain := unpackMatching one two
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext (congrArg (fun item => item.val.1) point.property) rfl)) rfl)
    domainCancel := fun point => Subtype.ext rfl
    baseCancel := fun _ => rfl }

private theorem matchingCompose_reads :
    ((matchingMap one).thenMap (packMatching one two)).thenMap
      ((matchingMap two).pullbackProjection (matchingChange one two)) = matchingMap (one.thenMap two) :=
  Map.equal_of_apply_eq fun _ => rfl

def matchingCompose (first : HasUniform (matchingMap one)) (next : HasUniform (matchingMap two)) :
    HasUniform (matchingMap (one.thenMap two)) :=
  (matchingCompose_reads one two) ▸
    (first.compose (packMatchingUniform one two)).compose (next.pullback (matchingChange one two))

/-- The same literal matching comparison composes relative Kan maps. -/
def matchingComposeKan (first : Kan Cofibrations.original (matchingMap one))
    (next : Kan Cofibrations.original (matchingMap two)) :
    Kan Cofibrations.original (matchingMap (one.thenMap two)) :=
  (matchingCompose_reads one two) ▸
    DependentSum.composedKan (pullbackKan (matchingMap two) (matchingChange one two) next)
      (DependentSum.composedKan (packMatchingUniform one two).kan first)

theorem Marked.thenMap (first : Marked one) (next : Marked two) : Marked (one.thenMap two) := by
  obtain ⟨indexFirst, ⟨sortFirst⟩⟩ := first
  obtain ⟨indexNext, ⟨sortNext⟩⟩ := next
  exact ⟨indexFirst.thenMap indexNext, ⟨matchingCompose one two sortFirst sortNext⟩⟩

end Composition

theorem Marked.ofInverse {arrow : Arrow X Y} (inverse : Inverse (E := category B) arrow) : Marked arrow := by
  let indexInverse : Inverse (E := SignatureNativeUniverseRoofs.category B) arrow.index :=
    ⟨inverse.inv.index, congrArg Arrow.index inverse.forward_inv, congrArg Arrow.index inverse.inv_forward⟩
  let backward : Map (matchingTarget arrow) X.total.family.total :=
    ((arrow.index.value).pullbackProjection Y.projection.value).thenMap inverse.inv.total.value
  refine ⟨SignatureNativeUniverseRoofs.Marked.ofInverse indexInverse,
    ⟨UniformFillers.retract (larger := Map.identityMap (matchingTarget arrow)) ?_ (UniformFillers.identity _ _)⟩⟩
  refine {
    intoDomain := matchingMap arrow
    backDomain := backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := ?_
    domainCancel := fun point => congrArg (fun move : Arrow X X => move.total.value.apply point) inverse.forward_inv
    baseCancel := fun _ => rfl }
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun move : Arrow Y Y => move.total.value.apply point.val.1) inverse.inv_forward
  · exact (inverse.inv.commutes_at point.val.1).symm.trans
      ((congrArg inverse.inv.index.value.apply point.property.symm).trans
        (congrArg (fun move : Arrow X X => move.index.value.apply point.val.2) inverse.forward_inv))

theorem Marked.identity (model : Model B) : Marked (Arrow.id model) :=
  Marked.ofInverse ⟨Arrow.id model, (category B).id_then _, (category B).id_then _⟩

end
end NatCubical.Glue.Sections.SignatureNativeDependentSorts
