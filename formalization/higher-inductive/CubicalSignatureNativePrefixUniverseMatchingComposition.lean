import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseMatchingComposition

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow category matchingMap matchingTarget matching_reads)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u x y

noncomputable section

private def isoUniform {A D : Context.{u}} (iso : Iso A D) :
    UniformFillers (over := iso.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap D) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap D
    backBase := Map.identityMap D
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl }
    (UniformFillers.identity D Cofibrations.original)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {arity : Shape P} {X Y Z : Model arity}

/-- The literal matching map of the identity is an isomorphism. -/
def identityIso (X : Model arity) : Iso X.total (matchingTarget (Arrow.id X)) where
  forward := matchingMap (Arrow.id X)
  backward := (arity.change (C.id X.old)).pullbackProjection X.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
    (congrArg (fun move => move.apply point.val.2) (arity.change_id X.old))))

def identityUniform (X : Model arity) :
    UniformFillers (over := matchingMap (Arrow.id X)) Cofibrations.original :=
  isoUniform (identityIso X)

def identityKan (X : Model arity) : Kan Cofibrations.original (matchingMap (Arrow.id X)) :=
  (identityUniform X).kan

/-- An actual inverse on the old prefix and on the new total family
    gives an inverse on the literal relative matching request. -/
def inverseIso (f : Arrow X Y) (inverse : Inverse (E := category arity) f) :
    Iso X.total (matchingTarget f) where
  forward := matchingMap f
  backward := ((arity.change f.old).pullbackProjection Y.projection).thenMap inverse.inv.value.value
  backward_forward point :=
    congrArg (fun move : Arrow X X => move.value.value.apply point) inverse.forward_inv
  forward_backward point := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun move : Arrow Y Y => move.value.value.apply point.val.1) inverse.inv_forward
    · have oldInverse :
          (arity.change f.old).thenMap (arity.change inverse.inv.old) = Map.identityMap _ :=
        (arity.change_comp f.old inverse.inv.old).symm.trans
          ((congrArg arity.change (congrArg Arrow.old inverse.forward_inv)).trans (arity.change_id X.old))
      exact (inverse.inv.value.over point.val.1).trans
        ((congrArg (arity.change inverse.inv.old).apply point.property.symm).trans
          (congrArg (fun move => move.apply point.val.2) oldInverse))

def inverseUniform (f : Arrow X Y) (inverse : Inverse (E := category arity) f) :
    UniformFillers (over := matchingMap f) Cofibrations.original :=
  isoUniform (inverseIso f inverse)

def inverseKan (f : Arrow X Y) (inverse : Inverse (E := category arity) f) :
    Kan Cofibrations.original (matchingMap f) :=
  (inverseUniform f inverse).kan

/-- A Kan change of evaluated arity and a Kan matching map compose to the
    taken arrow on the actual total families. -/
def totalKan (f : Arrow X Y) (base : Kan Cofibrations.original (arity.change f.old))
    (matching : Kan Cofibrations.original (matchingMap f)) :
    Kan Cofibrations.original f.value.value :=
  (matching_reads f) ▸
    DependentSum.composedKan (pullbackKan (arity.change f.old) Y.projection base) matching

def totalUniform (f : Arrow X Y)
    (base : UniformFillers (over := arity.change f.old) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := f.value.value) Cofibrations.original :=
  (matching_reads f) ▸ matching.compose (base.pullback Y.projection)

variable (first : Arrow X Y) (next : Arrow Y Z)

/-- In a composite matching request, change the requested arity by the first base map. -/
def request : Map (matchingTarget (first.thenMap next)) (matchingTarget next) where
  apply point := ⟨(point.val.1, (arity.change first.old).apply point.val.2),
    (congrArg (fun move => move.apply point.val.2) (arity.change_comp first.old next.old)).symm.trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((arity.change first.old).natural point.val.2 sub))

abbrev Literal := (matchingMap next).pullback (request first next)

/-- Matching the first arrow is exactly the pullback of the second relative
    matching map over the composite request. -/
def compositionIso : Iso (matchingTarget first) (Literal first next) where
  forward := ⟨fun point =>
    ⟨(⟨(next.value.value.apply point.val.1, point.val.2),
        (congrArg (fun move => move.apply point.val.2) (arity.change_comp first.old next.old)).trans
          ((congrArg (arity.change next.old).apply point.property).trans (next.value.over point.val.1).symm)⟩,
      point.val.1), Subtype.ext (Prod.ext rfl point.property.symm)⟩,
    fun point sub => Subtype.ext
      (Prod.ext (Subtype.ext (Prod.ext (next.value.value.natural point.val.1 sub) rfl)) rfl)⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1.val.2),
    (congrArg (fun item => item.val.2) point.property).symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (congrArg (fun item => item.val.1) point.property) rfl)) rfl)

theorem composition_reads :
    ((matchingMap first).thenMap (compositionIso first next).forward).thenMap
      ((matchingMap next).pullbackProjection (request first next)) = matchingMap (first.thenMap next) :=
  rfl

/-- The matching Kan operations compose through the actual literal matching pullback. -/
def composeKan (one : Kan Cofibrations.original (matchingMap first))
    (two : Kan Cofibrations.original (matchingMap next)) :
    Kan Cofibrations.original (matchingMap (first.thenMap next)) :=
  (composition_reads first next) ▸
    DependentSum.composedKan (pullbackKan (matchingMap next) (request first next) two)
      (DependentSum.composedKan (isoUniform (compositionIso first next)).kan one)

/-- Uniform original-face lifts compose along the same geometric factorization. -/
def composeUniform (one : UniformFillers (over := matchingMap first) Cofibrations.original)
    (two : UniformFillers (over := matchingMap next) Cofibrations.original) :
    UniformFillers (over := matchingMap (first.thenMap next)) Cofibrations.original :=
  (composition_reads first next) ▸
    (one.compose (isoUniform (compositionIso first next))).compose (two.pullback (request first next))

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseMatchingComposition
