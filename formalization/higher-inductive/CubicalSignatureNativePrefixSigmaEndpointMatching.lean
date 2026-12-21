import CubicalSignatureNativePrefixSigmaEndpoints
import CubicalSignatureNativePrefixUniverseMatchingComposition

namespace NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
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
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {S : Shape paths} (first : Endpoint S) (second : Over first) {X Y : C.Obj} (f : C.Hom X Y)

abbrev upperTarget := (first.change f).value.pullback (second.family Y).family.projection

/-- The relative matching map of the second component, over the actual
    total space of the first component. -/
def upperMatching : Map (second.family X).family.total (upperTarget first second f) where
  apply point := ⟨((second.change f).value.apply point, (second.family X).family.projection.apply point),
    ((second.change f).over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((second.change f).value.natural point sub)
    ((second.family X).family.projection.natural point sub))

private abbrev lowerArrow := interpretedArrow first f
private abbrev pairArrow := interpretedArrow (sigma first second) f

/-- A pair-matching request forgets its actual second component. -/
def lowerRequest : Map (matchingTarget (pairArrow first second f)) (matchingTarget (lowerArrow first f)) where
  apply point := ⟨((second.family Y).family.projection.apply
    ((unpack (first.family Y) (second.family Y)).apply point.val.1), point.val.2), point.property⟩
  natural _ _ := rfl

abbrev literal := (matchingMap (lowerArrow first f)).pullback (lowerRequest first second f)

private def enter : Map (upperTarget first second f) (literal first second f) where
  apply point :=
    ⟨(⟨((pack (first.family Y) (second.family Y)).apply point.val.1,
        (first.family X).family.projection.apply point.val.2),
        ((first.change f).over point.val.2).symm.trans
          (congrArg (first.family Y).family.projection.apply point.property)⟩,
      point.val.2), Subtype.ext (Prod.ext point.property rfl)⟩
  natural _ _ := rfl

private def leave : Map (literal first second f) (upperTarget first second f) where
  apply point := ⟨((unpack (first.family Y) (second.family Y)).apply point.val.1.val.1, point.val.2),
    congrArg (fun request => request.val.1) point.property⟩
  natural _ _ := rfl

/-- Filling the first component of the summed request leaves exactly the
    original relative request for the second component. -/
def matchingIso : Iso (upperTarget first second f) (literal first second f) where
  forward := enter first second f
  backward := leave first second f
  backward_forward _ := rfl
  forward_backward agent :=
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (congrArg (fun request => request.val.2) agent.property))) rfl)

private abbrev coordinates (T : C.Obj) : Iso ((sigma first second).family T).family.total (second.family T).family.total :=
  ⟨unpack (first.family T) (second.family T), pack (first.family T) (second.family T),
    pack_unpack _ _, unpack_pack _ _⟩

theorem matching_factor :
    ((((unpack (first.family X) (second.family X)).thenMap (upperMatching first second f)).thenMap
      (matchingIso first second f).forward).thenMap
      ((matchingMap (lowerArrow first f)).pullbackProjection (lowerRequest first second f))) =
        matchingMap (pairArrow first second f) := rfl

/-- Uniform relative lifts for both actual components give uniform
    relative lifts for the chosen displayed sum. -/
def matchingUniform
    (lower : UniformFillers (over := matchingMap (lowerArrow first f)) Cofibrations.original)
    (upper : UniformFillers (over := upperMatching first second f) Cofibrations.original) :
    UniformFillers (over := matchingMap (pairArrow first second f)) Cofibrations.original :=
  matching_factor first second f ▸
    (((isoUniform (coordinates first second X)).compose upper).compose
      (isoUniform (matchingIso first second f))).compose (lower.pullback (lowerRequest first second f))

/-- The same pullback factorization composes chosen relative Kan operations. -/
def matchingKan (lower : Kan Cofibrations.original (matchingMap (lowerArrow first f)))
    (upper : Kan Cofibrations.original (upperMatching first second f)) :
    Kan Cofibrations.original (matchingMap (pairArrow first second f)) :=
  matching_factor first second f ▸
    DependentSum.composedKan (pullbackKan (matchingMap (lowerArrow first f)) (lowerRequest first second f) lower)
      (DependentSum.composedKan (isoUniform (matchingIso first second f)).kan
        (DependentSum.composedKan upper (isoUniform (coordinates first second X)).kan))

end
end NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints
