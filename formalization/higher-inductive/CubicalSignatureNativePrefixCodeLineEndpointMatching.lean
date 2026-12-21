import CubicalSignatureNativePrefixCodeLineEndpointSubstitution
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointMatching

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (E : Endpoint D) (site : Morphism A D) {X Y : C.Obj} (f : C.Hom X Y)

abbrev original := interpretedArrow E f
abbrev substituted := interpretedArrow (reindex E site) f

/-- Retag a matching request by its actual substituted arity and target read. -/
def request : Map (matchingTarget (substituted E site f)) (matchingTarget (original E f)) where
  apply point := ⟨((includeFamily E site Y).value.apply point.val.1, (site.map X).apply point.val.2),
    (congrArg (fun move => move.apply point.val.2) (site.natural f)).trans
      ((congrArg (site.map Y).apply point.property).trans ((includeFamily E site Y).over point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((includeFamily E site Y).value.natural point.val.1 sub)
    ((site.map X).natural point.val.2 sub))

abbrev Literal := (matchingMap (original E f)).pullback (request E site f)

private def pack : Map ((reindex E site).family X).family.total (Literal E site f) where
  apply point := ⟨((matchingMap (substituted E site f)).apply point, (includeFamily E site X).value.apply point),
    Subtype.ext (Prod.ext (congrArg (fun move => move.apply point) (change_reads E site f).symm)
      ((includeFamily E site X).over point))⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingMap (substituted E site f)).natural point sub)
    ((includeFamily E site X).value.natural point sub))

private def index : Map (Literal E site f) (A.space X) :=
  ⟨fun point => point.val.1.val.2, fun _ _ => rfl⟩

private abbrev member := (matchingMap (original E f)).pullbackForget (request E site f)

private theorem fits {d : Nat} (point : (Literal E site f).At d) :
    (E.family X).family.projection.apply ((member E site f).apply point) =
      (site.map X).apply ((index E site f).apply point) :=
  congrArg (fun input => input.val.2) point.property

private abbrev lifts (X : C.Obj) := (E.family X).family.reindexLift (site.map X)

private def unpack : Map (Literal E site f) ((reindex E site).family X).family.total :=
  liftMap (lifts E site X) (index E site f) (member E site f) (fits E site f)

private theorem unpack_index {d : Nat} (point : (Literal E site f).At d) :
    ((unpack E site f).apply point).1 = point.val.1.val.2 :=
  (lifts E site X).lift_parameter _ _ (fits E site f point)

private theorem unpack_member {d : Nat} (point : (Literal E site f).At d) :
    (includeFamily E site X).value.apply ((unpack E site f).apply point) = point.val.2 :=
  (lifts E site X).lift_value _ _ (fits E site f point)

private theorem unpack_request {d : Nat} (point : (Literal E site f).At d) :
    (matchingMap (substituted E site f)).apply ((unpack E site f).apply point) = point.val.1 := by
  refine Subtype.ext (Prod.ext ?_ (unpack_index E site f point))
  apply (lifts E site Y).ext
  · exact (((reindex E site).change f).over ((unpack E site f).apply point)).trans
      ((congrArg (A.change f).apply (unpack_index E site f point)).trans point.val.1.property)
  · exact (congrArg (fun move => move.apply ((unpack E site f).apply point)) (change_reads E site f)).trans
      ((congrArg (E.change f).value.apply (unpack_member E site f point)).trans
        (congrArg (fun value => value.val.1) point.property))

/-- The relative matching map of a substituted endpoint is the literal
    presheaf pullback of the original relative matching map. -/
def matchingIso : Iso ((reindex E site).family X).family.total (Literal E site f) where
  forward := pack E site f
  backward := unpack E site f
  backward_forward point := (lifts E site X).ext (unpack_index E site f ((pack E site f).apply point))
    (unpack_member E site f ((pack E site f).apply point))
  forward_backward point := Subtype.ext (Prod.ext (unpack_request E site f point) (unpack_member E site f point))

theorem matchingIso_over :
    (matchingIso E site f).forward.thenMap ((matchingMap (original E f)).pullbackProjection (request E site f)) =
      matchingMap (substituted E site f) := rfl

/-- The pullback description transports the original relative uniform lifts. -/
def uniform (chosen : UniformFillers (over := matchingMap (original E f)) Cofibrations.original) :
    UniformFillers (over := matchingMap (substituted E site f)) Cofibrations.original :=
  UniformFillers.retract (larger := (matchingMap (original E f)).pullbackProjection (request E site f)) {
    intoDomain := (matchingIso E site f).forward
    backDomain := (matchingIso E site f).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := unpack_request E site f
    domainCancel := (matchingIso E site f).backward_forward
    baseCancel _ := rfl }
    (chosen.pullback (request E site f))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointMatching
