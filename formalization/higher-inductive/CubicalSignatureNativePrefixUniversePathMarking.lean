import CubicalSignatureNativePrefixUniversePaths
import CubicalSignatureNativePrefixExternalBindings

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {X Y : Model S} (f : Arrow X Y)

private abbrev baseChange := S.change (P f.old).left
private abbrev sourceReindexIso :=
  SignatureNativePrefixExternalBindings.reindexIso X.family (baseChange f)

private def swapMatching :
    Iso (X.projection.pullback (baseChange f)) (matchingTarget (left f)) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Matching the inherited arity and the old source point gives the original
    reindexed source family. -/
def leftMatchingIso : Iso (sourceFamily f).family.total (matchingTarget (left f)) where
  forward := (sourceReindexIso f).backward.thenMap (swapMatching f).forward
  backward := (swapMatching f).backward.thenMap (sourceReindexIso f).forward
  backward_forward point := (sourceReindexIso f).forward_backward point
  forward_backward point :=
    congrArg (swapMatching f).forward.apply
      ((sourceReindexIso f).backward_forward ((swapMatching f).backward.apply point))

private def liftedApexIso : Iso (apex f).total (lifted f).family.total where
  forward := ((sourceFamily f).family.sigmaNested (lifted f).family).value
  backward := ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def liftedUniform :
    UniformFillers (over := (lifted f).family.projection) Cofibrations.original :=
  SignatureNativeMovingLowerPaths.firstUniform (line f) Y.family _
    (Map.equal_of_apply_eq fun _ => rfl)

/-- The actual left leg is uniformly marked relative to the inherited arity
    map. Its missing datum is exactly one whole lift with prescribed lower end. -/
def leftUniform : UniformFillers (over := matchingMap (left f)) Cofibrations.original :=
  UniformFillers.retract (larger := (lifted f).family.projection) {
    intoDomain := (liftedApexIso f).forward
    backDomain := (liftedApexIso f).backward
    intoBase := (leftMatchingIso f).backward
    backBase := (leftMatchingIso f).forward
    intoSquare point :=
      ((leftMatchingIso f).backward_forward ((liftedApexIso f).forward.apply point).1).symm
    backSquare _ := rfl
    domainCancel := (liftedApexIso f).backward_forward
    baseCancel := (leftMatchingIso f).forward_backward }
    (liftedUniform f)

private abbrev Upper := (line f).endType Y.family true
private abbrev RightTarget := matchingTarget (right f)
private abbrev arityRead :=
  (S.change (P f.old).right).pullbackForget Y.projection

private theorem upper_base :
    (line f).endMap true = (sourceFamily f).family.projection.thenMap (S.change (P f.old).right) :=
  congrArg (sourceFamily f).family.projection.thenMap (S.motion_upper f.old)

private def dropSite : Map (Upper f).family.total (RightTarget f) where
  apply point :=
    ⟨(((line f).endInclude Y.family true).value.apply point, (sourceFamily f).family.projection.apply point.1),
      ((congrArg (fun map => map.apply point.1) (upper_base f)).symm.trans
        (((line f).endInclude Y.family true).over point).symm)⟩
  natural point sub := Subtype.ext (Prod.ext (((line f).endInclude Y.family true).value.natural point sub) rfl)

private abbrev UpperLiteral := (sourceFamily f).family.projection.pullback (arityRead f)

private def packUpper : Map (Upper f).family.total (UpperLiteral f) where
  apply point := ⟨((dropSite f).apply point, point.1), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((dropSite f).natural point sub) rfl)

private def sitePart : Map (UpperLiteral f) (sourceFamily f).family.total :=
  (sourceFamily f).family.projection.pullbackForget (arityRead f)

private def chosenPart : Map (UpperLiteral f) Y.total :=
  ((sourceFamily f).family.projection.pullbackProjection (arityRead f)).thenMap
    ((S.change (P f.old).right).pullbackProjection Y.projection)

private theorem request_fits {d : Nat} (point : (UpperLiteral f).At d) :
    Y.projection.apply ((chosenPart f).apply point) = ((line f).endMap true).apply ((sitePart f).apply point) :=
  point.val.1.property.symm.trans
    ((congrArg (S.change (P f.old).right).apply point.property.symm).trans
      (congrArg (fun map => map.apply point.val.2) (upper_base f)).symm)

private def unpackUpper : Map (UpperLiteral f) (Upper f).family.total :=
  liftMap ((line f).endLift Y.family true) (sitePart f) (chosenPart f) (request_fits f)

private theorem unpackUpper_site {d : Nat} (point : (UpperLiteral f).At d) :
    ((unpackUpper f).apply point).1 = point.val.2 :=
  ((line f).endLift Y.family true).lift_parameter _ _ (request_fits f point)

private theorem unpackUpper_read {d : Nat} (point : (UpperLiteral f).At d) :
    ((line f).endInclude Y.family true).value.apply ((unpackUpper f).apply point) = point.val.1.val.1 :=
  ((line f).endLift Y.family true).lift_value _ _ (request_fits f point)

/-- Forgetting the old lower member is a literal base change of its displayed projection. -/
def rightTargetIso : Iso (Upper f).family.total (UpperLiteral f) where
  forward := packUpper f
  backward := unpackUpper f
  backward_forward point := ((line f).endLift Y.family true).ext
    (unpackUpper_site f ((packUpper f).apply point)) (unpackUpper_read f ((packUpper f).apply point))
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (unpackUpper_read f point)
      ((congrArg (sourceFamily f).family.projection.apply (unpackUpper_site f point)).trans point.property)))
    (unpackUpper_site f point))

private theorem upper_over :
    (rightTargetIso f).over (dropSite f) = (sourceFamily f).family.projection.pullbackProjection (arityRead f) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun (pair : (UpperLiteral f).At _) => pair.val.1) ((rightTargetIso f).forward_backward point)

private def upperKan : Kan Cofibrations.original (dropSite f) :=
  (rightTargetIso f).readKan (dropSite f)
    ((upper_over f).symm ▸ pullbackKan (sourceFamily f).family.projection (arityRead f) (sourceFamily f).kan)

private def selectedUpper : Map (lifted f).family.total (Upper f).family.total :=
  (SignatureNativeMovingLowerPaths.last (line f) Y.family _
    (Map.equal_of_apply_eq fun _ => rfl)).value

private def selectKan : Kan Cofibrations.original (selectedUpper f) :=
  SignatureNativeMovingLowerPaths.lastKan (line f) Y.family _ (Map.equal_of_apply_eq fun _ => rfl)

private theorem right_named :
    (liftedApexIso f).over (matchingMap (right f)) = (selectedUpper f).thenMap (dropSite f) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The actual upper leg is a fibration for the newly declared sort's relative matching test. -/
def rightKan : Kan Cofibrations.original (matchingMap (right f)) :=
  (liftedApexIso f).readKan (matchingMap (right f)) ((right_named f).symm ▸
    DependentSum.composedKan (upperKan f) (selectKan f))

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePaths
