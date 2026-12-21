import CubicalSignatureNativePrefixGuardedEndpointRoofChoices
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeEndpointNamedJointKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof JointTarget jointMap)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds relativeEndsKan pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} (f : old.models.Hom source.old target.old)

private abbrev diagram := old.paths f
private abbrev U := (entry.family (diagram f).apex).family.total
private abbrev V (_f : old.models.Hom source.old target.old) := (entry.family target.old).family.total
private abbrev projection (_f : old.models.Hom source.old target.old) := (entry.family target.old).family.projection

variable (source target)

def pathRoof : EarlierRoof source target :=
  ⟨(diagram f).apex, (diagram f).left, (diagram f).right, old.leftMarked f⟩

private abbrev J := JointTarget source target (pathRoof source target f)

private theorem leftOver {d : Nat} (point : (J source target f).At d) :
    (projection f).apply ((entry.change f).value.apply point.val.1.val.1) =
      (D.space target.old).restrict ((D.motion f).apply point.val.1.val.2) (CubeSub.close false) :=
  ((entry.change f).over point.val.1.val.1).trans
    ((congrArg (D.change f).apply point.val.1.property.symm).trans
      (congrArg (fun map => map.apply point.val.1.val.2) (D.motion_lower f)).symm)

private theorem rightOver {d : Nat} (point : (J source target f).At d) :
    (projection f).apply point.val.2.val.1 =
      (D.space target.old).restrict ((D.motion f).apply point.val.1.val.2) (CubeSub.close true) :=
  point.val.2.property.symm.trans ((congrArg (D.change (diagram f).right).apply point.property).trans
    (congrArg (fun map => map.apply point.val.1.val.2) (D.motion_upper f)).symm)

private def request : Map (J source target f) (relativeEnds (projection f)) where
  apply point := ⟨(D.motion f).apply point.val.1.val.2,
    fun side => if side then point.val.2.val.1 else (entry.change f).value.apply point.val.1.val.1,
    fun side => by
      cases side with
      | false => exact leftOver source target f point
      | true => exact rightOver source target f point⟩
  natural point sub := RelativeEnds.ext (projection f) ((D.motion f).natural point.val.1.val.2 sub)
    (funext fun side => by
      cases side with
      | false => exact (entry.change f).value.natural point.val.1.val.1 sub
      | true => rfl)

abbrev Literal := (relativeEndsMap (projection f)).pullback (request source target f)

private theorem readsRequest : (motion.value f).thenMap (relativeEndsMap (projection f)) =
    (jointMap source target (pathRoof source target f)).thenMap (request source target f) := by
  apply Map.equal_of_apply_eq
  intro d value
  apply RelativeEnds.ext (projection f)
  · exact congrArg (fun map => map.apply value) (motion.projects f)
  · funext side
    cases side with
    | false => exact congrArg (fun map => map.apply value) (motion.lower f)
    | true => exact congrArg (fun map => map.apply value) (motion.upper f)

private def pack : Map (U f) (Literal source target f) where
  apply point := ⟨((jointMap source target (pathRoof source target f)).apply point, (motion.value f).apply point),
    (congrArg (fun map => map.apply point) (readsRequest source target f))⟩
  natural point sub := Subtype.ext (Prod.ext
    ((jointMap source target (pathRoof source target f)).natural point sub) ((motion.value f).natural point sub))

private def nameRequest : Request entry f (Literal source target f) where
  base := ⟨fun point => point.val.1.val.1.val.2, fun _ _ => rfl⟩
  cap := ⟨fun point => point.val.1.val.1.val.1, fun _ _ => rfl⟩
  full := ⟨fun point => point.val.2, fun _ _ => rfl⟩
  cap_over := Map.equal_of_apply_eq fun point => point.val.1.val.1.property.symm
  full_over := Map.equal_of_apply_eq fun point => congrArg RelativeEnds.named point.property
  starts := Map.equal_of_apply_eq fun point => congrArg (fun ends => ends.point false) point.property

variable (names : Naming entry motion)

private def unpack : Map (Literal source target f) (U f) := names.value f (nameRequest source target f)

private theorem unpack_joint : (unpack source target f names).thenMap
    (jointMap source target (pathRoof source target f)) = (relativeEndsMap (projection f)).pullbackProjection (request source target f) := by
  apply Map.equal_of_apply_eq
  intro d point
  let asks := nameRequest source target f
  have named := congrArg (fun map => map.apply point) (names.atBase f asks)
  have low := congrArg (fun map => map.apply point) (names.atCap f asks)
  have high : (entry.change (diagram f).right).value.apply ((unpack source target f names).apply point) = point.val.1.val.2.val.1 :=
    (congrArg (fun map => map.apply ((unpack source target f names).apply point)) (motion.upper f)).symm.trans
      ((congrArg (endpoint (V f) true).apply (congrArg (fun map => map.apply point) (names.atFull f asks))).trans
        (congrArg (fun ends => ends.point true) point.property))
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext low named))
    (Subtype.ext (Prod.ext high (named.trans point.val.1.property.symm))))

private theorem unpack_pack (point : (U f).At d) :
    (unpack source target f names).apply ((pack source target f).apply point) = point := by
  apply names.ext f
  · exact congrArg (fun map => map.apply ((pack source target f).apply point)) (names.atBase f (nameRequest source target f))
  · exact congrArg (fun map => map.apply ((pack source target f).apply point)) (names.atCap f (nameRequest source target f))
  · exact congrArg (fun map => map.apply ((pack source target f).apply point)) (names.atFull f (nameRequest source target f))

/-- Naming identifies the actual joint map with a pullback of the
    native relative endpoints fibration. It is independent of the
    constructor values or the size of their fibres. -/
def chart : Iso (U f) (Literal source target f) where
  forward := pack source target f
  backward := unpack source target f names
  backward_forward := unpack_pack source target f names
  forward_backward point := Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) (unpack_joint source target f names))
    (congrArg (fun map => map.apply point) (names.atFull f (nameRequest source target f))))

def jointKan : Kan Cofibrations.original (jointMap source target (pathRoof source target f)) := by
  let iso := chart source target f names
  have over : iso.over (jointMap source target (pathRoof source target f)) =
      (relativeEndsMap (projection f)).pullbackProjection (request source target f) := unpack_joint source target f names
  exact iso.readKan _ (over.symm ▸ pullbackKan _ _ (relativeEndsKan (projection f) (entry.family target.old).kan))

end
end NatCubical.Glue.Sections.SignatureNativeEndpointNamedJointKan
