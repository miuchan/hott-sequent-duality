import CubicalSignatureNativeSmallAttachmentCotensorMaps
import CubicalSignatureNativeSmallAttachmentHomotopy
import CubicalSignatureNativeUniverseCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps FixesAttachment equal_of_relative)
open SignatureNativeUniverseCotensors (cotensor constantFamily)
open SignatureNativeUniverseCotensorContraction (origin atOrigin constantArrow deformation deformationCube
  deformation_lower deformation_upper deformationCube_fixed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached) (rank : Nat)

private abbrev power := model attached X rank
private abbrev ident := P.models.id X.old

/-- The origin contraction is a line over the earlier identity arrow. -/
def line : RelativeMapHomotopy ((power attached X rank).project.thenMap (arity.change (ident attached X)))
    (power attached X rank).project where
  line := (deformation X.family rank).line
  lineAt point := ((deformation X.family rank).lineAt point).trans
    (congrArg (fun map => (arity.space X.old).restrict (map.apply ((power attached X rank).project.apply point))
      CubeSub.weaken) (arity.change_id X.old).symm)
  natural := (deformation X.family rank).natural

/-- The contraction holds the whole constant attachment throughout. -/
theorem line_fixes : FixesAttachment attached (power attached X rank) (source := power attached X rank) (ident attached X) (line attached X rank) := by
  intro d probe
  let point := X.name.value.apply probe
  let instant : (representable 1).At (d+1) := Quot.mk _ (fun _ => .literal 0 true)
  have stationary := congrArg
    (fun (move : SignatureNativeUniverseEnrichedRoofs.Cube X.family (cotensor X.family rank) 1) =>
      move.value.apply (X.total.restrict point CubeSub.weaken, instant)) (deformationCube_fixed X.family rank)
  change (deformationCube X.family rank).value.apply
    ((constantFamily X.family rank).value.apply (X.total.restrict point CubeSub.weaken), instant) =
      (constantFamily X.family rank).value.apply (X.total.restrict point CubeSub.weaken) at stationary
  rw [← (constantFamily X.family rank).value.natural] at stationary
  exact stationary.trans (congrArg (fun move : Map (attached.total X.old) (attached.total X.old) =>
    (power attached X rank).total.restrict ((power attached X rank).name.value.apply (move.apply probe)) CubeSub.weaken)
    (attached.map_id X.old).symm)

theorem line_lower : ((line attached X rank).atEnd false).value =
    ((evaluate attached X (origin rank)).thenDo (constant attached X rank)).value :=
  congrArg FamilyMap.value (deformation_lower X.family rank)

theorem line_upper : ((line attached X rank).atEnd true).value = (Arrow.id (power attached X rank)).value :=
  congrArg FamilyMap.value (deformation_upper X.family rank)

/-- The constant arrow and origin evaluation are inverse in the
    ordinary localization at the original attachment marks. -/
def constantInverse : Inverse (E := Localized attached) ((includeMaps attached).map (constant attached X rank)) where
  inv := (includeMaps attached).map (evaluate attached X (origin rank))
  forward_inv := ((includeMaps attached).map_comp _ _).symm.trans
    ((congrArg (includeMaps attached).map (constant_evaluate attached X (origin rank))).trans
      ((includeMaps attached).map_id X))
  inv_forward := ((includeMaps attached).map_comp _ _).symm.trans
    ((equal_of_relative attached (power attached X rank) (source := power attached X rank) (ident attached X) (line attached X rank)
      (line_fixes attached X rank) _ _ (P.models.id_then _) rfl (line_lower attached X rank) (line_upper attached X rank)).trans
        ((includeMaps attached).map_id (power attached X rank)))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
