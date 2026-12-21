import CubicalSignatureNativeRoofBoundaryAnchor
import CubicalSignatureNativePointwiseKanPullback
import CubicalSignatureNativeJointPairKanPreservation

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredProfileKan

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (pairChange pairChange_preserves)
open SignatureNativeRoofExteriorProfiles (category index kan)
open SignatureNativeJointPairKanPreservation (combined)
open SignatureNativePointwiseKanPullback (over firstLeg nextLeg)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R A : (category arity cell X Y).Obj}
  (edge : (category arity cell X Y).Hom R A)

abbrev changeProfile := pairChange arity cell R A edge
abbrev anchorProfile := combined A.left.display.value A.right.display.value

variable (left : A.left.display.value.Preserves A.apex.family.kan X.family.kan)
  (right : A.right.display.value.Preserves A.apex.family.kan Y.family.kan)

/-- Choose composition on the anchored profile by its two actual
    coordinates. The anchor's map to the shared exterior pair need
    only preserve the chosen operations. -/
def chosen : Kan Cofibrations.original (over (changeProfile arity cell edge) (anchorProfile (A := A))) :=
  SignatureNativePointwiseKanPullback.chosen (changeProfile arity cell edge) (anchorProfile (A := A))
    (kan arity cell R) A.apex.family.kan (kan arity cell A) (pairChange_preserves arity cell R A edge)
    (SignatureNativeJointPairKanPreservation.preserves A.left.display.value A.right.display.value A.apex.family.kan
      X.family.kan Y.family.kan left right)

theorem keepsProfile : (firstLeg (changeProfile arity cell edge) (anchorProfile (A := A))).Preserves
    (chosen arity cell edge left right) (kan arity cell R) := fun _ _ => rfl

theorem keepsAnchor : (nextLeg (changeProfile arity cell edge) (anchorProfile (A := A))).Preserves
    (chosen arity cell edge left right) A.apex.family.kan := fun _ _ => rfl

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredProfileKan
