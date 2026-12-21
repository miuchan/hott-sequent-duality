import CubicalSignatureNativeTorusCommonInitialModel
import CubicalSignatureNativeSmallAttachmentEvaluationInverse
import CubicalSignatureNativeSmallAttachmentChangeEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeTorusShapeEquivalences

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeRawTorusProduct (Torus)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusCommonInitialModel (Common original globular originalLifts globularLifts commonSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

/-- A shapewise left lifting map induces inverse equivalences of the
    actual ordinary marked model localizations. -/
def change {A D : Context.{u}} (map : Map A D) (small : Small.{u} D)
    (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) map)) :
    LocalizedEquivalence.Data (Localized (attachment arity A)) (Localized (attachment arity D)) :=
  SignatureNativeSmallAttachmentChangeEquivalence.equivalence arity map base small lifts
    (fun Y => SignatureNativeSmallAttachmentEvaluationInverse.invert arity map base small Y (lifts Y.old))

/-- The original four-faced torus is equivalent, after ordinary marked
    localization, to the model category of the common two-sweep shape. -/
def originalEquivalence : LocalizedEquivalence.Data (Localized (attachment arity Torus.{u}))
    (Localized (attachment arity Common.{u})) :=
  change arity base original commonSmall (fun X => originalLifts (arity.space X))

/-- The recorded globular relation is equivalent to the same common
    model category, keeping both complete composition horns. -/
def globularEquivalence : LocalizedEquivalence.Data (Localized (attachment arity Globular.{u}))
    (Localized (attachment arity Common.{u})) :=
  change arity base globular commonSmall (fun X => globularLifts (arity.space X))

end
end NatCubical.Glue.Sections.SignatureNativeTorusShapeEquivalences
