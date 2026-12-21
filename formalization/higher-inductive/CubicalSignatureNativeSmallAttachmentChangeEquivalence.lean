import CubicalSignatureNativeSmallAttachmentExtensionUnit
import CubicalSignatureNativeSmallAttachmentMarkedLift
import CubicalSignatureNativeSmallAttachmentInitiality
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentChangeEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictArrow restrict localized)
open SignatureNativeSmallAttachmentModels (Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeSmallAttachmentPushout (Source Target extend unit evaluation unit_natural evaluation_natural)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor Transformation Inverse)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)
  (leftLifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))

private abbrev restrictStrict := restrict arity along
private abbrev extendStrict := extend arity along smallBase smallCell
private abbrev completion := SignatureNativeSmallAttachmentCompletion.completion
  (attached := attachment arity D) smallBase
private abbrev baseUnit (X : Target arity (D := D)) := SignatureNativeSmallAttachmentCompletion.unit smallBase X
private abbrev cMarks := fun {X Y} (f : category (attachment arity A) |>.Hom X Y) => Marked (attachment arity A) f
private abbrev dMarks := fun {X Y} (f : category (attachment arity D) |>.Hom X Y) => Marked (attachment arity D) f
private abbrev qA := includeMaps (attachment arity A)
private abbrev qD := includeMaps (attachment arity D)
private abbrev LocA := Localized (attachment arity A)
private abbrev LocD := Localized (attachment arity D)

private def unitDInverse (Y : Target arity (D := D)) : Inverse ((qD arity (D := D)).map (baseUnit arity smallBase Y)) :=
  SignatureNativeSmallAttachmentInitiality.unitInverse (attachment arity D) smallBase Y

private def completionInverts {X Y : Target arity (D := D)} (f : Arrow X Y) (proof : Marked (attachment arity D) f) :
    Inverse ((qD arity (D := D)).map ((completion arity smallBase).map f)) :=
  let Q := qD arity (D := D)
  let reads := ((Q.map_comp _ _).symm.trans (congrArg Q.map (SignatureNativeSmallAttachmentCompletion.unit_natural smallBase f).symm)).trans
    (Q.map_comp _ _)
  InvertibleSquare.bottom reads (unitDInverse arity smallBase X) (unitDInverse arity smallBase Y)
    (Localization.inverts (dMarks arity (D := D)) f proof)

variable (evaluationInv : ∀ Y : Target arity (D := D),
    Inverse ((qD arity (D := D)).map (evaluation arity along smallBase smallCell Y)))

private abbrev extendGraph := (extendStrict arity along smallBase smallCell).comp (qD arity (D := D))

private def invertedRestriction {X Y : Target arity (D := D)} (f : Arrow X Y) (proof : Marked (attachment arity D) f) :
    Inverse ((extendGraph arity along smallBase smallCell).map (restrictArrow arity along f)) :=
  let Q := qD arity (D := D)
  let natural := ((Q.map_comp _ _).symm.trans (congrArg Q.map (evaluation_natural arity smallBase smallCell (along := along) f))).trans
    (Q.map_comp _ _)
  InvertibleSquare.top natural (evaluationInv X)
    (evaluationInv Y) (completionInverts arity smallBase f proof)

/-- The extension descends because every smaller marked arrow lifts
    to a larger marked arrow and evaluation is inverted there. -/
def extendLocalized : Functor (LocA arity (A := A)) (LocD arity (D := D)) :=
  Localization.descend (cMarks arity (A := A)) (extendGraph arity along smallBase smallCell)
    (SignatureNativeSmallAttachmentMarkedLift.inverts along leftLifts (extendGraph arity along smallBase smallCell)
      (invertedRestriction arity along smallBase smallCell evaluationInv))

def completeLocalized : Functor (LocD arity (D := D)) (LocD arity (D := D)) :=
  Localization.descend (dMarks arity (D := D)) ((completion arity smallBase).comp (qD arity (D := D)))
    (completionInverts arity smallBase)

private abbrev getUnit (X : Source arity (A := A)) := (qA arity (A := A)).map (unit arity along X smallBase smallCell)

/-- This natural isomorphism identifies the restricted extension with
    the identity on the smaller marked localization. -/
def restrictionUnit : Transformation (RoofNerves.Nerve.identity (LocA arity (A := A)))
    ((extendLocalized arity along smallBase smallCell leftLifts evaluationInv).comp (localized arity along)) :=
  Localization.transformation (cMarks arity (A := A)) (getUnit arity along smallBase smallCell) fun f =>
    (((qA arity (A := A)).map_comp _ _).symm.trans
      (congrArg (qA arity (A := A)).map (unit_natural arity along smallBase smallCell f).symm)).trans
        ((qA arity (A := A)).map_comp _ _)

def restrictionUnitInverse (X : Source arity (A := A)) :
    Inverse ((restrictionUnit arity along smallBase smallCell leftLifts evaluationInv).component X) :=
  SignatureNativeSmallAttachmentExtensionUnit.unitInverse arity along smallBase smallCell X
    (SignatureNativeSmallAttachmentExtensionUnit.unit_lifts arity along smallBase smallCell X (leftLifts X.old))

def completionUnit : Transformation (RoofNerves.Nerve.identity (LocD arity (D := D))) (completeLocalized arity smallBase (D := D)) :=
  Localization.transformation (dMarks arity (D := D)) (fun X => (qD arity (D := D)).map (baseUnit arity smallBase X)) fun f =>
    (((qD arity (D := D)).map_comp _ _).symm.trans
      (congrArg (qD arity (D := D)).map (SignatureNativeSmallAttachmentCompletion.unit_natural smallBase f).symm)).trans
        ((qD arity (D := D)).map_comp _ _)

def completionUnitInverse (Y : Target arity (D := D)) : Inverse ((completionUnit arity smallBase).component Y) :=
  unitDInverse arity smallBase Y

/-- The extended restriction is naturally isomorphic to completion,
    whose unit is already a natural isomorphism from the identity. -/
def evaluationIso : Transformation ((localized arity along).comp (extendLocalized arity along smallBase smallCell leftLifts evaluationInv))
    (completeLocalized arity smallBase (D := D)) :=
  Localization.transformation (dMarks arity (D := D))
    (fun Y => (qD arity (D := D)).map (evaluation arity along smallBase smallCell Y)) fun f =>
    (((qD arity (D := D)).map_comp _ _).symm.trans
      (congrArg (qD arity (D := D)).map (evaluation_natural arity smallBase smallCell f (along := along)))).trans
        ((qD arity (D := D)).map_comp _ _)

def evaluationIsoInverse (Y : Target arity (D := D)) :
    Inverse ((evaluationIso arity along smallBase smallCell leftLifts evaluationInv).component Y) :=
  evaluationInv Y

/-- Restriction and the completed pushout are inverse equivalences of
    the ordinary marked localizations, witnessed by the strict units
    and the original evaluation comparison. -/
def equivalence : LocalizedEquivalence.Data (LocA arity (A := A)) (LocD arity (D := D)) where
  forward := extendLocalized arity along smallBase smallCell leftLifts evaluationInv
  backward := localized arity along
  unit := restrictionUnit arity along smallBase smallCell leftLifts evaluationInv
  counit := LocalizedEquivalence.compose (evaluationIso arity along smallBase smallCell leftLifts evaluationInv)
    (LocalizedEquivalence.reverse (completionUnit arity smallBase) (completionUnitInverse arity smallBase))
  unitInverse := restrictionUnitInverse arity along smallBase smallCell leftLifts evaluationInv
  counitInverse Y :=
    let other := completionUnitInverse arity smallBase Y
    composeInverse (evaluationIsoInverse arity along smallBase smallCell leftLifts evaluationInv Y)
      ⟨(completionUnit arity smallBase).component Y, other.inv_forward, other.forward_inv⟩

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentChangeEquivalence
