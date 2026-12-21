import CubicalSignatureNativeSmallAttachmentMarkedLift
import CubicalSignatureNativeSmallAttachmentEvaluationInverse
import CubicalSignatureNativeAttachmentUnitUnder
import CubicalSignatureMarkedRestrictionComparison

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNamedEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel restrictArrow)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt Reads)
open SignatureNativeSmallAttachmentPushout (extend extendModel unit unit_natural unitTransformation evaluation evaluation_natural unit_evaluation)
open SignatureNativeSmallAttachmentExtensionUnit (unit_lifts)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity} {old : P.models.Obj}

private def displayed (X : Model attached) : DisplayAt attached X.old := ⟨X.family, X.name⟩

private def atId {X Y : DisplayAt attached old} (f : Arrow X.model Y.model) (same : f.old = P.models.id old) :
    FamilyMap X.family.family.projection Y.family.family.projection (Map.identityMap _) :=
  ⟨f.value, fun point => (f.display.value.over point).trans
    ((congrArg (fun arrow => (arity.change arrow).apply (X.family.family.projection.apply point)) same).trans
      (congrArg (fun map => map.apply (X.family.family.projection.apply point)) (arity.change_id old)))⟩

private theorem atId_reads {X Y : DisplayAt attached old} (f : Arrow X.model Y.model) (same : f.old = P.models.id old) :
    Reads X Y (atId f same) :=
  f.reads.trans ((congrArg (fun arrow => (attached.map arrow).value.thenMap Y.name.value) same).trans
    (congrArg (fun map => map.thenMap Y.name.value) (attached.map_id old)))

variable (arity) {A D : Context.{u}} (along : Map A D)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)
  (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))
  {Base : SortCategory.{v,w}} (observe : Functor (category (attachment arity A)) Base) (seed : Base.Obj)

private abbrev restrictBase := SignatureNativeSmallAttachmentProducts.restrict arity along
private abbrev extendBase := extend arity along smallBase smallCell
private abbrev complete := SignatureNativeSmallAttachmentCompletion.completion (attached := attachment arity D) smallBase
private abbrev observeExtended := (restrictBase arity along).comp observe
private abbrev underA := MarkedComma.category observe seed
private abbrev underD := MarkedComma.category (observeExtended arity along observe) seed

private abbrev cMarks := fun {X Y} (f : (underA arity observe seed).Hom X Y) => Marked (attachment arity A) f.val
private abbrev dMarks := fun {X Y} (f : (underD arity along observe seed).Hom X Y) => Marked (attachment arity D) f.val

private abbrev restrictUnder := MarkedComma.restrictAlong (restrictBase arity along) observe seed

def extendUnder : Functor (underA arity observe seed) (underD arity along observe seed) :=
  MarkedComma.replace observe seed (extendBase arity along smallBase smallCell)
    (LocalizedEquivalence.postcomp (unitTransformation arity along smallBase smallCell) observe)

private def parentUnit : Transformation (observeExtended arity along observe)
    ((complete arity smallBase (D := D)).comp (observeExtended arity along observe)) where
  component Y := (observeExtended arity along observe).map (SignatureNativeSmallAttachmentCompletion.unit smallBase Y)
  natural f := ((observeExtended arity along observe).map_comp _ _).symm.trans
    ((congrArg (observeExtended arity along observe).map
      (SignatureNativeSmallAttachmentCompletion.unit_natural smallBase f).symm).trans
      ((observeExtended arity along observe).map_comp _ _))

abbrev replacementUnder :=
  MarkedComma.replace (observeExtended arity along observe) seed (complete arity smallBase (D := D))
    (parentUnit arity along smallBase observe)

private def extensionUnit : Transformation (RoofNerves.Nerve.identity (underA arity observe seed))
    ((extendUnder arity along smallBase smallCell observe seed).comp (restrictUnder arity along observe seed)) where
  component X := ⟨unit arity along X.model smallBase smallCell, rfl⟩
  natural f := Subtype.ext (unit_natural arity along smallBase smallCell f.val).symm

def replacementUnit : Transformation (RoofNerves.Nerve.identity (underD arity along observe seed))
    (replacementUnder arity along smallBase observe seed) where
  component X := ⟨SignatureNativeSmallAttachmentCompletion.unit smallBase X.model, rfl⟩
  natural f := Subtype.ext (SignatureNativeSmallAttachmentCompletion.unit_natural smallBase f.val).symm

private theorem unit_restricts (Y : Model (attachment arity D)) :
    restrictArrow arity along (SignatureNativeSmallAttachmentCompletion.unit smallBase Y) =
      SignatureNativeSmallAttachmentCompletion.unit smallBase (restrictModel arity along Y) := Arrow.ext rfl rfl

private def evaluateUnder : Transformation ((restrictUnder arity along observe seed).comp
    (extendUnder arity along smallBase smallCell observe seed)) (replacementUnder arity along smallBase observe seed) where
  component Y := ⟨evaluation arity along smallBase smallCell Y.model, route Y⟩
  natural f := Subtype.ext (evaluation_natural arity smallBase smallCell f.val)
where
  route (Y : (underD arity along observe seed).Obj) :
      Base.thenDo
        (((restrictUnder arity along observe seed).comp
          (extendUnder arity along smallBase smallCell observe seed)).obj Y).route
        ((observeExtended arity along observe).map (evaluation arity along smallBase smallCell Y.model)) =
      ((replacementUnder arity along smallBase observe seed).obj Y).route := by
    change Base.thenDo (Base.thenDo Y.route
      (observe.map (unit arity along (restrictModel arity along Y.model) smallBase smallCell)))
      (observe.map (restrictArrow arity along (evaluation arity along smallBase smallCell Y.model))) =
      Base.thenDo Y.route (observe.map (restrictArrow arity along (SignatureNativeSmallAttachmentCompletion.unit smallBase Y.model)))
    exact (Base.assoc _ _ _).trans (congrArg (Base.thenDo Y.route) ((observe.map_comp _ _).symm.trans
      (congrArg observe.map ((unit_evaluation arity along smallBase smallCell Y.model).trans
        (unit_restricts arity along smallBase Y.model).symm))))

private def extensionInverse (X : (underA arity observe seed).Obj) :
    Inverse ((Localization.includeMaps (cMarks arity observe seed)).map
      ((extensionUnit arity along smallBase smallCell observe seed).component X)) :=
  let first := displayed X.model
  let next := displayed (restrictModel arity along (extendModel arity along X.model smallBase smallCell))
  let map : Arrow first.model next.model := unit arity along X.model smallBase smallCell
  let moved := atId (old := X.model.old) map rfl
  SignatureNativeAttachmentUnitUnder.invert first next moved (atId_reads map rfl)
    (unit_lifts arity along smallBase smallCell X.model (lifts X.model.old)) observe X.route

def replacementInverse (Y : (underD arity along observe seed).Obj) :
    Inverse ((Localization.includeMaps (dMarks arity along observe seed)).map
      ((replacementUnit arity along smallBase observe seed).component Y)) :=
  let first := displayed Y.model
  let next := displayed ((complete arity smallBase (D := D)).obj Y.model)
  let map : Arrow first.model next.model := SignatureNativeSmallAttachmentCompletion.unit smallBase Y.model
  let moved := atId (old := Y.model.old) map rfl
  let named := SignatureNativeSmallAttachmentCompletion.displayed Y.model
  let small := SignatureNativeSmallAttachmentCompletion.displaySmall smallBase Y.model
  SignatureNativeAttachmentUnitUnder.invert first next moved (atId_reads map rfl)
    (nativeCompletion named.carrier (smallBase Y.model.old) small) (observeExtended arity along observe) Y.route

private def evaluateInverse (Y : (underD arity along observe seed).Obj) :
    Inverse ((Localization.includeMaps (dMarks arity along observe seed)).map
      ((evaluateUnder arity along smallBase smallCell observe seed).component Y)) :=
  (MarkedComma.liftFactor (observeExtended arity along observe) seed (Marked (attachment arity D))
    ((evaluateUnder arity along smallBase smallCell observe seed).component Y)
    (SignatureNativeSmallAttachmentEvaluationInverse.markedFactor arity along smallBase smallCell Y.model (lifts Y.model.old))).inverse

private def liftsUnder {X Y : (underA arity observe seed).Obj} (f : (underA arity observe seed).Hom X Y)
    (marked : cMarks arity observe seed f) :=
  MarkedComma.liftMarkAlong (restrictBase arity along) observe seed (Marked (attachment arity D)) f
    (SignatureNativeSmallAttachmentMarkedLift.certificate along lifts f.val marked)

/-- Change of attachment shape preserves the localized strict comma
    under a prescribed model of any observation of the smaller shape. -/
def equivalence : LocalizedEquivalence.Data (Localization.category (cMarks arity observe seed))
    (Localization.category (dMarks arity along observe seed)) :=
  MarkedRestrictionComparison.equivalence (cMarks arity observe seed) (dMarks arity along observe seed)
    (extendUnder arity along smallBase smallCell observe seed) (restrictUnder arity along observe seed)
    (replacementUnder arity along smallBase observe seed) (fun _ marked => marked)
    (extensionUnit arity along smallBase smallCell observe seed) (replacementUnit arity along smallBase observe seed)
    (evaluateUnder arity along smallBase smallCell observe seed) (extensionInverse arity along smallBase smallCell lifts observe seed)
    (replacementInverse arity along smallBase observe seed) (evaluateInverse arity along smallBase smallCell lifts observe seed)
    (fun lift {_ _} f marked => (liftsUnder arity along lifts observe seed f marked).inverts
      ((extendUnder arity along smallBase smallCell observe seed).comp
        (Localization.includeMaps (dMarks arity along observe seed))) lift)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNamedEquivalence
