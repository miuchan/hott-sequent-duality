import CubicalSignatureNativeSmallAttachmentExtensionUnit
import CubicalSignatureNativeSmallAttachmentSplitEquivalence
import CubicalSignatureNativeLeftLiftHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentEvaluationInverse

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel)
open SignatureNativeSmallAttachmentModels (Arrow)
open SignatureNativeSmallAttachmentPushout (Target extendModel evaluation evaluation_value evaluateRaw old projection seedData totalSmall)
open SignatureNativeSmallAttachmentCompletion (displayed displaySmall completionObject)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt invert invertSeeded)
open SignatureNativeSmallKanForward (forward forward_seed forward_comp forward_congr forward_id)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeSmallAttachmentHomotopy (includeMaps)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Move)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)
  (Y : Target arity (D := D))

private abbrev X := restrictModel arity along Y
private abbrev E := extendModel arity along (X arity along Y) smallBase smallCell
private abbrev F := completionObject smallBase Y
private abbrev rawE : Object (arity.space Y.old) := (seedData arity along (X arity along Y)).carrier
private abbrev rawF : Object (arity.space Y.old) := (displayed Y).carrier
private abbrev eSmall := totalSmall arity along (X arity along Y) smallBase smallCell
private abbrev fSmall := displaySmall smallBase Y

private def seedInclude : FamilyMap (rawF arity Y).project (rawE arity along Y).project (Map.identityMap _) :=
  ⟨old arity along (X arity along Y), fun _ => rfl⟩

private def seedEvaluate : FamilyMap (rawE arity along Y).project (rawF arity Y).project (Map.identityMap _) :=
  ⟨(evaluateRaw arity along Y).value, fun point => ((evaluateRaw arity along Y).over point).trans
    (congrArg (fun map => map.apply ((rawE arity along Y).project.apply point)) (arity.change_id Y.old))⟩

private abbrev sourceFamily : Fibrant.{u+1,u} (arity.space Y.old) :=
  nativeModel (rawE arity along Y) (smallBase Y.old) (eSmall arity along smallBase smallCell Y)

private abbrev targetFamily : Fibrant.{u+1,u} (arity.space Y.old) :=
  nativeModel (rawF arity Y) (smallBase Y.old) (fSmall arity smallBase Y)

private def coUnit : FamilyMap (sourceFamily arity along smallBase smallCell Y).family.projection
    (targetFamily arity smallBase Y).family.projection (Map.identityMap (arity.space Y.old)) :=
  forward (X := rawE arity along Y) (Y := rawF arity Y) (smallBase Y.old) (eSmall arity along smallBase smallCell Y)
    (smallBase Y.old) (fSmall arity smallBase Y) (seedEvaluate arity along Y)

private theorem coUnit_reads : (coUnit arity along smallBase smallCell Y).value = (evaluation arity along smallBase smallCell Y).value :=
  (forward_congr (X := rawE arity along Y) (Y := rawF arity Y) (smallBase Y.old) (eSmall arity along smallBase smallCell Y)
    (smallBase Y.old) (fSmall arity smallBase Y) (evaluateRaw arity along Y) (arity.change_id Y.old)
    (seedEvaluate arity along Y) rfl).symm.trans (evaluation_value arity along smallBase smallCell Y).symm

private def back : FamilyMap (targetFamily arity smallBase Y).family.projection
    (sourceFamily arity along smallBase smallCell Y).family.projection (Map.identityMap (arity.space Y.old)) :=
  forward (X := rawF arity Y) (Y := rawE arity along Y) (smallBase Y.old) (fSmall arity smallBase Y)
    (smallBase Y.old) (eSmall arity along smallBase smallCell Y) (seedInclude arity along Y)

private theorem split : (back arity along smallBase smallCell Y).value.thenMap (coUnit arity along smallBase smallCell Y).value =
    Map.identityMap (targetFamily arity smallBase Y).family.total := by
  let a := seedInclude arity along Y
  let b := seedEvaluate arity along Y
  let s := fSmall arity smallBase Y
  let t := eSmall arity along smallBase smallCell Y
  have comp := forward_comp (X := rawF arity Y) (Y := rawE arity along Y) (Z := rawF arity Y)
    (smallBase Y.old) s (smallBase Y.old) t a (smallBase Y.old) s b
  have rawSplit : a.thenFamily b = FamilyMap.identityFamily (rawF arity Y).project := FamilyMap.equal_of_value_eq fun _ => rfl
  exact (congrArg FamilyMap.value comp).symm.trans
    ((congrArg (fun map => (forward (smallBase Y.old) s (smallBase Y.old) s map).value) rawSplit).trans
      (congrArg FamilyMap.value (forward_id (X := rawF arity Y) (smallBase Y.old) s)))

private abbrev unitS := nativeSeedUnit (rawE arity along Y) (smallBase Y.old) (eSmall arity along smallBase smallCell Y)
private abbrev unitT := nativeSeedUnit (rawF arity Y) (smallBase Y.old) (fSmall arity smallBase Y)

private abbrev insert := (seedInclude arity along Y).value.thenMap (unitS arity along smallBase smallCell Y)

private theorem firstComposite : (insert arity along smallBase smallCell Y).thenMap (coUnit arity along smallBase smallCell Y).value =
    unitT arity smallBase Y :=
  congrArg (seedInclude arity along Y).value.thenMap (forward_seed (X := rawE arity along Y) (Y := rawF arity Y)
    (smallBase Y.old) (eSmall arity along smallBase smallCell Y) (smallBase Y.old) (fSmall arity smallBase Y) (seedEvaluate arity along Y))

private theorem secondComposite : (unitT arity smallBase Y).thenMap (back arity along smallBase smallCell Y).value =
    insert arity along smallBase smallCell Y :=
  forward_seed (X := rawF arity Y) (Y := rawE arity along Y) (smallBase Y.old) (fSmall arity smallBase Y)
    (smallBase Y.old) (eSmall arity along smallBase smallCell Y) (seedInclude arity along Y)

private abbrev goesBoth := (coUnit arity along smallBase smallCell Y).thenFamily (back arity along smallBase smallCell Y)

private abbrev capIdentity := FamilyMap.identityFamily (sourceFamily arity along smallBase smallCell Y).family.projection

private theorem joinSeed {A S T : Context.{u}} (inclusion : Map A S) (eval : Map S T) (back : Map T S) (unit : Map A T)
    (atEvaluation : inclusion.thenMap eval = unit) (atBack : unit.thenMap back = inclusion) :
    inclusion.thenMap (eval.thenMap back) = inclusion :=
  (congrArg (fun map => map.thenMap back) atEvaluation).trans atBack

private theorem sameOnSeed : (insert arity along smallBase smallCell Y).thenMap (goesBoth arity along smallBase smallCell Y).value =
    (insert arity along smallBase smallCell Y).thenMap (capIdentity arity along smallBase smallCell Y).value :=
  joinSeed (insert arity along smallBase smallCell Y) (coUnit arity along smallBase smallCell Y).value
    (back arity along smallBase smallCell Y).value (unitT arity smallBase Y)
    (firstComposite arity along smallBase smallCell Y) (secondComposite arity along smallBase smallCell Y)

variable (leftLifts : Lifts (tensor (Map.identityMap (arity.space Y.old)) along))

private abbrev deformation := SignatureNativeLeftLiftHomotopy.connect (insert arity along smallBase smallCell Y)
  (goesBoth arity along smallBase smallCell Y) (capIdentity arity along smallBase smallCell Y)
  (sameOnSeed arity along smallBase smallCell Y)
  (SignatureNativeKanLeftLifting.comp
    (SignatureNativeKanLeftLifting.pushout _ (X arity along Y).name.value leftLifts)
    (SignatureNativeKanLeftLifting.nativeCompletion (rawE arity along Y) (smallBase Y.old) (eSmall arity along smallBase smallCell Y)))
  (sourceFamily arity along smallBase smallCell Y).kan

private def fromData : DisplayAt (attachment arity D) Y.old :=
  ⟨(E arity along smallBase smallCell Y).family, (E arity along smallBase smallCell Y).name⟩

private def toData : DisplayAt (attachment arity D) Y.old :=
  ⟨(F arity smallBase Y).family, (F arity smallBase Y).name⟩

private theorem reads : (fromData arity along smallBase smallCell Y).name.value.thenMap (coUnit arity along smallBase smallCell Y).value =
    (toData arity smallBase Y).name.value :=
  (congrArg (fromData arity along smallBase smallCell Y).name.value.thenMap (coUnit_reads arity along smallBase smallCell Y)).trans
    ((evaluation arity along smallBase smallCell Y).reads.trans
      (congrArg (fun map => map.thenMap (toData arity smallBase Y).name.value) ((attachment arity D).map_id Y.old)))

private theorem isEvaluation :
    SignatureNativeSmallAttachmentSplitEquivalence.arrow (fromData arity along smallBase smallCell Y) (toData arity smallBase Y)
      (coUnit arity along smallBase smallCell Y) (reads arity along smallBase smallCell Y) = evaluation arity along smallBase smallCell Y :=
  Arrow.ext rfl (coUnit_reads arity along smallBase smallCell Y)

def markedFactor : Localization.MarkedFactor (C := SignatureNativeSmallAttachmentModels.category (attachment arity D))
    (fun {_ _} f => SignatureNativeSmallAttachmentModels.Marked (attachment arity D) f)
      (evaluation arity along smallBase smallCell Y) :=
  (isEvaluation arity along smallBase smallCell Y) ▸
    SignatureNativeSmallAttachmentSplitEquivalence.markedFactor (fromData arity along smallBase smallCell Y) (toData arity smallBase Y)
      (coUnit arity along smallBase smallCell Y) (reads arity along smallBase smallCell Y)
      (back arity along smallBase smallCell Y) (split arity along smallBase smallCell Y)
      (deformation arity along smallBase smallCell Y leftLifts).whole
      (deformation arity along smallBase smallCell Y leftLifts).lower
      (deformation arity along smallBase smallCell Y leftLifts).upper

/-- The completed pushout's evaluation is invertible in the marked
    model localization. The relative inverse of its display is promoted
    through the small mapping path, where the larger attachment is named. -/
def invert : Inverse ((includeMaps (attachment arity D)).map (evaluation arity along smallBase smallCell Y)) :=
  (markedFactor arity along smallBase smallCell Y leftLifts).inverse

section Seeded

variable {seed : P.models.Obj} (route : P.models.Hom seed Y.old)

def seededEvaluation : Move (⟨E arity along smallBase smallCell Y, route⟩ : Seeded (attachment arity D) seed)
    ⟨F arity smallBase Y, route⟩ :=
  ⟨evaluation arity along smallBase smallCell Y, P.models.then_id route⟩

def invertSeeded : Inverse ((SignatureNativeSmallAttachmentRelativeInitiality.includeMaps (attachment arity D) seed).map
    (seededEvaluation arity along smallBase smallCell Y route)) := by
  let data := SignatureNativeSmallAttachmentSplitEquivalence.invertSeeded
    (fromData arity along smallBase smallCell Y) (toData arity smallBase Y)
    (coUnit arity along smallBase smallCell Y) (reads arity along smallBase smallCell Y)
    (back arity along smallBase smallCell Y) (split arity along smallBase smallCell Y)
    (deformation arity along smallBase smallCell Y leftLifts).whole
    (deformation arity along smallBase smallCell Y leftLifts).lower
    (deformation arity along smallBase smallCell Y leftLifts).upper route
  let move := SignatureNativeSmallAttachmentSplitEquivalence.seededArrow
    (fromData arity along smallBase smallCell Y) (toData arity smallBase Y)
    (coUnit arity along smallBase smallCell Y) (reads arity along smallBase smallCell Y) route
  have same : move = seededEvaluation arity along smallBase smallCell Y route :=
    Subtype.ext (isEvaluation arity along smallBase smallCell Y)
  exact (congrArg (SignatureNativeSmallAttachmentRelativeInitiality.includeMaps (attachment arity D) seed).map same) ▸ data

end Seeded
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentEvaluationInverse
