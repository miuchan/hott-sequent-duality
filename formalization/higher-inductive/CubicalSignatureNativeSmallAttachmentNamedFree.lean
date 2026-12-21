import CubicalSignatureNativeSmallAttachmentNamedEquivalence
import CubicalSignatureNativeSmallAttachmentStationaryUnder

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNamedFree

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment restrict restrictModel restrictArrow)
open SignatureNativeSmallAttachmentPushout (seedData totalSmall old added extend extendModel extendArrow unit
  forwardRaw evaluateRaw evaluation unit_natural unit_evaluation evaluation_natural)
open SignatureNativeSmallAttachmentCompletion (displayed displaySmall completionObject completionMap unitValue)
open SignatureNativeSmallAttachmentNamedEquivalence (replacementUnder replacementUnit replacementInverse)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt)
open SignatureNativeKanLeftLifting (nativeCompletion)
open SignatureNativeSmallKanForward (forward_seed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (small : Small.{u} D) (chosen : Model (attachment arity A))

private abbrev unitRoute := unit arity along chosen base small
private abbrev rawUnit := unitValue base (seedData arity along chosen) (totalSmall arity along chosen base small)
private abbrev candidate := extendModel arity along chosen base small
private abbrev through := (extendArrow arity along base small (unitRoute arity along base small chosen)).thenDo
  (evaluation arity along base small (candidate arity along base small chosen))
private abbrev direct := SignatureNativeSmallAttachmentCompletion.unit base (candidate arity along base small chosen)

private theorem rawTriangle :
    (forwardRaw arity along (unitRoute arity along base small chosen)).value.thenMap
      (evaluateRaw arity along (candidate arity along base small chosen)).value = rawUnit arity along base small chosen := by
  apply SignatureNativePrefixCellAttachment.ext
    (tensor (Map.identityMap (arity.space chosen.old)) along) chosen.name.value
  · rfl
  · apply Map.equal_of_apply_eq
    intro d point
    change (candidate arity along base small chosen).name.value.apply
      ((tensor (arity.change (P.models.id chosen.old)) (Map.identityMap D)).apply point) = _
    exact congrArg (candidate arity along base small chosen).name.value.apply
      (Prod.ext (congrArg (fun m => m.apply point.1) (arity.change_id chosen.old)) rfl)

/-- Extending the unit and then evaluating agrees with completion on
    the entire raw pushout, including the original prescribed model. -/
theorem comparison_on_raw :
    (rawUnit arity along base small chosen).thenMap (through arity along base small chosen).value =
      (rawUnit arity along base small chosen).thenMap (direct arity along base small chosen).value := by
  let Y := candidate arity along base small chosen
  let U := restrictModel arity along Y
  let insert := rawUnit arity along base small chosen
  let insertU := rawUnit arity along base small U
  let step := forwardRaw arity along (unitRoute arity along base small chosen)
  let eval := evaluateRaw arity along Y
  let ev := evaluation arity along base small Y
  let before := extendArrow arity along base small (unitRoute arity along base small chosen)
  let reinsert := (direct arity along base small chosen).value
  have stepReads : insert.thenMap before.value = step.value.thenMap insertU :=
    forward_seed (X := (seedData arity along chosen).carrier) (Y := (seedData arity along U).carrier)
      (base chosen.old) (totalSmall arity along chosen base small)
      (base U.old) (totalSmall arity along U base small) step
  have evalReads : insertU.thenMap ev.value = eval.value.thenMap reinsert :=
    forward_seed (X := (seedData arity along U).carrier) (Y := (displayed Y).carrier)
      (base U.old) (totalSmall arity along U base small) (base Y.old) (displaySmall base Y) eval
  apply Map.equal_of_apply_eq
  intro d point
  change ev.value.apply (before.value.apply (insert.apply point)) = reinsert.apply (insert.apply point)
  have stepAt := congrArg (fun map => map.apply point) stepReads
  have evalAt := congrArg (fun map => map.apply (step.value.apply point)) evalReads
  have triangleAt := congrArg (fun map => map.apply point) (rawTriangle arity along base small chosen)
  exact Eq.trans (congrArg ev.value.apply stepAt) (Eq.trans evalAt (congrArg reinsert.apply triangleAt))

private abbrev smaller := category (attachment arity A)
private abbrev larger := category (attachment arity D)
private abbrev identity := RoofNerves.Nerve.identity (smaller arity (A := A))
private abbrev restrictBase := restrict arity along
private abbrev under := MarkedComma.category (restrictBase arity along) chosen
private abbrev marks := fun {X Y} (f : (under arity along chosen).Hom X Y) => Marked (attachment arity D) f.val
private abbrev maps := Localization.includeMaps (marks arity along chosen)
private abbrev completed := replacementUnder arity along base (identity arity (A := A)) chosen
private abbrev completedUnit := replacementUnit arity along base (identity arity (A := A)) chosen

/-- The completed literal pushout, with its whole incoming model map. -/
def free : (under arity along chosen).Obj := ⟨candidate arity along base small chosen, unitRoute arity along base small chosen⟩

private theorem restrictCompletionUnit (Y : Model (attachment arity D)) :
    restrictArrow arity along (SignatureNativeSmallAttachmentCompletion.unit base Y) =
      SignatureNativeSmallAttachmentCompletion.unit base (restrictModel arity along Y) := Arrow.ext rfl rfl

private def lift (Y : (under arity along chosen).Obj) :
    (under arity along chosen).Hom (free arity along base small chosen) ((completed arity along base chosen).obj Y) where
  val := (extendArrow arity along base small Y.route).thenDo (evaluation arity along base small Y.model)
  property := by
    let C := smaller arity (A := A)
    let U := restrictBase arity along
    let extendRoute := extendArrow arity along base small Y.route
    let ev := evaluation arity along base small Y.model
    have natural := unit_natural arity along base small Y.route
    have evaluates := unit_evaluation arity along base small Y.model
    change C.thenDo (unitRoute arity along base small chosen) (U.map ((larger arity (D := D)).thenDo extendRoute ev)) =
      C.thenDo Y.route (U.map (SignatureNativeSmallAttachmentCompletion.unit base Y.model))
    exact (congrArg (C.thenDo (unitRoute arity along base small chosen)) (U.map_comp extendRoute ev)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (fun move => C.thenDo move (U.map ev)) natural).trans
        ((C.assoc _ _ _).trans (congrArg (C.thenDo Y.route)
          (evaluates.trans (restrictCompletionUnit arity along base Y.model).symm)))))

private theorem lift_natural {X Y : (under arity along chosen).Obj} (f : (under arity along chosen).Hom X Y) :
    (under arity along chosen).thenDo (lift arity along base small chosen X) ((completed arity along base chosen).map f) =
      lift arity along base small chosen Y := by
  apply Subtype.ext
  let DModels := larger arity (D := D)
  let J := extend arity along base small
  let U := restrictBase arity along
  let x := evaluation arity along base small X.model
  let y := evaluation arity along base small Y.model
  change DModels.thenDo (DModels.thenDo (J.map X.route) x) (completionMap base f.val) =
    DModels.thenDo (J.map Y.route) y
  exact (DModels.assoc _ _ _).trans
    ((congrArg (DModels.thenDo (J.map X.route)) (evaluation_natural arity base small f.val).symm).trans
      ((DModels.assoc _ _ _).symm.trans ((congrArg (fun move => DModels.thenDo move y) (J.map_comp X.route (U.map f.val)).symm).trans
        (congrArg (fun move => DModels.thenDo (J.map move) y) f.property))))

private def initialOfIdentityComponent
    (atStart : (maps arity along chosen).map (lift arity along base small chosen (free arity along base small chosen)) =
      (maps arity along chosen).map ((completedUnit arity along base chosen).component (free arity along base small chosen))) :
    Initial (D := Localization.category (marks arity along chosen)) (free arity along base small chosen) :=
  Localization.initialOfReplacement (marks arity along chosen) (completed arity along base chosen)
    (completedUnit arity along base chosen).component (lift arity along base small chosen)
    (replacementInverse arity along base (identity arity (A := A)) chosen)
    (fun f => ((completedUnit arity along base chosen).natural f).symm) (lift_natural arity along base small chosen) atStart

private theorem identityComponent :
    (maps arity along chosen).map (lift arity along base small chosen (free arity along base small chosen)) =
      (maps arity along chosen).map ((completedUnit arity along base chosen).component (free arity along base small chosen)) := by
  let X := free arity along base small chosen
  let Y := (completed arity along base chosen).obj X
  let first := lift arity along base small chosen X
  let next := (completedUnit arity along base chosen).component X
  let src : DisplayAt (attachment arity D) chosen.old := ⟨X.model.family, X.model.name⟩
  let dst : DisplayAt (attachment arity D) chosen.old := ⟨Y.model.family, Y.model.name⟩
  let insert := rawUnit arity along base small chosen
  exact SignatureNativeSmallAttachmentStationaryUnder.localized arity along src dst X.route Y.route first next
    (P.models.id_then (P.models.id chosen.old)) rfl insert (comparison_on_raw arity along base small chosen)
    (nativeCompletion (seedData arity along chosen).carrier (base chosen.old) (totalSmall arity along chosen base small))
    (added arity along chosen) rfl (old arity along chosen) rfl

/-- The completed pushout under an arbitrary prescribed smaller
    model is initial after ordinary marked localization. No lifting
    hypothesis on the shape map is required. -/
def initial : Initial (D := Localization.category (marks arity along chosen)) (free arity along base small chosen) :=
  initialOfIdentityComponent arity along base small chosen (identityComponent arity along base small chosen)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNamedFree
