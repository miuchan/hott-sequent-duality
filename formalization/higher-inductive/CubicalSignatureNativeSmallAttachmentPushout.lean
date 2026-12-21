import CubicalSignatureNativeSmallAttachmentProducts

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPushout

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product fst tensor)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel restrictArrow restrict)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend over)
open SignatureNativeSmallAttachmentCompletion (Seed displayed displaySmall completed completedMap completionObject
  completionMap unitValue unitOver)
open SignatureNativeRelativeKanSmallness (Small pushout_small)
open SignatureNativeSmallKanForward (forward forward_seed forward_id forward_comp forward_congr)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)

abbrev Source := Model (attachment arity A)
abbrev Target := Model (attachment arity D)

variable (X : Source arity (A := A))

private abbrev guards := tensor (Map.identityMap (arity.space X.old)) along

abbrev Total := pushout (guards arity along X) X.name.value

def old := seed (guards arity along X) X.name.value
def added := cell (guards arity along X) X.name.value

private abbrev baseShape := fst (arity.space X.old) D

private theorem fits : X.name.value.thenMap X.project = (guards arity along X).thenMap (baseShape arity X (D := D)) :=
  Map.equal_of_apply_eq X.name.over

def projection : Map (Total arity along X) (arity.space X.old) :=
  over (guards arity along X) X.name.value X.project (baseShape arity X) (fits arity along X)

def seedData : Seed (attachment arity D) X.old :=
  ⟨⟨Total arity along X, projection arity along X⟩, ⟨added arity along X, fun _ => rfl⟩⟩

variable (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (smallCell : Small.{u} D)

include smallBase smallCell in
theorem totalSmall : Small.{u} (Total arity along X) :=
  pushout_small (guards arity along X) X.name.value (displaySmall smallBase X)
    (SignatureNativeSmallAttachmentProducts.small arity D (smallBase X.old) smallCell)

/-- Extend the named attachment by its literal pushout and select the
    small CCHM completion of that whole resulting display. -/
def extendModel : Target arity (D := D) :=
  completed smallBase (seedData arity along X) (totalSmall arity along X smallBase smallCell)

section Forward

variable {X} {Y : Source arity (A := A)} (f : Arrow X Y)

private abbrev onOld := f.value.thenMap (old arity along Y)
private abbrev moveCell := tensor (arity.change f.old) (Map.identityMap D)
private abbrev onAdded := (moveCell arity f).thenMap (added arity along Y)

private theorem forward_fits : X.name.value.thenMap (onOld arity along f) = (guards arity along X).thenMap (onAdded arity along f) :=
  (congrArg (fun map => map.thenMap (old arity along Y)) f.reads).trans
    (congrArg (tensor (arity.change f.old) (Map.identityMap A)).thenMap (glue (guards arity along Y) Y.name.value))

private def forwardValue : Map (Total arity along X) (Total arity along Y) :=
  descend (guards arity along X) X.name.value (onOld arity along f) (onAdded arity along f) (forward_fits arity along f)

private theorem forward_over : (forwardValue arity along f).thenMap (projection arity along Y) =
    (projection arity along X).thenMap (arity.change f.old) :=
  SignatureNativePrefixCellAttachment.ext (guards arity along X) X.name.value
    (Map.equal_of_apply_eq f.display.value.over) rfl

def forwardRaw : FamilyMap (projection arity along X) (projection arity along Y) (arity.change f.old) :=
  ⟨forwardValue arity along f, fun point => congrArg (fun map => map.apply point) (forward_over arity along f)⟩

theorem forwardRaw_old : (old arity along X).thenMap (forwardRaw arity along f).value = onOld arity along f := rfl

theorem forwardRaw_added : (added arity along X).thenMap (forwardRaw arity along f).value = onAdded arity along f := rfl

theorem forwardRaw_id (X : Source arity (A := A)) :
    (forwardRaw arity along (Arrow.id X)).value = Map.identityMap _ :=
  SignatureNativePrefixCellAttachment.ext (guards arity along X) X.name.value rfl
    (Map.equal_of_apply_eq fun point => congrArg (added arity along X).apply
      (Prod.ext (congrArg (fun map => map.apply point.1) (arity.change_id X.old)) rfl))

theorem forwardRaw_comp {Z : Source arity (A := A)} (g : Arrow Y Z) :
    (forwardRaw arity along (f.thenDo g)).value = (forwardRaw arity along f).value.thenMap (forwardRaw arity along g).value :=
  SignatureNativePrefixCellAttachment.ext (guards arity along X) X.name.value rfl
    (Map.equal_of_apply_eq fun point => congrArg (added arity along Z).apply
      (Prod.ext (congrArg (fun map => map.apply point.1) (arity.change_comp f.old g.old)) rfl))

def extendArrow : Arrow (extendModel arity along X smallBase smallCell) (extendModel arity along Y smallBase smallCell) :=
  completedMap smallBase (seed := seedData arity along X) (target := seedData arity along Y)
    (totalSmall arity along X smallBase smallCell) (totalSmall arity along Y smallBase smallCell)
    f.old (forwardRaw arity along f) rfl

end Forward

def extend : Functor (category (attachment arity A)) (category (attachment arity D)) where
  obj X := extendModel arity along X smallBase smallCell
  map := extendArrow arity along smallBase smallCell
  map_id X := by
    let S := (seedData arity along X).carrier
    let small := totalSmall arity along X smallBase smallCell
    refine Arrow.ext rfl ?_
    exact (forward_congr (X := S) (Y := S) (smallBase X.old) small (smallBase X.old) small
      (forwardRaw arity along (Arrow.id X)) (arity.change_id X.old) (FamilyMap.identityFamily S.project)
      (forwardRaw_id arity along X)).trans (congrArg FamilyMap.value (forward_id (smallBase X.old) small))
  map_comp {X Y Z} f g := by
    let S := (seedData arity along X).carrier
    let T := (seedData arity along Y).carrier
    let U := (seedData arity along Z).carrier
    let s := totalSmall arity along X smallBase smallCell
    let t := totalSmall arity along Y smallBase smallCell
    let u := totalSmall arity along Z smallBase smallCell
    refine Arrow.ext rfl ?_
    exact (forward_congr (X := S) (Y := U) (smallBase X.old) s (smallBase Z.old) u (forwardRaw arity along (f.thenDo g))
      (arity.change_comp f.old g.old) ((forwardRaw arity along f).thenFamily (forwardRaw arity along g))
      (forwardRaw_comp arity along f g)).trans (congrArg FamilyMap.value
        (forward_comp (X := S) (Y := T) (Z := U) (smallBase X.old) s (smallBase Y.old) t (forwardRaw arity along f)
          (smallBase Z.old) u (forwardRaw arity along g)))

private abbrev inserted := unitValue smallBase (seedData arity along X) (totalSmall arity along X smallBase smallCell)

/-- Include the old display in the completed extension. The prescribed
    constructor names commute on the entire original attachment. -/
def unit : Arrow X (restrictModel arity along (extendModel arity along X smallBase smallCell)) where
  display := ⟨P.models.id X.old, ⟨(old arity along X).thenMap (inserted arity along X smallBase smallCell), fun point =>
    (congrArg (fun map => map.apply ((old arity along X).apply point))
      (unitOver smallBase (seedData arity along X) (totalSmall arity along X smallBase smallCell))).trans
      (congrArg (fun map => map.apply (X.project.apply point)) (arity.change_id X.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (inserted arity along X smallBase smallCell))
    (glue (guards arity along X) X.name.value)).trans
    (congrArg (fun map => map.thenMap (restrictModel arity along (extendModel arity along X smallBase smallCell)).name.value)
      ((attachment arity A).map_id X.old)).symm

theorem unit_natural {X Y : Source arity (A := A)} (f : Arrow X Y) :
    (unit arity along X smallBase smallCell).thenDo (restrictArrow arity along (extendArrow arity along smallBase smallCell f)) =
      f.thenDo (unit arity along Y smallBase smallCell) := by
  have reads := forward_seed (X := (seedData arity along X).carrier) (Y := (seedData arity along Y).carrier)
    (smallBase X.old) (totalSmall arity along X smallBase smallCell)
    (smallBase Y.old) (totalSmall arity along Y smallBase smallCell) (forwardRaw arity along f)
  exact Arrow.ext ((P.models.id_then f.old).trans (P.models.then_id f.old).symm)
    (congrArg (old arity along X).thenMap reads)

def unitTransformation : Transformation (RoofNerves.Nerve.identity (category (attachment arity A)))
    ((extend arity along smallBase smallCell).comp (restrict arity along)) where
  component X := unit arity along X smallBase smallCell
  natural f := (unit_natural arity along smallBase smallCell f).symm

section Evaluate

variable (Y : Target arity (D := D))

private abbrev restricted := restrictModel arity along Y

private def evaluateRawValue : Map (Total arity along (restricted arity along Y)) Y.total :=
  descend (guards arity along (restricted arity along Y)) (restricted arity along Y).name.value
    (Map.identityMap _) Y.name.value rfl

private theorem evaluateRaw_over : (evaluateRawValue arity along Y).thenMap Y.project =
    projection arity along (restricted arity along Y) :=
  SignatureNativePrefixCellAttachment.ext (guards arity along (restricted arity along Y)) (restricted arity along Y).name.value
    rfl (Map.equal_of_apply_eq Y.name.over)

def evaluateRaw : FamilyMap (projection arity along (restricted arity along Y)) Y.project
    (arity.change (P.models.id Y.old)) :=
  ⟨evaluateRawValue arity along Y, fun point =>
    (congrArg (fun map => map.apply point) (evaluateRaw_over arity along Y)).trans
      (congrArg (fun map => map.apply ((projection arity along (restricted arity along Y)).apply point)) (arity.change_id Y.old)).symm⟩

private theorem evaluateReads : (added arity along (restricted arity along Y)).thenMap (evaluateRaw arity along Y).value =
    ((attachment arity D).map (P.models.id Y.old)).value.thenMap Y.name.value :=
  (congrArg (fun map => map.thenMap Y.name.value) ((attachment arity D).map_id Y.old)).symm

/-- Over a model already naming the larger attachment, the pushout
    evaluates to its original display, and forward completion preserves
    the whole larger name. -/
def evaluation : Arrow (extendModel arity along (restricted arity along Y) smallBase smallCell) (completionObject smallBase Y) :=
  completedMap smallBase (seed := seedData arity along (restricted arity along Y)) (target := displayed Y)
    (totalSmall arity along (restricted arity along Y) smallBase smallCell) (displaySmall smallBase Y)
    (P.models.id Y.old) (evaluateRaw arity along Y) (evaluateReads arity along Y)

theorem evaluation_value : (evaluation arity along smallBase smallCell Y).value =
    (forward (X := (seedData arity along (restricted arity along Y)).carrier) (Y := (displayed Y).carrier)
      (smallBase Y.old) (totalSmall arity along (restricted arity along Y) smallBase smallCell)
      (smallBase Y.old) (displaySmall smallBase Y) (evaluateRaw arity along Y)).value := rfl

theorem unit_evaluation :
    (unit arity along (restricted arity along Y) smallBase smallCell).thenDo
      (restrictArrow arity along (evaluation arity along smallBase smallCell Y)) =
    SignatureNativeSmallAttachmentCompletion.unit smallBase (restricted arity along Y) := by
  apply Arrow.ext (P.models.id_then _)
  have reads := forward_seed (X := (seedData arity along (restricted arity along Y)).carrier) (Y := (displayed Y).carrier)
    (smallBase Y.old) (totalSmall arity along (restricted arity along Y) smallBase smallCell)
    (smallBase Y.old) (displaySmall smallBase Y) (evaluateRaw arity along Y)
  exact congrArg (old arity along (restricted arity along Y)).thenMap reads

variable {along Y} {Z : Target arity (D := D)} (f : Arrow Y Z)

private theorem evaluate_natural_raw :
    (forwardRaw arity along (restrictArrow arity along f)).value.thenMap (evaluateRaw arity along Z).value =
      (evaluateRaw arity along Y).value.thenMap f.value :=
  SignatureNativePrefixCellAttachment.ext (guards arity along (restricted arity along Y)) (restricted arity along Y).name.value
    rfl f.reads.symm

theorem evaluation_natural :
    (extendArrow arity along smallBase smallCell (restrictArrow arity along f)).thenDo (evaluation arity along smallBase smallCell Z) =
      (evaluation arity along smallBase smallCell Y).thenDo (completionMap smallBase f) := by
  refine Arrow.ext ((P.models.then_id f.old).trans (P.models.id_then f.old).symm) ?_
  let S := (seedData arity along (restricted arity along Y)).carrier
  let T := (seedData arity along (restricted arity along Z)).carrier
  let U := (displayed Y).carrier
  let V := (displayed Z).carrier
  let s := totalSmall arity along (restricted arity along Y) smallBase smallCell
  let t := totalSmall arity along (restricted arity along Z) smallBase smallCell
  let u := displaySmall smallBase Y
  let v := displaySmall smallBase Z
  let left := forwardRaw arity along (restrictArrow arity along f)
  let right := evaluateRaw arity along Z
  let other := evaluateRaw arity along Y
  let following := f.display.value
  have base : (arity.change f.old).thenMap (arity.change (P.models.id Z.old)) =
      (arity.change (P.models.id Y.old)).thenMap (arity.change f.old) :=
    (arity.change_comp f.old (P.models.id Z.old)).symm.trans
      ((congrArg arity.change ((P.models.then_id f.old).trans (P.models.id_then f.old).symm)).trans
        (arity.change_comp (P.models.id Y.old) f.old))
  have a := forward_comp (X := S) (Y := T) (Z := V) (smallBase Y.old) s (smallBase Z.old) t left (smallBase Z.old) v right
  have b := forward_congr (X := S) (Y := V) (smallBase Y.old) s (smallBase Z.old) v (left.thenFamily right)
    base (other.thenFamily following) (evaluate_natural_raw arity (along := along) f)
  have c := forward_comp (X := S) (Y := U) (Z := V) (smallBase Y.old) s (smallBase Y.old) u other (smallBase Z.old) v following
  exact (congrArg FamilyMap.value a).symm.trans (b.trans (congrArg FamilyMap.value c))

end Evaluate

def evaluationTransformation : Transformation
    ((restrict arity along).comp (extend arity along smallBase smallCell))
    (SignatureNativeSmallAttachmentCompletion.completion (attached := attachment arity D) smallBase) where
  component := evaluation arity along smallBase smallCell
  natural f := evaluation_natural arity smallBase smallCell f

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPushout
