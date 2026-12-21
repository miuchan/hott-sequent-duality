import CubicalSignatureNativeJointAnchorMatching
import CubicalSignatureNativeJointAnchorChoice
import CubicalSignatureNativeUniformNameMotion
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorConnector

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof physical geometricName rawName normalProject physicalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel normalLeft normalRight)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow rawMatch nameArrow_marked nameArrow_preserves)
open SignatureNativeSmallKanDisplay (encode decode iso encode_decode decode_preserves)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeJointMappingPathFactorization (forget apexSmall)
open SignatureNativeJointAnchorMatching (Target matching matchingKan targetNormalized targetOriginal targetPath
  matching_normalized matching_original matching_path coordinates_injective Boundary targetBoundary
  boundaryMatchingKan normalized original comparisonEndpoints target_path_ends)
open SignatureNativeUniformNameMotion (endpointRequest)
open SignatureNativeJointAnchorConnector
  (Reach firstPath Connector toNormalized toOriginal toNormalized_uniform
    coherentName coherentName_old coherentName_new coherentName_still
    compareLeft compareRight compare_lower compare_upper)
open SignatureNativePrefixUniverseModels (matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
  (M : ReifiedMotion arity cell R) (smallOld : Small.{u} R.apex.total) (smallRight : Small.{u} Y.total)

private abbrev left := R.left.display.value
private abbrev right := R.right.display.value
private abbrev anchor := Connector (left (R := R)) (right (R := R))
private abbrev proj := (toNormalized (left (R := R)) (right (R := R))).thenMap (normalProject arity cell R)

private theorem keep_index {d : Nat} (point : (anchor (R := R)).At d) :
    R.apex.project.apply ((toOriginal (left (R := R)) (right (R := R))).apply point) =
      (proj arity (R := R)).apply point :=
  congrArg (fun q => q.val.2) ((SignatureNativeJointMappingPathFactorization.refinedRight
    (firstPath (left (R := R)) (right (R := R)))).over point.val.1)

private abbrev smallAnchor : Small.{u} (anchor (R := R)) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((apexSmall (firstPath (left (R := R)) (right (R := R))) M.small smallOld d).product (smallRight (d+2)))

private abbrev named := coherentName (left (R := R)) (right (R := R)) (rawName arity cell R.apex) M.physicalLine

private def nameTerm : FamilyMap (snd cell (arity.space R.apex.old)) (proj arity (R := R)) (Map.identityMap _) where
  value := named arity cell M
  over point := (keep_index arity cell (R := R) ((named arity cell M).apply point)).symm.trans
    ((congrArg (fun m => R.apex.project.apply (m.apply point))
      (coherentName_old (left (R := R)) (right (R := R)) (rawName arity cell R.apex) M.physicalLine M.physicalStarts)).trans
        (R.apex.name.over point.swap))

private def chosen : Kan Cofibrations.original (proj arity (R := R)) :=
  DependentSum.composedKan (physicalKan arity cell R)
    (toNormalized_uniform (left (R := R)) (right (R := R)) (Classical.choice R.cover.2) Y.family.kan).kan

/-- The auxiliary marked cover with the exact whole name obtained by
    reversing the normalization and the stored right square. -/
def apex : Model (attachment arity cell) :=
  nameModel arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (chosen arity cell (R := R)) (nameTerm arity cell M)

private abbrev target := normalModel arity cell M.physicalLine M.small
private abbrev idBase := arity.change (P.models.id R.apex.old)
private abbrev readNew := decode (normalProject arity cell R) M.small
private abbrev nameNew := encode (normalProject arity cell R) M.small

private def intoNew :
    FamilyMap (proj arity (R := R)) (target arity cell M).project (idBase arity (R := R)) where
  value := (toNormalized (left (R := R)) (right (R := R))).thenMap (nameNew arity cell M).value
  over point := (congrArg (fun map => map.apply ((proj arity (R := R)).apply point))
    (arity.change_id R.apex.old)).symm

private def intoOld :
    FamilyMap (proj arity (R := R)) R.apex.project (idBase arity (R := R)) where
  value := toOriginal (left (R := R)) (right (R := R))
  over point := (keep_index arity cell (R := R) point).trans
    (congrArg (fun map => map.apply ((proj arity (R := R)).apply point)) (arity.change_id R.apex.old)).symm

private theorem readNew_name :
    (named arity cell M).thenMap (intoNew arity cell M).value =
      (tensor (Map.identityMap cell) (idBase arity (R := R))).thenMap (rawName arity cell (target arity cell M)) := by
  have exactName := congrArg (fun m => m.thenMap (nameNew arity cell M).value)
    (coherentName_new (left (R := R)) (right (R := R)) (rawName arity cell R.apex) M.physicalLine)
  exact exactName.trans (Map.equal_of_apply_eq fun point =>
    (congrArg (fun map : Map (arity.space R.apex.old) (arity.space R.apex.old) => (rawName arity cell (target arity cell M)).apply (point.1, map.apply point.2))
      (arity.change_id R.apex.old)).symm)

private theorem readOld_name :
    (named arity cell M).thenMap (intoOld arity cell (R := R)).value =
      (tensor (Map.identityMap cell) (idBase arity (R := R))).thenMap (rawName arity cell R.apex) :=
  (coherentName_old (left (R := R)) (right (R := R)) (rawName arity cell R.apex) M.physicalLine M.physicalStarts).trans
    (Map.equal_of_apply_eq fun point =>
      (congrArg (fun map : Map (arity.space R.apex.old) (arity.space R.apex.old) => (rawName arity cell R.apex).apply (point.1, map.apply point.2))
        (arity.change_id R.apex.old)).symm)

def toNew : Arrow (apex arity cell M smallOld smallRight) (target arity cell M) :=
  nameArrow arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (chosen arity cell (R := R)) (nameTerm arity cell M) (P.models.id R.apex.old) (intoNew arity cell M)
    (readNew_name arity cell M)

def toOld : Arrow (apex arity cell M smallOld smallRight) R.apex :=
  nameArrow arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (chosen arity cell (R := R)) (nameTerm arity cell M) (P.models.id R.apex.old) (intoOld arity cell (R := R))
    (readOld_name arity cell M)

private def newMatch :
    UniformFillers (over := rawMatch arity cell R.apex.old (proj arity (R := R))
      (target := target arity cell M) (P.models.id R.apex.old) (intoNew arity cell M))
      Cofibrations.original := by
  let firstOver := normalProject arity cell R
  let a := nameNew arity cell M
  let b := readNew arity cell M
  let change := idBase arity (R := R)
  let targetProj := (target arity cell M).project
  let recover : Map (change.pullback targetProj) (physical arity cell R) :=
    (change.pullbackProjection targetProj).thenMap b.value
  let rename : Map (physical arity cell R) (change.pullback targetProj) := {
    apply point := ⟨(a.value.apply point, firstOver.apply point),
      congrArg (fun map => map.apply (firstOver.apply point)) (arity.change_id R.apex.old)⟩
    natural point sub := Subtype.ext (Prod.ext (a.value.natural point sub) (firstOver.natural point sub)) }
  exact UniformFillers.retract (larger := toNormalized (left (R := R)) (right (R := R)))
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := recover
      backBase := rename
      intoSquare point := ((iso firstOver M.small).forward_backward
        ((toNormalized (left (R := R)) (right (R := R))).apply point)).symm
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel point := Subtype.ext (Prod.ext ((iso firstOver M.small).backward_forward point.val.1)
        ((b.over point.val.1).trans
          (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (arity.change_id R.apex.old))))) }
    (toNormalized_uniform (left (R := R)) (right (R := R)) (Classical.choice R.cover.2) Y.family.kan)

theorem toNew_marked : Marked (attachment arity cell) (toNew arity cell M smallOld smallRight) :=
  nameArrow_marked _ _ _ _ _ _ _ _ _ _ (P.identityMarked _) (newMatch arity cell M)

private abbrev first := DependentSum.projectsFirst (normalProject arity cell R)
  (toNormalized (left (R := R)) (right (R := R)))

private theorem intoNew_preserves (kan : Kan Cofibrations.original (proj arity (R := R)))
    (keep : (first arity (R := R)).Preserves kan (physicalKan arity cell R)) :
    (intoNew arity cell M).Preserves kan (target arity cell M).family.kan := by
  let kan := physicalKan arity cell R
  intro d box allowed
  have forward := keep box allowed
  have reverse := decode_preserves (normalProject arity cell R) M.small kan
    ((intoNew arity cell M).mapBox box) allowed
  have undo (p : (physical arity cell R).At d) :=
    (iso (normalProject arity cell R) M.small).forward_backward p
  have sameBox : (readNew arity cell M).mapBox ((intoNew arity cell M).mapBox box) = (first arity (R := R)).mapBox box := by
    apply Box.ext_components
    · exact congrArg (fun map => map.apply box.parameter) (arity.change_id R.apex.old)
    · rfl
    · exact undo _
    · intros; exact (iso (normalProject arity cell R) M.small).forward_backward _
  have injective : Function.Injective (@(readNew arity cell M).value.apply d) := by
    intro a b eq
    exact ((iso (normalProject arity cell R) M.small).backward_forward a).symm.trans
      ((congrArg (nameNew arity cell M).value.apply eq).trans
        ((iso (normalProject arity cell R) M.small).backward_forward b))
  apply injective
  exact (undo _).trans (forward.trans ((kan.compose_equal sameBox allowed allowed).symm.trans reverse.symm))

/-- The marked projection reads the actual chosen Kan of the
    normalized apex through the selected first-coordinate filler. -/
theorem toNew_preserves :
    (toNew arity cell M smallOld smallRight).display.value.Preserves
      (apex arity cell M smallOld smallRight).family.kan (target arity cell M).family.kan :=
  nameArrow_preserves _ _ _ _ _ _ _ _ _ _ (intoNew_preserves arity cell M _
    (DependentSum.projectsFirst_preserves (physicalKan arity cell R)
      (toNormalized_uniform (left (R := R)) (right (R := R)) (Classical.choice R.cover.2) Y.family.kan).kan))

private abbrev decodeApex := decode (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)

abbrev Joint := Target (left (R := R)) (right (R := R))

/-- The joint relative matching map on the literal small reification. -/
def joint : Map (apex arity cell M smallOld smallRight).total (Joint (R := R)) :=
  (decodeApex arity cell M smallOld smallRight).value.thenMap (matching (left (R := R)) (right (R := R)))

def jointKan : Kan Cofibrations.original (joint arity cell M smallOld smallRight) :=
  ((iso (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)).symm.backwardLift
    (matching (left (R := R)) (right (R := R)))).liftKan
      (matchingKan (left (R := R)) (right (R := R)) (Classical.choice R.cover.2).kan Y.family.kan)

abbrev jointIndex : Map (Joint (R := R)) (arity.space R.apex.old) :=
  (targetNormalized (left (R := R)) (right (R := R))).thenMap (normalProject arity cell R)

theorem joint_index :
    (joint arity cell M smallOld smallRight).thenMap (jointIndex arity (R := R)) =
      (apex arity cell M smallOld smallRight).project :=
  Map.equal_of_apply_eq fun p => (decodeApex arity cell M smallOld smallRight).over p

abbrev BoundaryTarget := Boundary (left (R := R)) (right (R := R))

abbrev sharedBoundary : Map (apex arity cell M smallOld smallRight).total (BoundaryTarget (R := R)) :=
  (joint arity cell M smallOld smallRight).thenMap (targetBoundary (left (R := R)) (right (R := R)))

def sharedBoundaryKan : Kan Cofibrations.original (sharedBoundary arity cell M smallOld smallRight) :=
  ((iso (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)).symm.backwardLift
    ((matching (left (R := R)) (right (R := R))).thenMap (targetBoundary (left (R := R)) (right (R := R))))).liftKan
      (boundaryMatchingKan (left (R := R)) (right (R := R)) (Classical.choice R.cover.2).kan Y.family.kan)

abbrev boundaryIndex : Map (BoundaryTarget (R := R)) (arity.space R.apex.old) :=
  (normalized (left (R := R)) (right (R := R))).thenMap (normalProject arity cell R)

abbrev boundaryNew : Map (BoundaryTarget (R := R)) (target arity cell M).total :=
  (normalized (left (R := R)) (right (R := R))).thenMap (nameNew arity cell M).value

abbrev boundaryOld : Map (BoundaryTarget (R := R)) R.apex.total := original (left (R := R)) (right (R := R))

abbrev boundaryEnds := comparisonEndpoints (left (R := R)) (right (R := R))

theorem boundary_coordinates {d : Nat} {p q : (BoundaryTarget (R := R)).At d}
    (new : (boundaryNew arity cell M).apply p = (boundaryNew arity cell M).apply q)
    (old : (boundaryOld (R := R)).apply p = (boundaryOld (R := R)).apply q) : p = q := by
  let e := iso (normalProject arity cell R) M.small
  exact Subtype.ext (Prod.ext ((e.forward_backward _).symm.trans
    ((congrArg e.forward.apply new).trans (e.forward_backward _))) old)

abbrev jointNew : Map (Joint (R := R)) (target arity cell M).total :=
  (targetNormalized (left (R := R)) (right (R := R))).thenMap (nameNew arity cell M).value

abbrev jointOld : Map (Joint (R := R)) R.apex.total := targetOriginal (left (R := R)) (right (R := R))

abbrev jointPath : Map (Joint (R := R)) (BrownMappingPaths.paths Y.total) :=
  targetPath (left (R := R)) (right (R := R))

theorem joint_new : (joint arity cell M smallOld smallRight).thenMap (jointNew arity cell M) =
    (toNew arity cell M smallOld smallRight).value := rfl

theorem joint_old : (joint arity cell M smallOld smallRight).thenMap (jointOld (R := R)) =
    (toOld arity cell M smallOld smallRight).value := rfl

theorem joint_coordinates {d : Nat} {p q : (Joint (R := R)).At d}
    (new : (jointNew arity cell M).apply p = (jointNew arity cell M).apply q)
    (old : (jointOld (R := R)).apply p = (jointOld (R := R)).apply q)
    (path : (jointPath (R := R)).apply p = (jointPath (R := R)).apply q) : p = q := by
  apply coordinates_injective (left (R := R)) (right (R := R)) _ old path
  let e := iso (normalProject arity cell R) M.small
  exact (e.forward_backward _).symm.trans
    ((congrArg e.forward.apply new).trans (e.forward_backward _))

theorem left_triangle :
    (toNew arity cell M smallOld smallRight).thenDo (normalLeft arity cell M.physicalLine M.small) =
      (toOld arity cell M smallOld smallRight).thenDo R.left := by
  apply Arrow.ext
  · exact (P.models.id_then _).trans (P.models.id_then _).symm
  · exact (congrArg (fun map : Map (physical arity cell R) (physical arity cell R) =>
      (((decodeApex arity cell M smallOld smallRight).value.thenMap
        (toNormalized (left (R := R)) (right (R := R)))).thenMap map).thenMap
          (towardLeft arity cell R).value) (encode_decode (normalProject arity cell R) M.small)).trans
      (congrArg (decodeApex arity cell M smallOld smallRight).value.thenMap
        (compareLeft (left (R := R)) (right (R := R))).symm)


abbrev originalRight := (toOld arity cell M smallOld smallRight).thenDo R.right
abbrev movedRight := (toNew arity cell M smallOld smallRight).thenDo (normalRight arity cell M.physicalLine M.small)

theorem same_earlier :
    (originalRight arity cell M smallOld smallRight).old =
      (movedRight arity cell M smallOld smallRight).old := rfl

private theorem original_earlier :
    (originalRight arity cell M smallOld smallRight).old = R.right.old :=
  P.models.id_then _

/-- The actual right comparison on the reified connector. Its base is
    the same old arrow as the two exact composites. -/
def compare : RelativeMapHomotopy
    ((apex arity cell M smallOld smallRight).project.thenMap
      (arity.change (originalRight arity cell M smallOld smallRight).old)) Y.project where
  line point := (compareRight (left (R := R)) (right (R := R))).line
    ((decodeApex arity cell M smallOld smallRight).value.apply point)
  lineAt point := ((compareRight (left (R := R)) (right (R := R))).lineAt
    ((decodeApex arity cell M smallOld smallRight).value.apply point)).trans
      (congrArg (fun q => (arity.space Y.old).restrict q CubeSub.weaken)
        ((congrArg (arity.change R.right.old).apply ((decodeApex arity cell M smallOld smallRight).over point)).trans
          (congrArg (fun f : P.models.Hom R.apex.old Y.old => (arity.change f).apply
            ((apex arity cell M smallOld smallRight).project.apply point))
            (original_earlier arity cell M smallOld smallRight).symm)))
  natural point sub := ((compareRight (left (R := R)) (right (R := R))).natural _ sub).trans
    (congrArg (compareRight (left (R := R)) (right (R := R))).line
      ((decodeApex arity cell M smallOld smallRight).value.natural point sub))

theorem joint_path {d : Nat} (p : (apex arity cell M smallOld smallRight).total.At d) :
    (jointPath (R := R)).apply ((joint arity cell M smallOld smallRight).apply p) =
      (compare arity cell M smallOld smallRight).line p := rfl

theorem sharedBoundary_ends :
    (sharedBoundary arity cell M smallOld smallRight).thenMap (boundaryEnds (R := R)) =
      endpointRequest (compare arity cell M smallOld smallRight) := by
  apply Map.equal_of_apply_eq
  intro d p
  have exactEnds := congrArg (fun m => m.apply ((joint arity cell M smallOld smallRight).apply p))
    (target_path_ends (left (R := R)) (right (R := R)))
  exact exactEnds.symm.trans (BrownMappingPathFibration.RelativeEnds.ext Y.project
    ((compare arity cell M smallOld smallRight).lineAt p) rfl)

theorem compare_lower_reads :
    ((compare arity cell M smallOld smallRight).atEnd false).value =
      (originalRight arity cell M smallOld smallRight).value :=
  congrArg (decodeApex arity cell M smallOld smallRight).value.thenMap
    (compare_lower (left (R := R)) (right (R := R)))

private theorem readsNew :
    (movedRight arity cell M smallOld smallRight).value =
      ((decodeApex arity cell M smallOld smallRight).value.thenMap
        (toNormalized (left (R := R)) (right (R := R)))).thenMap (towardRight arity cell R).value :=
  congrArg (fun map : Map (physical arity cell R) (physical arity cell R) =>
    (((decodeApex arity cell M smallOld smallRight).value.thenMap
      (toNormalized (left (R := R)) (right (R := R)))).thenMap map).thenMap
        (towardRight arity cell R).value) (encode_decode (normalProject arity cell R) M.small)

theorem compare_upper_reads :
    ((compare arity cell M smallOld smallRight).atEnd true).value =
      (movedRight arity cell M smallOld smallRight).value :=
  (congrArg (decodeApex arity cell M smallOld smallRight).value.thenMap
    (compare_upper (left (R := R)) (right (R := R)))).trans
    (readsNew arity cell M smallOld smallRight).symm

/-- The right homotopy on the actual small connector is stationary on
    its entire name, by the exact terminal face of the reversed square. -/
theorem stationary :
    FixesAttachment (attachment arity cell) Y (originalRight arity cell M smallOld smallRight).old
      (compare arity cell M smallOld smallRight) := by
  intro d p
  have decoded :
      (decodeApex arity cell M smallOld smallRight).value.apply
        ((apex arity cell M smallOld smallRight).name.value.apply p) = (named arity cell M).apply p.swap :=
    (iso (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)).forward_backward
      ((named arity cell M).apply p.swap)
  have const := congrArg (fun m => m.apply p.swap)
    (coherentName_still (left (R := R)) (right (R := R)) (rawName arity cell R.apex) M.physicalLine M.physicalStarts)
  have value : R.right.value.apply (R.apex.name.value.apply p) =
      (((attachment arity cell).map (originalRight arity cell M smallOld smallRight).old).value.thenMap Y.name.value).apply p :=
    (congrArg (fun m => m.apply p) R.right.reads).trans
      (congrArg (fun f : P.models.Hom R.apex.old Y.old =>
          Y.name.value.apply (((attachment arity cell).map f).value.apply p))
        (original_earlier arity cell M smallOld smallRight).symm)
  exact (congrArg (compareRight (left (R := R)) (right (R := R))).line decoded).trans
    (const.trans (congrArg (fun q => Y.total.restrict q CubeSub.weaken) value))

section ChosenLeft

open SignatureNativeJointAnchorChoice (anchorKan)

variable (keepLeft : (left (R := R)).Preserves R.apex.family.kan X.family.kan)

private abbrev mutualKan : Kan Cofibrations.original (proj arity (R := R)) :=
  anchorKan (left (R := R)) (right (R := R)) R.apex.family.kan X.family.kan Y.family.kan
    (Classical.choice R.cover.2) keepLeft

/-- The same small anchor, with a common chosen operation that projects
    to both actual apices when the original left leg preserves Kan. -/
def coherentApex : Model (attachment arity cell) :=
  nameModel arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (mutualKan arity cell keepLeft) (nameTerm arity cell M)

/-- Recover the original raw comparison coordinates from the coherent
    reification. The chosen operation is transported through this map. -/
def coherentDecode : FamilyMap (coherentApex arity cell M smallOld smallRight keepLeft).project
    (SignatureNativeJointAnchorChoice.anchorOver (left (R := R)) (right (R := R))) (Map.identityMap _) :=
  decode (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)

theorem coherentDecode_preserves :
    (coherentDecode arity cell M smallOld smallRight keepLeft).Preserves
      (coherentApex arity cell M smallOld smallRight keepLeft).family.kan (mutualKan arity cell keepLeft) :=
  decode_preserves (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight) (mutualKan arity cell keepLeft)

def coherentNew : Arrow (coherentApex arity cell M smallOld smallRight keepLeft) (target arity cell M) :=
  nameArrow arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (mutualKan arity cell keepLeft) (nameTerm arity cell M) (P.models.id R.apex.old) (intoNew arity cell M)
    (readNew_name arity cell M)

def coherentOld : Arrow (coherentApex arity cell M smallOld smallRight keepLeft) R.apex :=
  nameArrow arity cell R.apex.old (proj arity (R := R)) (smallAnchor arity cell M smallOld smallRight)
    (mutualKan arity cell keepLeft) (nameTerm arity cell M) (P.models.id R.apex.old) (intoOld arity cell (R := R))
    (readOld_name arity cell M)

theorem coherentNew_preserves : (coherentNew arity cell M smallOld smallRight keepLeft).display.value.Preserves
    (coherentApex arity cell M smallOld smallRight keepLeft).family.kan (target arity cell M).family.kan :=
  nameArrow_preserves _ _ _ _ _ _ _ _ _ _ (intoNew_preserves arity cell M _
    (SignatureNativeJointAnchorChoice.toNew_preserves (left (R := R)) (right (R := R)) R.apex.family.kan
      X.family.kan Y.family.kan (Classical.choice R.cover.2) keepLeft))

private theorem coherent_rawOld : (intoOld arity cell (R := R)).Preserves
    (mutualKan arity cell keepLeft) R.apex.family.kan := by
  let old := SignatureNativeJointAnchorChoice.toOld (left (R := R)) (right (R := R))
  intro d box allowed
  have rewriteBox : old.mapBox box = (intoOld arity cell (R := R)).mapBox box :=
    Box.ext_components (left := old.mapBox box) (right := (intoOld arity cell (R := R)).mapBox box)
      (congrArg (fun map => map.apply box.parameter) (arity.change_id R.apex.old)).symm rfl rfl (fun _ _ _ => rfl)
  exact (SignatureNativeJointAnchorChoice.toOld_preserves (left (R := R)) (right (R := R)) R.apex.family.kan
    X.family.kan Y.family.kan (Classical.choice R.cover.2) keepLeft box allowed).trans
      (R.apex.family.kan.compose_equal rewriteBox allowed allowed)

theorem coherentOld_preserves : (coherentOld arity cell M smallOld smallRight keepLeft).display.value.Preserves
    (coherentApex arity cell M smallOld smallRight keepLeft).family.kan R.apex.family.kan :=
  nameArrow_preserves _ _ _ _ _ _ _ _ _ _ (coherent_rawOld arity cell keepLeft)

theorem coherentNew_marked : Marked (attachment arity cell) (coherentNew arity cell M smallOld smallRight keepLeft) :=
  nameArrow_marked _ _ _ _ _ _ _ _ _ _ (P.identityMarked _) (newMatch arity cell M)

theorem coherent_left : (coherentNew arity cell M smallOld smallRight keepLeft).thenDo
    (normalLeft arity cell M.physicalLine M.small) = (coherentOld arity cell M smallOld smallRight keepLeft).thenDo R.left := by
  apply Arrow.ext
  · have old := congrArg (fun f : Arrow (apex arity cell M smallOld smallRight) X => f.old)
      (left_triangle arity cell M smallOld smallRight)
    exact old
  · have value := congrArg (fun f : Arrow (apex arity cell M smallOld smallRight) X => f.value)
      (left_triangle arity cell M smallOld smallRight)
    exact value

end ChosenLeft

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorConnector
