import CubicalSignatureNativeSmallAttachmentPhysicalRefinement

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentReifyPhysicalMotion

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Normalization physical geometricName normalProject physicalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion (reified startTerm reifiedMotion)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingRoofs (stationaryMove)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow nameArrow_marked)
open SignatureNativeJointMappingPathFactorization (graph_left graph_right refinedLeftUniform)
open SignatureNativeSmallKanDisplay (encode decode iso)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (R : Roof arity cell (X := X) (Y := Y)) (small : Small.{u} (physical arity cell R))

private abbrev writePath := (encode (normalProject arity cell R) small).value
private abbrev readPath := (decode (normalProject arity cell R) small).value

private theorem left_reads :
    (geometricName arity cell R).thenMap (towardLeft arity cell R).value =
      (tensor (Map.identityMap cell) (arity.change R.left.old)).thenMap (swap.thenMap X.name.value) :=
  (congrArg (swap.thenMap R.apex.name.value).thenMap (graph_left R.left.display.value R.right.display.value)).trans
    (congrArg swap.thenMap R.left.reads)

private theorem right_reads :
    (geometricName arity cell R).thenMap (towardRight arity cell R).value =
      (tensor (Map.identityMap cell) (arity.change R.right.old)).thenMap (swap.thenMap Y.name.value) :=
  (congrArg (swap.thenMap R.apex.name.value).thenMap (graph_right R.right.display.value)).trans
    (congrArg swap.thenMap R.right.reads)

private def leftArrow : Arrow (reified arity cell R small) X :=
  nameArrow arity cell R.apex.old (normalProject arity cell R) small (physicalKan arity cell R)
    (startTerm arity cell R) R.left.old (towardLeft arity cell R) (left_reads arity cell R)

private def rightArrow : Arrow (reified arity cell R small) Y :=
  nameArrow arity cell R.apex.old (normalProject arity cell R) small (physicalKan arity cell R)
    (startTerm arity cell R) R.right.old (towardRight arity cell R) (right_reads arity cell R)

private theorem left_marked : Marked (attachment arity cell) (leftArrow arity cell R small) :=
  nameArrow_marked arity cell R.apex.old (normalProject arity cell R) small (physicalKan arity cell R)
    (startTerm arity cell R) R.left.old (towardLeft arity cell R) (left_reads arity cell R)
    R.cover.1 (refinedLeftUniform R.left.display.value R.right.display.value (Classical.choice R.cover.2) Y.family.kan)

variable (line : Normalization arity cell R)
  (starts : (line.atEnd false).value = geometricName arity cell R)

private def reifyLine :
    RelativeMapHomotopy ((attachment arity cell).project (reified arity cell R small).old)
      (reified arity cell R small).project where
  line point := (writePath arity cell R small).apply (line.line point.swap)
  natural point sub := ((writePath arity cell R small).natural (line.line point.swap) sub.lift).trans
    (congrArg (writePath arity cell R small).apply (line.natural point.swap sub))
  lineAt point :=
    (congrArg (fun pair => pair.val.2.val.2) (line.lineAt point.swap)).trans
      (congrArg (fun parameter => (arity.space R.apex.old).restrict parameter CubeSub.weaken)
        ((startTerm arity cell R).over point.swap))

include starts in
private theorem reifyStarts :
    ((reifyLine arity cell R small line).atEnd false).value = (reified arity cell R small).name.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((writePath arity cell R small).natural (line.line point.swap) (CubeSub.close false)).trans
    (congrArg (fun raw : Map (Product cell (arity.space R.apex.old)) (physical arity cell R) =>
      (writePath arity cell R small).apply (raw.apply point.swap)) starts)

include starts in
/-- Reify a physical line over the entire joint matching pair. Both legs
    stay literally fixed in their original arities and names. -/
def reify : ReifiedMotion arity cell R where
  small := small
  line := reifyLine arity cell R small line
  starts := reifyStarts arity cell R small line starts
  left := stationaryMove (leftArrow arity cell R small) fun {_d} point =>
    (congrArg (towardLeft arity cell R).value.apply
      ((iso (normalProject arity cell R) small).forward_backward (line.line point.swap))).trans
      ((congrArg (fun pair => pair.val.2.val.1) (line.lineAt point.swap)).trans
        (congrArg (fun value => X.total.restrict value CubeSub.weaken)
          (congrArg (fun map => map.apply point.swap) (left_reads arity cell R))))
  right := stationaryMove (rightArrow arity cell R small) fun {_d} point =>
    (congrArg (towardRight arity cell R).value.apply
      ((iso (normalProject arity cell R) small).forward_backward (line.line point.swap))).trans
      ((congrArg (fun pair => pair.val.1.val.1) (line.lineAt point.swap)).trans
        (congrArg (fun value => Y.total.restrict value CubeSub.weaken)
          (congrArg (fun map => map.apply point.swap) (right_reads arity cell R))))
  left_map := rfl
  right_map := rfl
  left_old := rfl
  right_old := rfl
  mark := left_marked arity cell R small

private theorem line_ext {A B C : Context.{u}} {source : Map A C} {target : Map B C}
    {first last : RelativeMapHomotopy source target}
    (same : (@first.line) = (@last.line)) : first = last := by
  cases first
  cases last
  cases same
  rfl

include starts in
theorem physical_reads :
    (reify arity cell R small line starts).physicalLine = line := by
  have every : ∀ {d} (point : (Product cell (arity.space R.apex.old)).At d),
      (reify arity cell R small line starts).physicalLine.line point = line.line point :=
    fun point => (iso (normalProject arity cell R) small).forward_backward (line.line point)
  have same :
      (@(reify arity cell R small line starts).physicalLine.line) = (@line.line) := by
    funext d point
    exact every point
  exact line_ext same

include starts in
/-- The reified upper roof is the original physical normalized roof. -/
theorem upper_reads :
    (reify arity cell R small line starts).upper = normalRoof arity cell line small :=
  ((reify arity cell R small line starts).upper_eq).symm.trans
    (congrArg (fun value => normalRoof arity cell value small) (physical_reads arity cell R small line starts))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentReifyPhysicalMotion
