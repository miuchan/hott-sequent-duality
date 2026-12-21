import CubicalSignatureNativeSmallAttachmentRoofConnectorModels
import CubicalSignatureNativeSmallAttachmentMovingRoofs

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPhysicalMotion

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Roof Normalization physical paired geometricName normalProject physicalKan towardLeft towardRight)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel normalLeft normalRight normalRoof)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move)
open SignatureNativeSmallAttachmentMovingRoofs (fixed endLeg roof)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel)
open SignatureNativeSmallKanDisplay (decode encode encode_decode iso)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentMovingNames (endModel)
open SignatureNativeJointMappingPathFactorization (graph_forget)

universe u

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (R : Roof arity cell (X := X) (Y := Y)) (small : Small.{u} (physical arity cell R))

/-- The physical graph name installed on the original path display. -/
def startTerm : FamilyMap (snd cell (arity.space R.apex.old)) (normalProject arity cell R) (Map.identityMap _) where
  value := geometricName arity cell R
  over point :=
    (congrArg (fun map : Map R.apex.total R.apex.total => R.apex.project.apply (map.apply (R.apex.name.value.apply point.swap)))
      (graph_forget R.right.display.value)).trans (R.apex.name.over point.swap)

def reified : Model (attachment arity cell) :=
  nameModel arity cell R.apex.old (normalProject arity cell R) small (physicalKan arity cell R)
    (startTerm arity cell R)

private abbrev chart := decode (normalProject arity cell R) small

variable
  (line : RelativeMapHomotopy ((attachment arity cell).project (reified arity cell R small).old)
    (reified arity cell R small).project)

private abbrev onPhysical {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :=
  (chart arity cell R small).value.apply (line.line point.swap)

private theorem physical_index {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :
    (normalProject arity cell R).apply (onPhysical arity cell R small line point) =
      (arity.space R.apex.old).restrict ((normalProject arity cell R).apply
        ((geometricName arity cell R).apply point)) CubeSub.weaken :=
  ((chart arity cell R small).over _).trans
    ((line.lineAt point.swap).trans
      (congrArg (fun parameter => (arity.space R.apex.old).restrict parameter CubeSub.weaken)
        ((startTerm arity cell R).over point).symm))

variable
  (heldLeft : ∀ {d} (point : (Product cell (arity.space R.apex.old)).At d),
    (towardLeft arity cell R).value.apply (onPhysical arity cell R small line point) =
      X.total.restrict ((towardLeft arity cell R).value.apply
        ((geometricName arity cell R).apply point)) CubeSub.weaken)
  (heldRight : ∀ {d} (point : (Product cell (arity.space R.apex.old)).At d),
    (towardRight arity cell R).value.apply (onPhysical arity cell R small line point) =
      Y.total.restrict ((towardRight arity cell R).value.apply
        ((geometricName arity cell R).apply point)) CubeSub.weaken)

/-- The reified stationary name is a line over the whole physical
    pair, including the unchanged apex parameter. -/
def physicalMotion : Normalization arity cell R where
  line := onPhysical arity cell R small line
  natural point sub := ((chart arity cell R small).value.natural (line.line point.swap) sub.lift).trans
    (congrArg (chart arity cell R small).value.apply (line.natural point.swap sub))
  lineAt point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (heldRight point) (physical_index arity cell R small line point)))
    (Subtype.ext (Prod.ext (heldLeft point) (physical_index arity cell R small line point))))

theorem physical_end (side : Bool) :
    ((physicalMotion arity cell R small line heldLeft heldRight).atEnd side).value =
      swap.thenMap
        (((line.atEnd side).value).thenMap (chart arity cell R small).value) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (chart arity cell R small).value.natural (line.line point.swap) (CubeSub.close side)

theorem physical_start (starts : (line.atEnd false).value = (reified arity cell R small).name.value) :
    ((physicalMotion arity cell R small line heldLeft heldRight).atEnd false).value = geometricName arity cell R :=
  (physical_end arity cell R small line heldLeft heldRight false).trans
    (Map.equal_of_apply_eq fun point =>
      (congrArg (fun map : Map ((attachment arity cell).total R.apex.old) (reified arity cell R small).total =>
        (chart arity cell R small).value.apply (map.apply point.swap)) starts).trans
        ((iso (normalProject arity cell R) small).forward_backward ((geometricName arity cell R).apply point)))

/-- The upper reified endpoint has the same display and whole name as
    the normalized physical roof used to build the refinement connector. -/
theorem physical_upper :
    normalModel arity cell (physicalMotion arity cell R small line heldLeft heldRight) small =
      endModel (attachment arity cell) (reified arity cell R small) line true := by
  apply congrArg (Model.mk (reified arity cell R small).display)
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map : Map (Product cell (arity.space R.apex.old)) (physical arity cell R) =>
      (encode (normalProject arity cell R) small).value.apply (map.apply point.swap))
    (physical_end arity cell R small line heldLeft heldRight true)).trans
    ((iso (normalProject arity cell R) small).backward_forward ((line.atEnd true).value.apply point))

private theorem arrows_heq {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {a : SignatureNativeSmallAttachmentModels.Attachment arity} {Z Z' T : Model a}
    {first : Arrow Z T} {next : Arrow Z' T} (same : Z = Z')
    (old : HEq first.old next.old) (value : HEq first.value next.value) : HEq first next := by
  cases same
  exact heq_of_eq (Arrow.ext (eq_of_heq old) (eq_of_heq value))

private theorem roof_eq {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {a : SignatureNativeSmallAttachmentModels.Attachment arity} {X Y : Model a}
    {first next : Cocycle (D := category a) (Marked a) X Y}
    (same : first.apex = next.apex) (left : HEq first.left next.left)
    (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases same
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

section Stationary

variable (starts : (line.atEnd false).value = (reified arity cell R small).name.value)

abbrev reifiedMotion : Motion (attachment arity cell) :=
  ⟨reified arity cell R small, line, starts⟩

private theorem fixed_line {Z : Model (attachment arity cell)}
    (leg : Move (reifiedMotion arity cell R small line starts) (fixed Z))
    {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :
    leg.start.value.apply (line.line point.swap) =
      Z.total.restrict (leg.start.value.apply ((reified arity cell R small).name.value.apply point.swap)) CubeSub.weaken := by
  have fixedImage := congrArg (fun map => map.apply point.swap) leg.reads
  exact fixedImage.trans (congrArg (fun map : Map ((attachment arity cell).total R.apex.old) Z.total =>
    Z.total.restrict (map.apply point.swap) CubeSub.weaken) leg.start.reads.symm)

private theorem decode_start {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :
    (chart arity cell R small).value.apply ((reified arity cell R small).name.value.apply point.swap) =
      (geometricName arity cell R).apply point :=
  (iso (normalProject arity cell R) small).forward_backward ((geometricName arity cell R).apply point)

variable
  (left : Move (reifiedMotion arity cell R small line starts) (fixed X))
  (right : Move (reifiedMotion arity cell R small line starts) (fixed Y))
  (left_exact : left.start.value = (chart arity cell R small).value.thenMap (towardLeft arity cell R).value)
  (right_exact : right.start.value = (chart arity cell R small).value.thenMap (towardRight arity cell R).value)

include starts left left_exact in
theorem held_left {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :
    (towardLeft arity cell R).value.apply (onPhysical arity cell R small line point) =
      X.total.restrict ((towardLeft arity cell R).value.apply ((geometricName arity cell R).apply point)) CubeSub.weaken := by
  let name := (reified arity cell R small).name.value.apply point.swap
  have exactLine := congrArg (fun map : Map (reified arity cell R small).total X.total =>
    map.apply (line.line point.swap)) left_exact
  have exactStart := congrArg (fun map : Map (reified arity cell R small).total X.total =>
    map.apply name) left_exact
  exact exactLine.symm.trans ((fixed_line arity cell R small line starts left point).trans
    (congrArg (fun value => X.total.restrict value CubeSub.weaken)
      (exactStart.trans (congrArg (towardLeft arity cell R).value.apply (decode_start arity cell R small point)))))

include starts right right_exact in
theorem held_right {d : Nat} (point : (Product cell (arity.space R.apex.old)).At d) :
    (towardRight arity cell R).value.apply (onPhysical arity cell R small line point) =
      Y.total.restrict ((towardRight arity cell R).value.apply ((geometricName arity cell R).apply point)) CubeSub.weaken := by
  let name := (reified arity cell R small).name.value.apply point.swap
  have exactLine := congrArg (fun map : Map (reified arity cell R small).total Y.total =>
    map.apply (line.line point.swap)) right_exact
  have exactStart := congrArg (fun map : Map (reified arity cell R small).total Y.total =>
    map.apply name) right_exact
  exact exactLine.symm.trans ((fixed_line arity cell R small line starts right point).trans
    (congrArg (fun value => Y.total.restrict value CubeSub.weaken)
      (exactStart.trans (congrArg (towardRight arity cell R).value.apply (decode_start arity cell R small point)))))

/-- Read the native stationary motion in the original two physical coordinates. -/
abbrev fromStationary : Normalization arity cell R :=
  physicalMotion arity cell R small line
    (held_left arity cell R small line starts left left_exact)
    (held_right arity cell R small line starts right right_exact)

variable (leftOld : left.start.old = R.left.old) (rightOld : right.start.old = R.right.old)
  (mark : Marked (attachment arity cell) left.start)

private abbrev normal := fromStationary arity cell R small line starts left right left_exact right_exact

include leftOld rightOld in
/-- The common-refinement construction uses precisely the reified roof
    at the upper endpoint of the stationary motion, including both legs. -/
theorem upper_roof :
    normalRoof arity cell (normal arity cell R small line starts left right left_exact right_exact) small =
      roof left right mark true := by
  have same := physical_upper arity cell R small line
    (held_left arity cell R small line starts left left_exact)
    (held_right arity cell R small line starts right right_exact)
  apply roof_eq same
  · exact arrows_heq same (heq_of_eq leftOld.symm) (heq_of_eq left_exact.symm)
  · exact arrows_heq same (heq_of_eq rightOld.symm) (heq_of_eq right_exact.symm)

end Stationary

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPhysicalMotion
