import CubicalSignatureNativeExteriorRoofCompletion
import CubicalSignatureNativeStationaryJointPathCoherence
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeExteriorStationaryRoof

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeSmallAttachmentRoofConnector (Marks Roof)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeExteriorRoofCompletion (Completion projection chosen name left_marked)
open SignatureNativeRoofExteriorProfiles (index)
open SignatureNativeSmallKanDisplay (encode decode iso)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_marked rawMatch)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

/-- A literal stationary name change on the full raw exterior completion.
    The relative Kan operation and the two exterior legs are unchanged. -/
structure Vertex where
  original : Roof arity cell (X := X) (Y := Y)
  done : Completion arity cell original
  line : RelativeMapHomotopy ((name arity cell done).value.thenMap done.over) done.over
  starts : (line.atEnd false).value = (name arity cell done).value

variable {arity cell} (V : Vertex arity cell (X := X) (Y := Y))

abbrev old := V.original.apex.old
abbrev joint := V.done.over
abbrev exterior := index arity cell V.original
abbrev whole := SignatureNativeStationaryJointPath.project (joint V) (exterior V)
abbrev size := SignatureNativeStationaryJointPath.small (joint V) V.done.small
abbrev chosenPath := SignatureNativeStationaryJointPath.kan (joint V) (exterior V) V.done.kan
  (SignatureNativeRoofExteriorProfiles.kan arity cell V.original)

abbrev rawName := SignatureNativeStationaryJointPath.name (joint V) (name arity cell V.done).value V.line V.starts

def term : FamilyMap (snd cell (arity.space (old V))) (whole V) (Map.identityMap _) where
  value := rawName V
  over point := (name arity cell V.done).over point

def endName (side : Bool) : FamilyMap (snd cell (arity.space (old V)))
    (projection arity cell V.done) (Map.identityMap _) where
  value := (V.line.atEnd side).value
  over point := (congrArg (exterior V).apply ((V.line.atEnd side).over point)).trans ((name arity cell V.done).over point)

def endModel (side : Bool) : Model (attachment arity cell) :=
  nameModel arity cell (old V) (projection arity cell V.done) V.done.small (chosen arity cell V.done) (endName V side)

def apex : Model (attachment arity cell) :=
  nameModel arity cell (old V) (whole V) (size V) (chosenPath V) (term V)

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private abbrev evaluate (side : Bool) := SignatureNativeStationaryJointPath.exterior (joint V) (exterior V) side

private def evaluationMove (side : Bool) : FamilyMap (whole V) (endModel V side).project
    (arity.change (P.models.id (old V))) where
  value := (evaluate V side).value.thenMap (encode (projection arity cell V.done) V.done.small).value
  over point := ((evaluate V side).over point).trans
    (congrArg (fun m => m.apply ((whole V).apply point)) (arity.change_id (old V))).symm

private theorem evaluation_reads (side : Bool) : (term V).value.thenMap (evaluationMove V side).value =
    (tensor (Map.identityMap cell) (arity.change (P.models.id (old V)))).thenMap (swap.thenMap (endModel V side).name.value) :=
  (congrArg (fun f => f.thenMap (encode (projection arity cell V.done) V.done.small).value)
    (SignatureNativeStationaryJointPath.name_evaluate (joint V) (name arity cell V.done).value V.line V.starts side)).trans
    (Map.equal_of_apply_eq fun {d} (point : (Product cell (arity.space (old V))).At d) =>
      (congrArg (fun q => (endModel V side).name.value.apply (q, point.1))
        (congrArg (fun m => m.apply point.2) (arity.change_id (old V)))).symm)

/-- Both evaluations are literal maps to the two renamed copies of the same exterior completion. -/
def endpoint (side : Bool) : Arrow (apex V) (endModel V side) :=
  nameArrow arity cell (old V) (whole V) (size V) (chosenPath V) (term V) (P.models.id (old V))
    (evaluationMove V side) (evaluation_reads V side)

theorem endpoint_marked (side : Bool) : Marked (attachment arity cell) (endpoint V side) := by
  let outside := projection arity cell V.done
  let make := encode outside V.done.small
  let read := decode outside V.done.small
  let change := arity.change (P.models.id (old V))
  let target := (endModel V side).project
  let recover := (change.pullbackProjection target).thenMap read.value
  let rename : Map V.done.total (change.pullback target) := {
    apply p := ⟨(make.value.apply p, outside.apply p),
      congrArg (fun m => m.apply (outside.apply p)) (arity.change_id (old V))⟩
    natural p sub := Subtype.ext (Prod.ext (make.value.natural p sub) (outside.natural p sub)) }
  refine nameArrow_marked arity cell (old V) (whole V) (size V) (chosenPath V) (term V) (target := endModel V side) (P.models.id (old V))
    (evaluationMove V side) (evaluation_reads V side) (P.identityMarked (old V)) ?_
  exact UniformFillers.retract (larger := (evaluate V side).value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := recover
      backBase := rename
      intoSquare p := ((iso outside V.done.small).forward_backward ((evaluate V side).value.apply p)).symm
      backSquare p := Subtype.ext (Prod.ext rfl ((evaluate V side).over p).symm)
      domainCancel _ := rfl
      baseCancel p := Subtype.ext (Prod.ext ((iso outside V.done.small).backward_forward p.val.1)
        ((read.over p.val.1).trans
          (p.property.symm.trans (congrArg (fun m => m.apply p.val.2) (arity.change_id (old V)))))) }
    (SignatureNativeStationaryJointPath.uniform (joint V) V.done.kan side)

theorem endpoint_preserves (side : Bool) :
    (endpoint V side).display.value.Preserves (apex V).family.kan (endModel V side).family.kan := by
  intro d box allowed
  let sourceRead := decode (whole V) (size V)
  let targetRead := decode (projection arity cell V.done) V.done.small
  let chart := iso (projection arity cell V.done) V.done.small
  let move := (endpoint V side).display.value
  let raw := evaluate V side
  have reads {d' : Nat} (p : (apex V).total.At d') : targetRead.value.apply (move.value.apply p) = raw.value.apply (sourceRead.value.apply p) :=
    chart.forward_backward (raw.value.apply (sourceRead.value.apply p))
  have boxes : targetRead.mapBox (move.mapBox box) = raw.mapBox (sourceRead.mapBox box) :=
    Box.ext_components (congrArg (fun m => m.apply box.parameter) (arity.change_id (old V))) rfl (reads box.cap)
      (fun sub active _ => reads (box.side.value sub active))
  have rawCheck := SignatureNativeStationaryJointPath.exterior_preserves (joint V) (exterior V) V.done.kan
    (SignatureNativeRoofExteriorProfiles.kan arity cell V.original) side (sourceRead.mapBox box) allowed
  have result := (reads ((apex V).family.kan.compose box allowed)).trans
    ((congrArg raw.value.apply (SignatureNativeSmallKanDisplay.decode_preserves (whole V) (size V) (chosenPath V) box allowed)).trans
      (rawCheck.trans (((chosen arity cell V.done).compose_equal boxes.symm allowed allowed).trans
        (SignatureNativeSmallKanDisplay.decode_preserves (projection arity cell V.done) V.done.small
          (chosen arity cell V.done) (move.mapBox box) allowed).symm)))
  exact (chart.backward_forward _).symm.trans ((congrArg chart.backward.apply result).trans (chart.backward_forward _))

private theorem end_fixed {T : Context.{u}} (leg : Map (SignatureNativeRoofExteriorProfiles.Profile arity cell V.original) T)
    (side : Bool) : (endName V side).value.thenMap ((joint V).thenMap leg) =
      (name arity cell V.done).value.thenMap ((joint V).thenMap leg) :=
  Map.equal_of_apply_eq fun point => congrArg leg.apply ((V.line.atEnd side).over point)

private abbrev leftValue := (SignatureNativeRoofExteriorProfiles.left arity cell V.original)
private abbrev rightValue := (SignatureNativeRoofExteriorProfiles.right arity cell V.original)

private def rawLeft : FamilyMap (projection arity cell V.done) X.project (arity.change V.original.left.old) :=
  (⟨(joint V), fun _ => rfl⟩ : FamilyMap (projection arity cell V.done) (exterior V) (Map.identityMap _)).thenFamily (leftValue V)

private def rawRight : FamilyMap (projection arity cell V.done) Y.project (arity.change V.original.right.old) :=
  (⟨(joint V), fun _ => rfl⟩ : FamilyMap (projection arity cell V.done) (exterior V) (Map.identityMap _)).thenFamily (rightValue V)

private theorem left_reads (side : Bool) : (endName V side).value.thenMap (rawLeft V).value =
    (tensor (Map.identityMap cell) (arity.change V.original.left.old)).thenMap (swap.thenMap X.name.value) :=
  (end_fixed V (leftValue V).value side).trans
    ((congrArg (fun m => ((swap.thenMap V.original.apex.name.value).thenMap m).thenMap (leftValue V).value) V.done.reads).trans
      (congrArg swap.thenMap V.original.left.reads))

private theorem right_reads (side : Bool) : (endName V side).value.thenMap (rawRight V).value =
    (tensor (Map.identityMap cell) (arity.change V.original.right.old)).thenMap (swap.thenMap Y.name.value) :=
  (end_fixed V (rightValue V).value side).trans
    ((congrArg (fun m => ((swap.thenMap V.original.apex.name.value).thenMap m).thenMap (rightValue V).value) V.done.reads).trans
      (congrArg swap.thenMap V.original.right.reads))

def left (side : Bool) : Arrow (endModel V side) X :=
  nameArrow arity cell (old V) (projection arity cell V.done) V.done.small (chosen arity cell V.done) (endName V side)
    V.original.left.old (rawLeft V) (left_reads V side)

def right (side : Bool) : Arrow (endModel V side) Y :=
  nameArrow arity cell (old V) (projection arity cell V.done) V.done.small (chosen arity cell V.done) (endName V side)
    V.original.right.old (rawRight V) (right_reads V side)

def endRoof (side : Bool) : Roof arity cell (X := X) (Y := Y) :=
  ⟨endModel V side, left V side, right V side, left_marked arity cell V.done⟩

theorem left_preserves (side : Bool) :
    (left V side).display.value.Preserves (endModel V side).family.kan X.family.kan :=
  SignatureNativeExteriorRoofCompletion.left_preserves arity cell V.done

theorem right_preserves (side : Bool) :
    (right V side).display.value.Preserves (endModel V side).family.kan Y.family.kan :=
  SignatureNativeExteriorRoofCompletion.right_preserves arity cell V.done

theorem right_marked (side : Bool) (mark : Marked (attachment arity cell) V.original.right) :
    Marked (attachment arity cell) (right V side) :=
  SignatureNativeExteriorRoofCompletion.right_marked arity cell V.done mark

theorem end_display (side : Bool) :
    (endModel V side).display = (SignatureNativeExteriorRoofCompletion.model arity cell V.done).display := rfl

theorem lower_model : endModel V false = SignatureNativeExteriorRoofCompletion.model arity cell V.done :=
  congrArg (nameModel arity cell (old V) (projection arity cell V.done) V.done.small (chosen arity cell V.done))
    (FamilyMap.equal_of_value_eq (fun point => congrArg (fun f => f.apply point) V.starts))

private theorem roofEq {A B : Roof arity cell (X := X) (Y := Y)} (apex : A.apex = B.apex)
    (left : HEq A.left B.left) (right : HEq A.right B.right) : A = B := by
  cases A
  cases B
  cases apex
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

private theorem legEq {A B T : Model (attachment arity cell)} {f : Arrow A T} {g : Arrow B T}
    (apex : A = B) (prior : HEq f.old g.old) (read : HEq f.value g.value) : HEq f g := by
  cases apex
  exact heq_of_eq (Arrow.ext (eq_of_heq prior) (eq_of_heq read))

private theorem modelEq {A B : Model (attachment arity cell)} (display : A.display = B.display)
    (name : HEq A.name.value B.name.value) : A = B := by
  cases A
  cases B
  cases display
  have equal := FamilyMap.equal_of_value_eq (fun p => congrArg (fun f => f.apply p) (eq_of_heq name))
  cases equal
  rfl

/-- Read an endpoint as an already selected model from the identical
    display and exact name. -/
theorem end_model_of_reads (side : Bool) (target : Model (attachment arity cell))
    (display : (endModel V side).display = target.display)
    (name : HEq (endModel V side).name.value target.name.value) : endModel V side = target :=
  modelEq display name

/-- When a selected endpoint has the same literals on both legs, it
    is exactly this geometric roof. -/
theorem end_roof_of_reads (side : Bool) (target : Roof arity cell (X := X) (Y := Y))
    (display : (endModel V side).display = target.apex.display)
    (name : HEq (endModel V side).name.value target.apex.name.value)
    (left_old : HEq (left V side).old target.left.old) (left_read : HEq (left V side).value target.left.value)
    (right_old : HEq (right V side).old target.right.old) (right_read : HEq (right V side).value target.right.value) :
    endRoof V side = target :=
  let apex := end_model_of_reads V side target.apex display name
  roofEq apex (legEq apex left_old left_read) (legEq apex right_old right_read)

/-- The lower endpoint is the original completed roof, with its actual chosen display and legs. -/
theorem lower_roof : endRoof V false = SignatureNativeExteriorRoofCompletion.completed arity cell V.done :=
  roofEq (lower_model V) (legEq (lower_model V) HEq.rfl HEq.rfl) (legEq (lower_model V) HEq.rfl HEq.rfl)

private theorem leg_fixed {T : Context.{u}} (value : Map (SignatureNativeRoofExteriorProfiles.Profile arity cell V.original) T)
    (side : Bool) : (evaluate V side).value.thenMap ((joint V).thenMap value) =
      (evaluate V false).value.thenMap ((joint V).thenMap value) :=
  Map.equal_of_apply_eq fun point => congrArg value.apply
    (((SignatureNativeStationaryJointPath.evaluate (joint V) side).over point).trans
      ((SignatureNativeStationaryJointPath.evaluate (joint V) false).over point).symm)

private theorem endpoint_leg {T : Context.{u}} (p : (apex V).total.At d) (side : Bool) (value : Map V.done.total T) :
    value.apply ((decode (projection arity cell V.done) V.done.small).value.apply ((endpoint V side).value.apply p)) =
      value.apply ((evaluate V side).value.apply ((decode (whole V) (size V)).value.apply p)) :=
  congrArg value.apply ((iso (projection arity cell V.done) V.done.small).forward_backward _)

def bridge : Roof arity cell (X := X) (Y := Y) :=
  ⟨apex V, (endpoint V false).thenDo (left V false), (endpoint V false).thenDo (right V false),
    (hypercovers (attachment arity cell)).composition (endpoint_marked V false) (endRoof V false).cover⟩

/-- Both strict triangles hold on the same raw stationary path, since all exterior coordinates are fixed. -/
def evaluation (side : Bool) : Cocycle.Refinement (@Marks K P arity cell) (bridge V) (endRoof V side) where
  value := endpoint V side
  left := Arrow.ext rfl (Map.equal_of_apply_eq fun p =>
    (endpoint_leg V p side (rawLeft V).value).trans
      ((congrArg (fun f => f.apply ((decode (whole V) (size V)).value.apply p)) (leg_fixed V (leftValue V).value side)).trans
        (endpoint_leg V p false (rawLeft V).value).symm))
  right := Arrow.ext rfl (Map.equal_of_apply_eq fun p =>
    (endpoint_leg V p side (rawRight V).value).trans
      ((congrArg (fun f => f.apply ((decode (whole V) (size V)).value.apply p)) (leg_fixed V (rightValue V).value side)).trans
        (endpoint_leg V p false (rawRight V).value).symm))

theorem evaluation_marked (side : Bool) : Marked (attachment arity cell) (evaluation V side).value :=
  endpoint_marked V side

theorem evaluation_preserves (side : Bool) :
    (evaluation V side).value.display.value.Preserves (bridge V).apex.family.kan (endRoof V side).apex.family.kan :=
  endpoint_preserves V side

end
end NatCubical.Glue.Sections.SignatureNativeExteriorStationaryRoof
